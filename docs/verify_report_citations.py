#!/usr/bin/env python3
"""Check that every proof citation points to the correct page and proof step.

Run after docs/build_site.py. The --self-test option exercises the actual
catalog with broken ownership, destinations, citations and bibliography entries.
This command only reads generated files.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import copy
from html import unescape
from html.parser import HTMLParser
import json
import re
import sys
import unicodedata
import unittest
from urllib.parse import unquote, urlsplit

from build_site import ROOT, imports, load, module_page
from math_notation import plain_math_text
from full_proofs import full_proof_inventory
from report_citations import ALL_REPORTS, PROJECT_URL, REPORT_ORDER, REPORTS, SEPARATE_REPORTS, report_owner
from report_links import CITE, ReportCatalog, citation_target
from site_content import CONFIG


class InvalidReport(ValueError):
    """An authored or generated report reference violates the integration contract."""


def require(condition, message):
    if not condition:
        raise InvalidReport(message)


def normalized_title(value):
    return ' '.join(unicodedata.normalize('NFKC', plain_math_text(unescape(value))).split())


def sections(plans):
    """All numbered destinations which may be cited, without guessing from titles."""
    result = {}
    for library, plan in plans.items():
        own = {}
        for detail in plan['module_details'].values():
            for location in [detail] + detail['steps']:
                number = location['section']
                require(number not in own, f'{library}: duplicate section {number}')
                own[number] = location
        for item in plan['results']:
            own[item['section']] = item
        for index, part in enumerate(CONFIG[library].get('proof', ()), 1):
            own[f'2.{index}'] = dict(title=part['title'], section=f'2.{index}',
                                    page=plan['page'], anchor='argument-' + part['id'])
        result[library] = own
    return result


def validate_plans(plans, notes, sources, parsed):
    require(set(plans) == set(REPORTS),
            'Every project report must have an inventory')
    require(list(plans) == list(REPORT_ORDER), 'Reports are not in dependency order')
    rank = {library: index for index, library in enumerate(plans)}
    owners = {}
    for library, plan in plans.items():
        require(plan['page'] == f'{library}/exposition/index.html',
                f'{library}: incorrect overview page')
        for i, result in enumerate(plan['results'], 1):
            require(result['section'] == f'1.{i}' and result['page'] == plan['page']
                    and result['anchor'] == f'result-{i}',
                    f'{library}: incorrect main result destination {i}')
        require(len(plan['modules']) == len(set(plan['modules'])),
                f'{library}: a supporting module is repeated')
        require(set(plan['modules']) == set(plan['module_details']),
                f'{library}: module list and section inventory disagree')
        for index, path in enumerate(plan['modules'], 1):
            require(path not in owners, f'{path}: more than one report owner')
            owners[path] = library
            require(report_owner(path) == library, f'{path}: incorrect report owner {library}')
            require(path in sources and path in notes, f'{path}: missing source or exposition')
            detail = plan['module_details'][path]
            require(detail['section'] == f'3.{index}', f'{path}: unexpected section order')
            require(detail['page'] == module_page(path) and detail['anchor'] == 'proof',
                    f'{path}: incorrect section destination')
            require(detail['title'] == notes[path]['title'], f'{path}: stale section title')
            require(detail['proof_steps'] == len(notes[path]['steps']) == len(detail['steps']),
                    f'{path}: changed proof-box coverage')
            explained = [name for step in notes[path]['steps'] for name in step['declarations']]
            require(set(explained) == set(parsed.get(path, {})),
                    f'{path}: mathematical declarations are not all represented')
            require(detail['declarations'] == explained, f'{path}: stale declaration inventory')
            for number, (step, authored) in enumerate(zip(detail['steps'], notes[path]['steps']), 1):
                section = f'{detail["section"]}.{number}'
                require(step['section'] == section and step['page'] == detail['page']
                        and step['anchor'] == f'step-{number}',
                        f'{path}: incorrect subsection {number}')
                require(step['title'] == authored['title'] and
                        step['declarations'] == authored['declarations'],
                        f'{path}: subsection {number} differs from the authored proof')

    # Check source reachability independently of the inventory's ownership list.
    roots = set()
    for library, plan in plans.items():
        config = CONFIG[library]
        expected_roots = {item['file'] for item in config['results']}
        expected_roots.update(ref['file'] for part in config.get('proof', ())
                              for ref in part.get('references', ()))
        expected_roots.update(node['file'] for node in config.get('diagram', ()))
        require(expected_roots <= set(plan['roots']), f'{library}: omitted configured proof root')
        roots.update(plan['roots'])
    roots.update(path for path, note in notes.items()
                 if not note.get('overview') and any(step['declarations'] for step in note['steps']))
    roots.discard('IPLA/Standalone.lean')
    required = set()

    def collect(path, visited):
        if path in visited or path not in sources:
            return
        visited.add(path)
        for dependency in imports(sources[path]):
            collect(dependency, visited)

    for path in roots:
        collect(path, required)
    require(set(owners) == required,
            'Report coverage mismatch: missing ' + repr(sorted(required - set(owners))) +
            '; unexpected ' + repr(sorted(set(owners) - required)))
    require('IPLA/Standalone.lean' not in owners, 'The generated standalone bundle is duplicated')
    for library, plan in plans.items():
        closure = set()
        for path in set(plan['roots']) | set(plan['modules']):
            collect(path, closure)
        borrowed = {path for path in closure if path in owners and owners[path] != library}
        require(set(plan['referenced_modules']) == borrowed,
                f'{library}: borrowed-module inventory is incomplete')
        dependencies = {owners[path] for path in borrowed}
        require(set(plan['earlier_reports']) == dependencies,
                f'{library}: report dependencies differ from its source prerequisites')
        for earlier in dependencies:
            require(rank[earlier] < rank[library], f'{library}: forward/cyclic dependency on {earlier}')
    return len(owners)


def authored_passages(notes):
    for path, note in notes.items():
        yield path + ': summary', report_owner(path), note['summary']
        for index, step in enumerate(note['steps'], 1):
            yield f'{path}: proof {index}', report_owner(path), step['body']
    for library, config in CONFIG.items():
        for index, item in enumerate(config['results'], 1):
            yield f'{library}: result {index}', library, item['body']
        for index, item in enumerate(config.get('proof', ()), 1):
            yield f'{library}: argument {index}', library, item['body']


def validate_markers(passages, catalog):
    count = 0
    rank = {library: index for index, library in enumerate(catalog.plans)}
    for label, origin, value in passages:
        markers = list(CITE.finditer(value))
        starts = re.findall(r'<cite\b[^>]*\bdata-report-(?:ref|declaration)\s*=', value)
        require(len(starts) == len(markers), f'{label}: malformed/unclosed report citation')
        for match in markers:
            try:
                path, declaration = citation_target(match)
                location = catalog.location(path, declaration)
            except (ValueError, KeyError, AttributeError) as error:
                raise InvalidReport(f'{label}: {error}') from error
            require(location['library'] in rank, f'{label}: unknown report identity')
            if origin in rank:
                require(rank[location['library']] <= rank[origin],
                        f'{label}: authored reference to a later report {location["library"]}')
            require(location['section'] and location['page'] and location['anchor'],
                    f'{label}: unresolved citation location')
            count += 1
    return count


BIB_PAGES = {metadata['key']: library + '/exposition/index.html'
             for library, metadata in ALL_REPORTS.items()}
BIB_URLS = {key: PROJECT_URL + page for key, page in BIB_PAGES.items()}
BIB_URLS['LangevinLeanProject2026'] = PROJECT_URL


def bib_entries(value, label):
    starts = list(re.finditer(r'@(techreport|misc)\s*\{\s*([^,\s]+)\s*,', value, re.I))
    result = {}
    for index, match in enumerate(starts):
        key = match[2]
        require(key not in result, f'{label}: duplicate bibliography key {key}')
        entry = value[match.start():starts[index + 1].start() if index + 1 < len(starts) else len(value)]
        require(re.search(r'\bauthor\s*=\s*\{\{LangevinLean Project\}\}', entry),
                f'{label}: {key} does not use the protected corporate author')
        require(key in BIB_URLS and 'url = {' + BIB_URLS[key] + '}' in entry,
                f'{label}: {key} does not cite the expected project webpage')
        result[key] = entry
    require(result, f'{label}: no bibliography entries')
    return result


def validate_bibliographies(plans, root=ROOT, separate=None):
    separate = separate_plans() if separate is None else separate
    combined = bib_entries((root / 'docs/bib/all-reports.bib').read_text(), 'all-reports.bib')
    expected = {REPORTS[library]['key'] for library in plans} | {SEPARATE_REPORTS[library]['key'] for library in separate}
    require(set(combined) == expected, 'Combined BibTeX does not cover exactly the project reports')
    registry = {**REPORTS, **SEPARATE_REPORTS}
    for library, plan in {**plans, **separate}.items():
        path = root / f'docs/bib/{library}.bib'
        entries = bib_entries(path.read_text(), str(path.relative_to(root)))
        key = registry[library]['key']
        require(set(entries) == {key}, f'{path}: incorrect report identity')
        entry = entries[key]
        require(entry.strip() == combined[key].strip(), f'{path}: combined/individual citations differ')
        require(plan['revision'] in entry and registry[library]['number'] in entry,
                f'{path}: stale content revision or report number')
        require(plan['page'] == f'{library}/exposition/index.html' and (root / plan['page']).is_file(),
                f'{path}: missing or incorrect overview page')
    project = bib_entries((root / 'docs/bib/project.bib').read_text(), 'project.bib')
    require(set(project) == {'LangevinLeanProject2026'}, 'Incorrect project-level citation')
    return len(expected) + 1


TEX_CITE = re.compile(r'\\cite(?:\[([^\]]*)\])?\{([^}]+)\}')
TEX_LINK = re.compile(r',\s*\\href')
TEX_SECTION = re.compile(r',\s*\\href\{([^{}]+)\}\{Section~([0-9]+(?:\.[0-9]+)+)\}')
RAW_MARKER = re.compile(r'\bdata-report-(?:ref|declaration)\s*=|REPORTREFERENCEPLACEHOLDER')


def validate_tex_content(value, label, registry):
    require(not RAW_MARKER.search(value), f'{label}: unresolved authored citation marker')
    items = re.findall(r'\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}', value)
    require(len(items) == len(set(items)), f'{label}: repeated bibliography item')
    provided = set(items)
    key_to_library = {REPORTS[library]['key']: library for library in registry}
    count = 0
    for match in TEX_CITE.finditer(value):
        note, keys = match.groups()
        keys = [key.strip() for key in keys.split(',')]
        for key in keys:
            require(key in provided, f'{label}: missing bibliography item {key}')
            require(key in key_to_library, f'{label}: unknown report citation {key}')
        require(not note or not re.search(r'\bSection\b', note),
                f'{label}: section citation lacks a webpage link')
        if TEX_LINK.match(value, match.end()):
            link = TEX_SECTION.match(value, match.end())
            require(link and len(keys) == 1, f'{label}: malformed precise section citation')
            href, number = link.groups()
            location = registry[key_to_library[keys[0]]].get(number)
            require(location, f'{label}: {keys[0]} has no Section {number}')
            target = PROJECT_URL + location['page'] + r'\#' + location['anchor']
            require(href == target, f'{label}: {keys[0]} Section {number} points to {href}, expected {target}')
        count += len(keys)
    labels = set(re.findall(r'\\label\{([^}]+)\}', value))
    for reference in re.findall(r'\\ref\{((?:report-step-|proof-module-)[^}]+)\}', value):
        require(reference in labels, f'{label}: unresolved internal proof reference {reference}')
    for key in provided:
        require(key in key_to_library, f'{label}: unknown bibliography item {key}')
        entry = re.search(r'\\bibitem(?:\[[^\]]*\])?\{' + re.escape(key) + r'\}([\s\S]*?)(?=\\bibitem|\\end\{thebibliography\})', value)
        require(entry and 'LangevinLean Project.' in entry[1],
                f'{label}: bibliography item {key} lacks the corporate author')
        require(BIB_URLS[key] in entry[1],
                f'{label}: bibliography item {key} lacks the project overview URL')
    return count


class ReportHTML(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.links = []
        self.ids = Counter()
        self.panels = []
        self._panel = None
        self._depth = 0

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if 'id' in attrs:
            self.ids[attrs['id']] += 1
        if tag == 'a':
            self.links.append((attrs, self._panel is not None))
        if self._panel is not None:
            if tag not in ('br', 'hr', 'img', 'input', 'meta', 'link'):
                self._depth += 1
        elif 'citation-panel' in attrs.get('class', '').split():
            self._panel, self._depth = [], 1

    def handle_endtag(self, tag):
        if self._panel is not None:
            self._depth -= 1
            if not self._depth:
                self.panels.append(''.join(self._panel))
                self._panel = None

    def handle_data(self, value):
        if self._panel is not None:
            self._panel.append(value)


def report_href(href, page, root=ROOT):
    """Resolve a link in the same page, another module, or the published site."""
    url = urlsplit(href)
    if url.scheme or url.netloc:
        require(href.startswith(PROJECT_URL), f'{page}: report link points outside the project: {href}')
        target = root / unquote(urlsplit(href.removeprefix(PROJECT_URL)).path)
    elif url.path:
        target = (root / page).parent / unquote(url.path)
    else:
        target = root / page
    require(not url.query, f'{page}: unexpected query in project citation: {href}')
    target = target.resolve()
    require(target.is_relative_to(root.resolve()), f'{page}: link leaves the project: {href}')
    return target.relative_to(root.resolve()).as_posix(), unquote(url.fragment)


def validate_html_content(value, page, registry, expected_key=None, root=ROOT, required_ids=()):
    require(not RAW_MARKER.search(value), f'{page}: unresolved authored citation marker')
    parser = ReportHTML()
    parser.feed(value)
    for anchor in required_ids:
        require(parser.ids[anchor] == 1, f'{page}: missing or repeated proof destination #{anchor}')
    require(parser.panels, f'{page}: missing corporate citation panel')
    for panel in parser.panels:
        entries = bib_entries(panel, str(page) + ' citation panel')
        if expected_key:
            require(expected_key in entries, f'{page}: panel cites the wrong report/project')
    linked, panel_links = [], []
    for attrs, in_citation_panel in parser.links:
        is_citation = ('report-citation' in attrs.get('class', '').split() or
                       'data-report' in attrs or 'data-report-section' in attrs)
        href = attrs.get('href', '')
        if is_citation:
            library, number = attrs.get('data-report'), attrs.get('data-report-section')
            require(library in registry and number in registry[library],
                    f'{page}: unknown data-report location {library}: {number}')
            location = registry[library][number]
            target = report_href(href, page, root)
            require(target == (location['page'], location['anchor']),
                    f'{page}: report link disagrees with data-report-section {library}: {number}')
            require(normalized_title(attrs.get('title', '')) == normalized_title(location['title']),
                    f'{page}: report link has a stale destination title')
            linked.append(target)
        elif in_citation_panel and 'download' not in attrs:
            panel_links.append(report_href(href, page, root))
    if expected_key:
        expected = [(page, 'proof')] if 'proof' in required_ids else []
        expected.append((BIB_PAGES.get(expected_key, '.'), ''))
        require(Counter(panel_links) == Counter(expected),
                f'{page}: citation panel points to {panel_links}, expected {expected}')
    return linked + [target for target in panel_links if target[1]]


def generated_checks(plans, catalog, root=ROOT):
    registry = sections(plans)
    destinations = defaultdict(set)
    for page in BIB_PAGES.values():
        destinations[page].add('mathematical-proof')
    for locations in registry.values():
        for location in locations.values():
            destinations[location['page']].add(location['anchor'])
    coverage = json.loads((root / 'docs/coverage.json').read_text())
    require(json.loads((root / 'docs/full_proofs.json').read_text()) == plans,
            'Stale report inventory; regenerate docs/build_site.py')
    html_links, tex_citations, pages = set(), 0, 0
    source_for_page = {module_page(path): path for path in catalog.notes}
    overview_for_page = {plan['page']: library for library, plan in plans.items()}
    from average_content import AVERAGE_PAGES
    from ipla_application_content import IPLA_APPLICATION_PAGES
    supplements = {**AVERAGE_PAGES, **IPLA_APPLICATION_PAGES}
    overview_for_page.update({page: config['library'] for page, config in supplements.items()})
    for relative in coverage['outputs']:
        if relative.endswith('.tex'):
            tex_citations += validate_tex_content((root / relative).read_text(), relative, registry)
        elif relative.endswith('.html'):
            if relative in source_for_page:
                location = catalog.locations.get(source_for_page[relative])
                library = location['library'] if location else None
            else:
                library = overview_for_page.get(relative)
            separate = next((name for name in SEPARATE_REPORTS if relative.startswith(name + '/')), None)
            key = (REPORTS[library]['key'] if library else SEPARATE_REPORTS[separate]['key'] if separate
                   else 'LangevinLeanProject2026')
            html_links.update(validate_html_content((root / relative).read_text(), relative,
                                                     registry, key, root, destinations.pop(relative, ())))
            pages += 1
    require(not destinations, f'Missing proof pages: {sorted(destinations)}')
    require(pages, 'No generated HTML pages were checked')
    return pages, tex_citations, html_links


def separate_plans():
    from separate_reports import plans
    return plans()


def context():
    sources, parsed, notes = load()
    plans = full_proof_inventory(CONFIG, notes, sources)
    return sources, parsed, notes, plans, ReportCatalog(plans, notes, sources, parsed)


def verify():
    sources, parsed, notes, plans, catalog = context()
    modules = validate_plans(plans, notes, sources, parsed)
    authored = validate_markers(authored_passages(notes), catalog)
    bibs = validate_bibliographies(plans)
    pages, citations, html_links = generated_checks(plans, catalog)
    print(f'Checked {len(plans)} modular reports, {modules} uniquely owned proof modules, '
          f'{authored} authored use-site citations, {citations} generated TeX report citations, '
          f'{pages} HTML citation panels, {len(html_links)} distinct linked proof locations, '
          f'and {bibs} corporate-author BibTeX records.')


class ReportCitationTests(unittest.TestCase):
    """Corrupt real integration data to ensure the checker catches actual failures."""
    @classmethod
    def setUpClass(cls):
        cls.sources, cls.parsed, cls.notes, cls.plans, cls.catalog = context()
        cls.registry = sections(cls.plans)

    def test_real_catalog_owns_every_mathematical_declaration_and_resolves_markers(self):
        self.assertGreater(validate_plans(self.plans, self.notes, self.sources, self.parsed), 0)
        self.assertGreater(validate_markers(authored_passages(self.notes), self.catalog), 0)

    def test_deleting_an_actual_owner_is_rejected(self):
        plans = copy.deepcopy(self.plans)
        library = next(iter(plans))
        path = next(path for path in plans[library]['modules'] if self.notes[path]['steps'])
        plans[library]['modules'].remove(path)
        del plans[library]['module_details'][path]
        with self.assertRaises(InvalidReport):
            validate_plans(plans, self.notes, self.sources, self.parsed)

    def test_unknown_actual_result_and_forward_report_reference_are_rejected(self):
        with self.assertRaises(InvalidReport):
            validate_markers([('broken', 'IPLA', '<cite data-report-ref="UnadjustedLangevin/CanonicalULA.lean" data-report-declaration="missing_result"></cite>')], self.catalog)
        target = next(iter(self.plans['KIPLMC']['modules']))
        with self.assertRaises(InvalidReport):
            validate_markers([('forward', 'UnadjustedLangevin', f'<cite data-report-ref="{target}"></cite>')], self.catalog)

    def test_personal_author_cannot_replace_the_real_corporate_entry(self):
        value = (ROOT / 'docs/bib/UnadjustedLangevin.bib').read_text()
        self.assertTrue(bib_entries(value, 'actual entry'))
        with self.assertRaises(InvalidReport):
            bib_entries(value.replace('{{LangevinLean Project}}', '{Omer Deniz Akyildiz}'), 'broken entry')

    def test_nonexistent_section_in_a_real_generated_tex_citation_is_rejected(self):
        value = (ROOT / self.plans['IPLA']['latex']).read_text()
        self.assertGreater(validate_tex_content(value, 'actual report', self.registry), 0)
        link = TEX_SECTION.search(value)
        self.assertIsNotNone(link)
        for field, replacement in [(1, PROJECT_URL + r'index.html\#proof'), (2, '999.999')]:
            start, end = link.span(field)
            broken = value[:start] + replacement + value[end:]
            with self.assertRaises(InvalidReport):
                validate_tex_content(broken, 'broken report', self.registry)

    def test_combined_prerequisite_citation_requires_each_bibliography_item(self):
        keys = [REPORTS[library]['key'] for library in list(self.plans)[:2]]
        notice = r'\cite{' + ','.join(keys) + '}'
        value = notice + self.catalog.bibliography(notice)
        self.assertEqual(validate_tex_content(value, 'combined report notice', self.registry), 2)
        broken = re.sub(r'\\bibitem(?:\[[^\]]*\])?\{' + re.escape(keys[0]) +
                        r'\}[\s\S]*?(?=\\bibitem|\\end\{thebibliography\})', '', value, count=1)
        with self.assertRaises(InvalidReport):
            validate_tex_content(broken, 'incomplete combined report notice', self.registry)

    def test_actual_html_citation_cannot_point_to_a_different_subsection(self):
        page = 'docs/modules/IPLA/Theorem.html'
        value = (ROOT / page).read_text()
        self.assertTrue(validate_html_content(value, page, self.registry))
        match = re.search(r'<a[^>]*data-report="([^"]+)"[^>]*data-report-section="([^"]+)"', value)
        self.assertIsNotNone(match)
        other = next(number for number in self.registry[match[1]] if number != match[2])
        start, end = match.span(2)
        broken = value[:start] + other + value[end:]
        with self.assertRaises(InvalidReport):
            validate_html_content(broken, page, self.registry)

    def test_same_anchor_on_another_module_is_rejected(self):
        page = 'docs/modules/IPLA/Theorem.html'
        value = (ROOT / page).read_text()
        link = re.search(r'<a[^>]*data-report-section="[^"]+"[^>]*href="([^"#]+)#', value)
        self.assertIsNotNone(link)
        start, end = link.span(1)
        broken = value[:start] + 'Theorem.html' + value[end:]
        with self.assertRaises(InvalidReport):
            validate_html_content(broken, page, self.registry)

    def test_missing_proof_step_in_rendered_page_is_rejected(self):
        page = 'docs/modules/IPLA/Theorem.html'
        value = (ROOT / page).read_text()
        self.assertIn('id="step-1"', value)
        broken = value.replace('id="step-1"', 'id="missing-step"')
        with self.assertRaises(InvalidReport):
            validate_html_content(broken, page, self.registry, required_ids=['step-1'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-test', action='store_true', help='Run corruption regressions against the real repository catalog')
    args = parser.parse_args()
    if args.self_test:
        suite = unittest.defaultTestLoader.loadTestsFromTestCase(ReportCitationTests)
        result = unittest.TextTestRunner(verbosity=2).run(suite)
        return 0 if result.wasSuccessful() else 1
    try:
        verify()
    except (InvalidReport, OSError, KeyError, ValueError) as error:
        print('Report citation checks failed: ' + str(error), file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
