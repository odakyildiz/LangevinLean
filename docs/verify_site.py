#!/usr/bin/env python3
"""Verify module/declaration coverage, source fidelity, local links and the ULA preprint."""
from __future__ import annotations
import hashlib
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit
from build_site import ROOT, LIBRARIES, ULA_PREPRINT, ULA_TITLE, load, module_page, relative
from references import DEVELOPMENTS, PAPERS
from lean_latex import header_lines


PREPRINT_SECTIONS = {11: 2, 12: 3, 13: 4}


class Page(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.ids, self.links, self.resources, self.blocks = [], [], [], []
        self.block = self.line = None
        self.line_depth = 0
        self.text = []
        self.styles = self.scripts = self.annotations = 0
        self.boxes = []
        self.robots = []
        self.references = []
        self.proof_panels = {}
        self.proof_step = None
    def handle_starttag(self, tag, attributes):
        attrs = dict(attributes)
        if tag == 'article' and 'proof-step' in attrs.get('class', '').split():
            self.proof_step = attrs['id']
            self.proof_panels[self.proof_step] = set()
        if tag == 'div' and self.proof_step:
            self.proof_panels[self.proof_step].update(
                {'math-pane', 'lean-pane'}.intersection(attrs.get('class', '').split()))
        if 'data-reference' in attrs:
            self.references.append((attrs['data-reference'], attrs.get('data-publication-status')))
        if tag=='meta' and attrs.get('name','').lower()=='robots':
            self.robots.append(attrs.get('content',''))
        if 'id' in attrs: self.ids.append(attrs['id'])
        if tag=='a' and 'href' in attrs:
            self.links.append(attrs['href'])
            if 'box' in attrs.get('class','').split(): self.boxes.append(attrs['href'])
        if tag in ('script','link','img','iframe','audio','video'):
            url=attrs.get('src',attrs.get('href',''))
            if url: self.resources.append(url)
        if tag=='style': self.styles+=1
        if tag=='script': self.scripts+=1
        if tag=='annotation': self.annotations+=1
        if tag=='pre' and 'data-source' in attrs: self.block={**attrs,'lines':[]}
        if tag=='span' and self.block is not None:
            if attrs.get('class')=='line-text': self.line=''; self.line_depth=1
            elif self.line is not None: self.line_depth+=1
    def handle_endtag(self,tag):
        if tag == 'article': self.proof_step = None
        if tag=='style': self.styles-=1
        if tag=='script': self.scripts-=1
        if tag=='annotation': self.annotations-=1
        if tag=='span' and self.line is not None:
            self.line_depth-=1
            if not self.line_depth:
                self.block['lines'].append(self.line);self.line=None
        if tag=='pre' and self.block is not None:
            self.blocks.append(self.block);self.block=None
    def handle_data(self,data):
        if self.line is not None: self.line+=data
        elif not self.styles and not self.scripts and not self.annotations: self.text.append(data)


def digest(path):
    return hashlib.sha256((ROOT/path).read_bytes()).hexdigest()


def verify_source_excerpt(block, sources, parsed, page=''):
    """Check exact source rows and the complete range of a theorem statement."""
    source = block['data-source']
    start, end = int(block['data-start']), int(block['data-end'])
    if block['data-role'] == 'statement':
        name = block.get('data-declaration')
        assert name in parsed.get(source, {}), f'Unknown statement {page}: {source}: {name}'
        declaration = parsed[source][name]
        assert (start, end) == (declaration['start'], declaration['marker']), \
            f'Truncated statement {page}: {source}: {name}'
        expected = header_lines(sources[source], declaration)
    else:
        expected = sources[source].splitlines()[start-1:end]
    assert block['lines'] == expected, f'Altered source lines {page}: {source}:{start}-{end}'


def verify_preprint_links(doc, project, anchors):
    base = 'preprint/' + Path(ULA_PREPRINT).name
    assert doc.links.count(base + '.tex') == 1, f'Missing or repeated Project {project} source link'
    pdf = base + '.pdf'
    destinations = [href for href in doc.links if urlsplit(href).path == pdf]
    expected = anchors | {f'section.{PREPRINT_SECTIONS[project]}'}
    assert sorted(destinations) == sorted(f'{pdf}#nameddest={a}' for a in expected), (
        f'Incorrect Project {project} preprint destinations: {destinations}')


def verify_convex_ula_page(doc):
    """Keep the preprint overview aligned with its single theorem and proof sections."""
    assert {'main-results', 'assumption-a1', 'proof-map', 'lean-statements', 'lean-first-order', 'related-work', 'examples',
            'inverse-problems', 'gaussian', 'mathematical-proof', 'stationary-quadrature',
            'cold-lower', 'verification'} <= set(doc.ids), 'Missing convex ULA section'
    anchors = {'theorem.6', 'subsubsection.4.1.1', 'subsubsection.4.1.2',
               'subsection.4.2', 'subsection.4.3', 'subsection.4.4'}
    verify_preprint_links(doc, 13, anchors)
    statements = [(block['data-source'], block['data-declaration']) for block in doc.blocks
                  if block['data-role'] == 'statement']
    assert statements == [('UnadjustedLangevin/Convex/ColdTheorem.lean', 'A1.ula_bounds')], (
        f'Expected the single A1.ula_bounds statement, found {statements}')
    assert {'../Convex/ColdA1.lean', '../Convex/ColdEnvelope.lean',
            '../Convex/ColdMatching.lean', '../Convex/ColdTheorem.lean'} <= set(doc.links), (
        'Missing convex ULA definitions or theorem source')


def verify_preprint_files():
    """Projects 11–13 share a single PDF and its LaTeX source."""
    expected = {ULA_PREPRINT + ext for ext in ('.pdf', '.tex')}
    actual = set()
    for parent, directories, files in os.walk(ROOT):
        directories[:] = [d for d in directories if not d.startswith('.')
                          and d != 'node_modules' and not (Path(parent) == ROOT and d == 'papers')]
        actual.update((Path(parent)/name).relative_to(ROOT).as_posix()
                      for name in files if name.lower().endswith(('.pdf', '.tex')))
    assert actual == expected, f'Unexpected or missing site PDFs or TeX sources: {actual ^ expected}'
    data = (ROOT/(ULA_PREPRINT + '.pdf')).read_bytes()
    assert data.startswith(b'%PDF-') and data.rstrip().endswith(b'%%EOF'), (
        f'Incomplete preprint {ULA_PREPRINT}.pdf')
    source = (ROOT/(ULA_PREPRINT + '.tex')).read_text()
    assert (r'\documentclass' in source and r'\begin{document}' in source and
            source.rstrip().endswith(r'\end{document}')), f'Incomplete preprint {ULA_PREPRINT}.tex'


def verify_proof_panels(doc, expected, page):
    assert set(doc.proof_panels) == expected, f'Incorrect proof steps on {page}'
    for identifier, panes in doc.proof_panels.items():
        assert panes == {'math-pane', 'lean-pane'}, f'Missing mathematics or Lean on {page}#{identifier}'


def verify():
    workflows=ROOT/'.github/workflows'
    assert not any(workflows.glob('*.yml')) and not any(workflows.glob('*.yaml')), 'GitHub Actions workflows are prohibited; run checks locally'
    sources,parsed,notes=load()
    from site_content import CONFIG
    from convex_ula_content import CONVEX_ULA_PAGE
    from strong_convex_ula_content import STRONG_ULA_PAGE
    from strict_convex_ula_content import STRICT_ULA_PAGE
    from average_content import AVERAGE_PAGES
    from ipla_application_content import IPLA_APPLICATION_PAGES
    supplement_pages = {**AVERAGE_PAGES, **IPLA_APPLICATION_PAGES}
    manifest=json.loads((ROOT/'docs/coverage.json').read_text())
    from full_proofs import full_proof_inventory
    from report_citations import ALL_REPORTS, overview_page
    assert len(CONFIG) == 8 and len(ALL_REPORTS) == 10, 'Unexpected proof atlas inventory'
    volumes=full_proof_inventory(CONFIG,notes,sources)
    assert json.loads((ROOT/'docs/full_proofs.json').read_text())==volumes,'Stale complete-proof dependency inventory'
    assert set(manifest['modules'])==set(sources),'Missing module page in coverage manifest'
    for path,checksum in manifest['inputs'].items():
        assert digest(path)==checksum,f'Stale authoring input {path}; run python3 docs/build_site.py'
    for path,checksum in manifest['outputs'].items():
        assert not path.lower().endswith('.tex'), f'Unexpected generated TeX file: {path}'
        assert digest(path)==checksum,f'Stale generated file {path}; run python3 docs/build_site.py'
    cache={}
    def parse(path):
        path=Path(path).resolve()
        if path not in cache:
            doc=Page();doc.feed(path.read_text());cache[path]=doc
        return cache[path]
    outputs=[module_page(p) for p in sources]+[l+'/exposition/index.html' for l in CONFIG]+['index.html', STRONG_ULA_PAGE, STRICT_ULA_PAGE, CONVEX_ULA_PAGE]+list(supplement_pages)
    links=blocks=0
    for path in outputs:
        target=ROOT/path
        text=target.read_text()
        doc=parse(target)
        assert text.startswith('<!doctype html>'),f'Incomplete HTML: {path}'
        assert doc.robots==['index, follow'],f'Missing search indexing metadata: {path}'
        assert len(doc.ids)==len(set(doc.ids)),f'Duplicate HTML IDs: {path}'
        assert 'katex-error' not in text,f'Invalid rendered formula: {path}'
        assert not re.search(r'\\[\[(]',''.join(doc.text)),f'Unrendered mathematics: {path}'
        source_path = (path.removeprefix('docs/modules/').removesuffix('.html') + '.lean'
                       if path.startswith('docs/modules/') else None)
        overview = notes[source_path].get('overview') if source_path else None
        if path == 'index.html':
            projects = {overview_page(lib) for lib in ALL_REPORTS} | {STRONG_ULA_PAGE, STRICT_ULA_PAGE, CONVEX_ULA_PAGE}
            proofs = {p + '#mathematical-proof' for p in projects}
            assert proofs <= set(doc.links), f'Missing homepage proof links: {proofs - set(doc.links)}'
            sections = [f'{ULA_PREPRINT}.pdf#nameddest=section.{n}' for n in PREPRINT_SECTIONS.values()]
            assert [href for href in doc.links if urlsplit(href).path == ULA_PREPRINT + '.pdf'] == sections, (
                'Projects 11–13 must link to their sections in order')
            for n in PREPRINT_SECTIONS.values():
                assert f'{ULA_TITLE}, §{n} (PDF)' in doc.text, f'Missing preprint section label §{n}'
            assert [i for i in doc.ids if i.endswith('-ula')] == [
                'strong-convex-ula', 'strict-convex-ula', 'convex-ula'], 'Incorrect project order'
        elif path == CONVEX_ULA_PAGE:
            assert 'Project 13' in ''.join(doc.text)
            verify_convex_ula_page(doc)
        elif path == STRONG_ULA_PAGE:
            verify_preprint_links(doc, 11, {'theorem.1', 'theorem.2', 'subsection.2.2'})
            assert 'Project 11' in ''.join(doc.text)
            assert {'main-results', 'assumption-a1', 'lean-statements', 'mathematical-proof',
                    'constants', 'proof-map', 'verification', 'related-work'} <= set(doc.ids)
            verify_proof_panels(doc, {'bias', 'step', 'count', 'fixed-target', 'matching'}, path)
            assert [b['data-declaration'] for b in doc.blocks if b['data-role'] == 'statement'] == [
                'A1.point_bounds', 'A1.step_cap', 'A1.count_bounds', 'A1.fixed_target', 'matching_from_point']
            assert '../../docs/modules/UnadjustedLangevin/StrongConvex/Bias.html#decl-stationary_bias_lower' in doc.links
        elif path == STRICT_ULA_PAGE:
            verify_preprint_links(doc, 12, {'theorem.3', 'theorem.4', 'theorem.5',
                                            'subsection.3.2', 'subsubsection.3.7.2'})
            for proof in ('Projection.html#decl-projection_count', 'Rotation.html#decl-rotated_lower',
                          'Product.html#decl-no_gap', 'Product.html#decl-unbounded_no_gap'):
                assert '../../docs/modules/UnadjustedLangevin/StrictConvex/' + proof in doc.links, (
                    f'Missing Project 12 example proof {proof}')
            assert [i for i in doc.ids if i.startswith('assumption-')] == [
                'assumption-a1', 'assumption-a2'], 'Expected Project 12 assumptions A1 then A2'
            assert [i for i in doc.ids if i in {'assumption-a2', 'why-weaker', 'gap-class'}] == [
                'assumption-a2', 'why-weaker', 'gap-class'], 'Show the flat example between A2 and the normalized class'
            assert {'#assumption-a1', '#assumption-a2', '#why-weaker', '#long-secants',
                    '../../docs/modules/UnadjustedLangevin/StrictConvex/Gap.html#decl-strongConvex_iff_all_midpointGaps',
                    '../../docs/modules/UnadjustedLangevin/StrictConvex/Example.html#decl-flatCore_midpoint',
                    '../../docs/modules/UnadjustedLangevin/StrictConvex/Example.html#decl-flatCore_separates',
                    '../../docs/modules/UnadjustedLangevin/StrictConvex/Obstruction.html#decl-flatAxis_gap_cap'
                    } <= set(doc.links), 'Missing Project 12 assumption or midpoint counterexample link'
            assert {'main-results', 'gap-class', 'long-secants', 'lean-statements', 'mathematical-proof', 'proof-map',
                    'constants', 'verification'} <= set(doc.ids), 'Missing strict convexity section'
            verify_proof_panels(doc, {'one-scale', 'matching', 'flat-mode', 'bias', 'necessary', 'obstruction'}, path)
            statements = [block['data-declaration'] for block in doc.blocks if block['data-role'] == 'statement']
            assert statements == ['one_scale_from_point', 'matching_from_point', 'data',
                                  'Regular.point_bounds', 'Regular.count_lower', 'flatAxis_matching'], f'Unexpected Project 12 statements: {statements}'
        elif overview:
            assert relative(overview, path) in doc.links, f'Missing independent proof overview: {path}'
            assert not doc.references, f'Unexpected inherited reference notice: {path}'
        else:
            if source_path:
                library=next(lib for lib in LIBRARIES if source_path.startswith(lib))
                if source_path.startswith('UnadjustedLangevin/LSI/'): library+='/LSI'
            elif path in supplement_pages:
                library=supplement_pages[path]['library']
            else:
                library=path.removesuffix('/exposition/index.html')
            development=DEVELOPMENTS[library]
            assert doc.references==[(library,development['status'])],f'Missing or incorrect reference/publication notice: {path}'
            content=''.join(doc.text)
            for identifier in development['papers']:
                paper=PAPERS[identifier]
                assert paper['title'] in content and paper['authors'] in content and paper['venue'] in content,f'Incomplete citation: {path}: {identifier}'
                assert paper['url'] in doc.links,f'Missing paper link: {path}: {identifier}'
            if library == 'ProximalLangevin':
                assert 'unpublished' in content.lower(),f'Missing unpublished-proof notice: {path}'
        for href in doc.links+doc.resources:
            links+=1
            link=urlsplit(href)
            if unquote(link.path).lower().endswith('.tex'):
                assert href == relative(ULA_PREPRINT + '.tex', path), (
                    f'Unexpected TeX link {path}: {href}')
            if not link.scheme and not link.netloc and unquote(link.path).lower().endswith('.pdf'):
                assert link.path == relative(ULA_PREPRINT + '.pdf', path), f'Unexpected PDF link {path}: {href}'
            if link.scheme or link.netloc:
                assert href not in doc.resources,f'Network-dependent resource {path}: {href}'
                assert link.scheme in ('https','http'),f'Unexpected scheme: {href}'
                continue
            destination=(target.parent/unquote(link.path)).resolve() if link.path else target
            assert destination.is_relative_to(ROOT) and destination.is_file(),f'Broken link {path}: {href}'
            assert destination.relative_to(ROOT).parts[0] != 'papers',f'Publication must not depend on main-only paper sources: {path}: {href}'
            if link.fragment and destination.suffix=='.html':
                assert unquote(link.fragment) in parse(destination).ids,f'Broken anchor {path}: {href}'
        for href in doc.boxes:
            assert urlsplit(href).path.endswith('.html'),f'Diagram box must open HTML: {path}: {href}'
        represented=set()
        for block in doc.blocks:
            blocks+=1
            source=block['data-source'];start=int(block['data-start']);end=int(block['data-end'])
            verify_source_excerpt(block, sources, parsed, path)
            if block['data-role']=='declaration':
                name=block['data-declaration'];decl=parsed[source][name]
                assert (start,end)==(decl['start'],decl['end']),f'Truncated declaration {source}: {name}'
                assert name not in represented,f'Repeated declaration {path}: {name}'
                represented.add(name)
        if source_path:
            source=source_path
            assert 'proof' in doc.ids, f'Missing module proof destination: {path}'
            verify_proof_panels(doc, {f'step-{i}' for i, _ in enumerate(notes[source]['steps'], 1)}, path)
            assert represented==set(parsed.get(source,{})),f'Missing complete Lean declaration: {source}'
            assert any(b['data-role']=='module' and b['data-source']==source for b in doc.blocks),f'Missing full module: {source}'
            assert manifest['modules'][source]['source_sha256']==digest(source),f'Stale source: {source}'
    for lib, config in CONFIG.items():
        target=ROOT/volumes[lib]['page']
        doc=parse(target)
        assert len(doc.boxes)>=8,f'Missing logical proof map: {lib}'
        assert {'main-results','verification','proof-map','modules','mathematical-proof'}<=set(doc.ids),f'Missing standard section: {lib}'
        verify_proof_panels(doc, {'argument-' + part['id'] for part in config['proof']}, target)
        assert any(b['data-role']=='statement' for b in doc.blocks),f'Missing exact main theorem: {lib}'
    for path in ['UnadjustedLangevin/exposition/main_theorem.html',
                 'UnadjustedLangevin/exposition/beginner_guide.html',
                 'UnadjustedLangevin/exposition/dist/index.html',
                 'UnadjustedLangevin/LSI/exposition/proof.html',
                 'IPLA/exposition/proof.html',
                 'ProximalLangevin/exposition/proof.html']:
        assert parse(ROOT/path).robots==['index, follow'],f'Missing legacy search indexing metadata: {path}'
    verify_preprint_files()
    print(f'Verified {len(sources)} module pages and the shared ULA preprint; '
          f'{sum(len(d) for d in parsed.values())} explained declarations; '
          f'{blocks} exact source excerpts; {links} links/resources; {len(CONFIG)} standard overviews.')


if __name__=='__main__':
    verify()
