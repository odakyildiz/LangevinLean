"""Assign each proof to a web report and number its sections.

Cross-project citations point to the exact proof step. The inventory records
the source dependencies and content hashes of each report.
"""
from __future__ import annotations

import hashlib
import json
import re
from html.parser import HTMLParser


from report_citations import REPORT_ORDER, REPORTS, overview_page, report_owner

VOLUMES = REPORT_ORDER


def _digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def _configuration_roots(config):
    roots = [result["file"] for result in config["results"]]
    roots += [reference["file"]
              for part in config.get("proof", [])
              for reference in part.get("references", [])]
    roots += [node["file"] for node in config.get("diagram", [])]
    for target, _ in config.get("extra", []):
        target = target.split("#", 1)[0].split("?", 1)[0]
        if target.startswith("docs/modules/") and target.endswith(".html"):
            path = target.removeprefix("docs/modules/").removesuffix(".html") + ".lean"
            if path != "IPLA/Standalone.lean":
                roots.append(path)
    return list(dict.fromkeys(roots))


def _volume_plans(configurations, notes, sources):
    """Assign every shared proof to one report, before assigning section numbers.

    The union is important: a helper first needed by a particle report still
    belongs in its earlier ULA report, so every citation has a real destination.
    """
    from build_site import imports, module_page

    libraries = [library for library in VOLUMES if library in configurations]
    roots = {library: _configuration_roots(configurations[library]) for library in libraries}
    order, visited, active, external = [], set(), set(), set()

    def visit(path):
        if path in visited:
            return
        if path in active:
            raise ValueError(f"Cyclic local proof dependency: {path}")
        if path not in sources:
            external.add(path.removesuffix(".lean").replace("/", "."))
            return
        if path not in notes:
            raise ValueError(f"Missing authored mathematical proof: {path}")
        active.add(path)
        for dependency in imports(sources[path]):
            visit(dependency)
        active.remove(path)
        visited.add(path)
        order.append(path)

    for library in libraries:
        for root in roots[library]:
            if root not in sources:
                raise ValueError(f"Missing local theorem or proof-map module: {root}")
            visit(root)
    # Publish the additional mathematical lemmas in the atlas as well, so a
    # proof page never supplies a citation to a report that omits its result.
    # Leave separately authored overviews outside these reports. Aggregate
    # imports, audit pages and the generated bundle have no sections of their own.
    for path, note in notes.items():
        if (path != 'IPLA/Standalone.lean' and not note.get('overview')
                and any(step['declarations'] for step in note['steps'])):
            visit(path)
    owners = {path: report_owner(path) for path in order}
    if any(owner not in libraries for owner in owners.values()):
        raise ValueError("A mathematical proof has no report owner")
    rank = {library: i for i, library in enumerate(libraries)}
    plans = {}
    for library in libraries:
        config = configurations[library]
        owned = [path for path in order if owners[path] == library]
        closure = set()

        def collect(path):
            if path in closure or path not in sources:
                return
            closure.add(path)
            for dependency in imports(sources[path]):
                collect(dependency)

        for path in owned + roots[library]:
            collect(path)
        borrowed = [path for path in order if path in closure and owners[path] != library]
        dependencies = [earlier for earlier in libraries
                        if any(owners[path] == earlier for path in borrowed)]
        if any(rank[earlier] >= rank[library] for earlier in dependencies):
            raise ValueError(f"Report {library} refers forward to {dependencies}")
        details = {}
        for section_index, path in enumerate(owned, 1):
            note = notes[path]
            section = f"3.{section_index}"
            details[path] = {
                "title": note["title"], "section": section,
                "page": module_page(path), "anchor": "proof",
                "source_sha256": _digest(sources[path]),
                "summary_sha256": _digest(note["summary"]),
                "proof_steps": len(note["steps"]),
                "declarations": [name for step in note["steps"] for name in step["declarations"]],
                "steps": [{"title": step["title"], "section": f"{section}.{i}",
                           "page": module_page(path), "anchor": f"step-{i}",
                           "body_sha256": _digest(step["body"]),
                           "lean_sha256": _digest(step.get("lean", "")),
                           "declarations": step["declarations"]}
                          for i, step in enumerate(note["steps"], 1)],
            }
        results = []
        for i, result in enumerate(config["results"], 1):
            if result["name"] not in details[result["file"]]["declarations"]:
                raise ValueError(f"Missing main theorem proof: {library}: {result['name']}")
            results.append(dict(configuration=library, file=result["file"],
                                name=result["name"], title=result["title"], section=f"1.{i}",
                                page=overview_page(library), anchor=f"result-{i}"))
        content = {"title": config["title"], "results": config["results"],
                   "proof": config.get("proof", []), "modules": details,
                   "earlier_reports": {earlier: plans[earlier]["revision"] for earlier in dependencies}}
        from paper_sources import source_metadata
        content['paper_correspondence'] = source_metadata()[library]
        revision = _digest(json.dumps(content, sort_keys=True, ensure_ascii=False))[:12]
        report_external = sorted({dependency.removesuffix('.lean').replace('/', '.')
                                  for path in closure for dependency in imports(sources[path])
                                  if dependency not in sources})
        plans[library] = {
            "title": config["title"], "revision": revision,
            "report_number": REPORTS[library]["number"],
            "page": overview_page(library),
            "configurations": [library], "roots": roots[library],
            "modules": owned, "module_details": details, "results": results,
            "referenced_modules": borrowed, "earlier_reports": dependencies,
            "external_imports": report_external,
        }
    return plans


def full_proof_inventory(configurations, notes, sources):
    """Return reproducible coverage and source fingerprints for every volume."""
    return _volume_plans(configurations, notes, sources)


def _preamble(title, heading):
    """Preamble for the optional local formula check in validate_notes."""
    from lean_latex import PREAMBLE as LEAN_PREAMBLE
    return "\n".join([
        r"\documentclass[11pt,a4paper]{report}",
        r"\usepackage{fontspec,amsmath,amssymb,amsthm,microtype,xcolor}",
        r"\setmainfont{lmroman10-regular.otf}[BoldFont=lmroman10-bold.otf,ItalicFont=lmroman10-italic.otf,BoldItalicFont=lmroman10-bolditalic.otf]",
        LEAN_PREAMBLE.rstrip(),
        r"\usepackage[margin=25mm]{geometry}",
        r"\usepackage[unicode,hidelinks]{hyperref}",
        r"\hypersetup{pdfauthor={LangevinLean Project},bookmarksdepth=2}",
        r"\setlength{\emergencystretch}{3em}",
        r"\setlength{\parskip}{0.4em}",
        r"\setlength{\parindent}{0pt}",
        r"\setcounter{tocdepth}{1}",
        r"\makeatletter",
        r"\renewcommand*\l@section{\@dottedtocline{1}{1.5em}{3.8em}}",
        r"\renewcommand*\@pnumwidth{2.5em}",
        r"\renewcommand*\@tocrmarg{3.5em}",
        r"\makeatother",
        r"\setcounter{secnumdepth}{2}",
        r"\allowdisplaybreaks[2]",
        r"\raggedbottom",
        r"\title{" + heading(title) + r"\\[0.6em]\large Mathematical proofs}",
        r"\author{LangevinLean Project}",
        r"\date{}",
        r"\begin{document}",
        r"\pagenumbering{roman}",
        r"\maketitle",
    ]) + "\n"


class _MathematicalProse(HTMLParser):
    """Keep authored mathematics, omitting explicitly marked source commentary.

    Math is protected before parsing: a less-than sign in TeX is not an HTML
    tag. Never guess whether a sentence is dispensable from words it contains.
    Mixed mathematical/implementation passages must be separated by the author.
    """
    def __init__(self):
        super().__init__(convert_charrefs=False)
        self.output = []
        self.omitted = 0

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if self.omitted:
            if tag not in ('br', 'hr', 'img', 'input', 'meta', 'link'):
                self.omitted += 1
        elif 'formal-note' in attrs.get('class', '').split():
            self.omitted = 1
        else:
            self.output.append(self.get_starttag_text())

    def handle_startendtag(self, tag, attrs):
        if not self.omitted:
            self.output.append(self.get_starttag_text())

    def handle_endtag(self, tag):
        if self.omitted:
            self.omitted -= 1
        else:
            self.output.append('</' + tag + '>')

    def handle_data(self, data):
        if not self.omitted:
            self.output.append(data)

    def handle_entityref(self, name):
        self.handle_data('&' + name + ';')

    def handle_charref(self, name):
        self.handle_data('&#' + name + ';')


def mathematical_prose(value):
    """Return the paper-facing HTML without deleting any unmarked proof prose."""
    from build_site import HELPERS
    formulas = []

    def protect(match):
        formulas.append(match[0])
        return f'PAPERMATHPLACEHOLDER{len(formulas)-1}END'

    parser = _MathematicalProse()
    parser.feed(HELPERS.TEX.sub(protect, value))
    parser.close()
    if parser.omitted:
        raise ValueError('Unclosed formal-note element; refusing to omit subsequent proof prose')
    result = ''.join(parser.output)
    return re.sub(r'PAPERMATHPLACEHOLDER(\d+)END',
                  lambda match: formulas[int(match[1])], result)


def paper_prose(value):
    from build_site import latex_prose
    return latex_prose(mathematical_prose(value))
