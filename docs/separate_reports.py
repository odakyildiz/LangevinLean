"""Authored website content and citation metadata for PBGSO and latent diffusion."""
from __future__ import annotations

import hashlib
import json

from build_site import ROOT
from report_citations import overview_page

TITLES = {'PBGSO': 'Particle-based Generalised Stochastic Optimisation',
          'LatentDiffusion': 'Training Latent Diffusion Models with Interacting Particle Algorithms'}


def inventory(library):
    if library == 'PBGSO':
        from build_pbgso import source_inventory
    else:
        from build_latent_diffusion import source_inventory
    return source_inventory()


def notes(library):
    path = ROOT / library / 'exposition/module_notes.json'
    return json.loads(path.read_text()) if path.is_file() else {}


def argument(library):
    path = ROOT / library / 'exposition/argument.json'
    data = json.loads(path.read_text()) if path.is_file() else {}
    return {'parts': data.get('parts', []), 'roadmap': data.get('roadmap', [])}


def roadmap_nodes(library):
    if library == 'PBGSO':
        from pbgso_overview import ROADMAP, APPENDIX_ROADMAP
        return ROADMAP + APPENDIX_ROADMAP
    return []


def report_revision(library):
    """Content revision: the authored inputs and the Lean sources they cite."""
    sources, _ = inventory(library)
    authored = notes(library)
    proof = argument(library)
    nodes = proof['roadmap'] or roadmap_nodes(library)
    if not proof['parts'] or not nodes:
        raise ValueError(f'{library}: missing sequential argument or roadmap')
    for node in nodes:
        steps = authored.get(node['file'], {}).get('steps', [])
        explained = [step for step in steps if node['declaration'] in step['declarations']]
        if not explained or any(not step.get('body') or not step.get('lean') for step in explained):
            raise ValueError(f'{library}: roadmap target lacks mathematics and Lean correspondence: {node}')
    overview_inputs = (['docs/pbgso_overview.py'] if library == 'PBGSO' else
                       ['docs/build_latent_diffusion.py', 'docs/latent_diffusion_paper.py',
                        'docs/latent_diffusion_regularity.py'])
    content = {'notes': authored, 'argument': proof,
               'overview': {path: hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
                            for path in overview_inputs + ['docs/references.py', 'docs/separate_reports.py']},
               'sources': {path: hashlib.sha256(source.encode()).hexdigest()
                           for path, source in sorted(sources.items())}}
    return hashlib.sha256(json.dumps(content, sort_keys=True, ensure_ascii=False).encode()).hexdigest()[:12]


def plans():
    """Report identities for the bibliography files."""
    return {library: {'title': title, 'revision': report_revision(library),
                      'page': overview_page(library)}
            for library, title in TITLES.items()}


def authoring_inputs():
    return ['docs/separate_reports.py'] + [f'{library}/exposition/{name}' for library in TITLES
                                           for name in ('module_notes.json', 'argument.json')]
