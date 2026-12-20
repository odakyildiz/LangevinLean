# Langevin proof document

Open [index.html](index.html) for the common ULA overview: standalone statements
beside Lean, verification commands, a clickable proof diagram, and a searchable
directory of every module and subfile. Each module page pairs the mathematical
proof with the complete Lean source.
Regenerate this complete proof site with `python3 docs/build_site.py` and verify
it with `python3 docs/verify_site.py` from the repository root. Its authored
proofs live in `module_notes.json`; see [the common documentation guide](../../docs/README.md).

## Stationary bias and gradient counts

Projects 11–13 ask how many fixed-step ULA iterations are needed from a
prescribed point to keep the absolute $W_2$ error within tolerance at every
later step. Each page pairs mathematical arguments with the Lean proofs.

The three projects share one preprint, *Matching Wasserstein Bounds for the Unadjusted Langevin Algorithm*
([LaTeX source](./preprint/matching-wasserstein-ula.tex)).

- [Project 11 · Strong convexity](./strong-convex.html)
  · [Section 2 (PDF)](./preprint/matching-wasserstein-ula.pdf#nameddest=section.2)
- [Project 12 · Strict convexity](./strict-convex.html)
  · [Section 3 (PDF)](./preprint/matching-wasserstein-ula.pdf#nameddest=section.3)
- [Project 13 · Convexity](./convex.html)
  · [Section 4 (PDF)](./preprint/matching-wasserstein-ula.pdf#nameddest=section.4)

Project 11 proves bias and count bounds for each strongly convex target and a
sharp worst-case count. Project 12 recovers the same worst-case order with a
uniform midpoint gap at one distance, and shows what can fail under strict
convexity alone. Project 13 gives matching small-error bounds for each fixed
convex target with Lipschitz gradient and finite Gibbs partition function.

## Project 1 teaching document

The extended teaching document remains at `dist/index.html`. It is a single self-contained file:
the mathematical typesetting, fonts, exact Lean excerpts, complete source files,
and interactions all work offline.

`main_theorem.html` and `beginner_guide.html` in this directory
are shortcuts to that teaching document. The editable fragments live under
`templates/` with `.html.inc` extensions; they are build inputs, not pages to
open. Running the builder also recreates the shortcuts, including their section
anchors and a visible link if automatic redirection is disabled.

The main theorem states both Gaussian ULA bounds and reproduces their exact
headers from `CanonicalULA.lean`. The proof gives the deterministic contraction,
local discretization error, and coupling recurrence in `HilbertDalalyan.lean`.
A separate chapter specializes these estimates to Euclidean random variables;
the appendix includes the corresponding source. Each proof step sits beside its source lines, and
the full declaration follows every proof, initially unfolded. On narrow screens,
each Lean box follows its mathematical step. The small toolbar switches to
mathematics only, folds repeated code, or prints the document. Step links can be
bookmarked; full modules at the end can be copied or saved.

The front of the document states the main theorem explicitly, with both
step-size regimes, its assumptions, the meaning of the error terms, and a proof
roadmap. Direct links lead to the full theorem proofs; expandable sections show
the stationary reference process and the exact Lean theorem statements.
The abstract coupling result assumes the listed properties of that process.
The final convergence theorems construct a process with these properties and
take the infimum over initial couplings to obtain the initial Wasserstein
distance.

The Lean notes assume no prior Lean experience. Every statement has a note
explaining its parameters and hypotheses, every proof block has explanations
of its individual source lines, and every section explains its surrounding
module context. Expanded notes span the document width for easier reading.
The beginner guide explains types, goals, `have`, `let`, `:=`, function
application, affine maps, `simp [line]`, `simpa`, and other recurring syntax.
Each note includes a local table of typing shortcuts for its Unicode symbols.
Use **Open Lean notes** to expand all notes together, or open one at a time.
The HTML keeps all explanations offline; optional reference links open the
official Lean documentation and extension abbreviation table.

Regenerate from the repository root after changing source or annotations:

```sh
python3 UnadjustedLangevin/exposition/build_document.py
python3 UnadjustedLangevin/exposition/verify_document.py
```

Building needs Python 3 and Node.js; no package installation or network access
is needed. `vendor/katex/` contains the typesetter, its license, and only the
WOFF2 fonts used in the generated file. The builder renders mathematics before
writing HTML, so malformed formulas fail the build.

`notes_analytic.json`, `notes_probability.json`, and `notes_assembly.json` hold
the mathematical statements and source ranges. The builder checks that every
declaration is present and every nonblank proof-body line is covered exactly
once, in order. The verifier compares all displayed and embedded Lean source
with the actual repository files, checks hashes and links, and rejects external
resources. Lean sources are read directly, never copied into the annotations.

Optional browser verification uses Playwright and an installed Chromium or
Google Chrome:

```sh
node UnadjustedLangevin/exposition/verify_browser.cjs
```

Set `NODE_PATH` to your Playwright package directory if it is not on Node’s
module path. This checks the reading modes, folding, step and module links,
downloads, offline fonts, and layouts from 320 to 1440 pixels.

The original multi-view teaching interface and its generated source archive
have been replaced. The existing `dist/index.html` entry path is retained.
