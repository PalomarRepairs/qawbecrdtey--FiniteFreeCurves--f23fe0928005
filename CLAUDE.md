# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this repository is

A Lean 4 / Mathlib formalization of the paper *When Finite Free Curves Split* (Hashemi–Hyun,
arXiv:2609.10367, `When Finite Free Curves Split.pdf` at the repo root), together with two
non-code deliverables that are part of the project, not afterthoughts:

- `papers/` — a LaTeX book that lays out *what* is formalized, *in which order*, and explains each
  milestone (definitions, lemmas, proof ideas) for undergraduates and early graduate students.
- `records/` — a log of the formalization process itself. This is also an experiment in
  autoformalization, so each Claude Code session gets its own summary.

Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` (pinned in `lakefile.toml`; do not bump
without asking), plus `loogle` as a dependency for searching Mathlib.

## Commands

```bash
lake build                                   # build the whole library (default target FiniteFreeCurves)
lake build FiniteFreeCurves.Basic            # build one module
lake env lean FiniteFreeCurves/Foo.lean      # typecheck a single file, prints errors/warnings/#eval output
lake exe cache get                           # fetch Mathlib .oleans (already present in .lake/; only needed after a fresh clone)
```

Mathlib is prebuilt in `.lake/packages/mathlib`; never run `lake build Mathlib` or `lake update`
(the latter would move the pinned revision and force a multi-hour rebuild).

There is no test suite. "Tests" are: the file compiles with no `sorry` warnings, and
`#check`/`example` blocks placed at the bottom of a file while developing (remove before finishing).

### Searching Mathlib

Loogle is built into the workspace. From the command line:

```bash
lake exe loogle 'Polynomial.roots'                         # by constant
lake exe loogle '⊢ Polynomial.natDegree (_ * _) = _'        # by conclusion shape
lake exe loogle --json 'Multiset.card, Polynomial.roots'    # machine-readable
lake exe loogle -i                                          # interactive, reads queries from stdin
```

The first call builds and caches a search index next to the Mathlib `.olean`s (slow, minutes);
later calls take seconds. The `#find` command from `Loogle.FindCommand` also works inside a Lean
file, but never leave `import Loogle...` in a committed module — it is a search tool, not a
dependency of the mathematics.

Other in-file search tools that work without extra imports: `exact?`, `apply?`, `rw?`, `simp?`,
`#check @Name`, `#print Name`.

## Lean conventions enforced by `lakefile.toml`

- `weak.linter.mathlibStandardSet = true`: Mathlib's style linters run on this project. Treat
  linter warnings as errors to fix (docstrings on `def`/`theorem`, line length 100, no
  trailing `.` in names, etc.).
- `relaxedAutoImplicit = false`: only single-letter auto-bound implicits are allowed. Declare
  variables explicitly.
- `maxSynthPendingDepth = 3`, `pp.unicode.fun = true`.

Git: the working branch is `master`. **Never create commits**; the user makes every commit
themselves. Leave changes in the working tree and describe them in the session record.

Structural rules:

- `FiniteFreeCurves.lean` is the library root and must `import` every module under
  `FiniteFreeCurves/`. A file not reachable from the root is not built by `lake build`.
- `FiniteFreeCurves/Basic.lean` is the template placeholder (`def hello := "world"`); replace it
  rather than building on it.
- Organise modules by the paper's sections (see below), e.g. `FiniteFreeCurves/Convolution/…`,
  `FiniteFreeCurves/Score/…`, `FiniteFreeCurves/Curve/…`. One paper concept per file, small files.
- Every `theorem`/`def` that corresponds to a numbered statement in the paper carries a docstring
  naming it (`/-- Paper Lemma 3.4: common collapse time. -/`). This is what ties the Lean code,
  the book, and the records together.
- `sorry` is allowed only as an explicit, documented stub for a milestone that is planned but not
  yet done; list every open `sorry` in the session record.

### The Helton–Vinnikov subproject (`FiniteFreeCurves/HeltonVinnikov/`)

Theorem 1.1 rests on the Helton–Vinnikov theorem (the Lax conjecture in three variables): a
ternary form hyperbolic in the `x` direction with `h(1,0,0) = 1` is `det(xI − yA − tB)` for real
symmetric `A, B`. Mathlib does not have it. The user's decision:

- It is a **separate subproject** living under `FiniteFreeCurves/HeltonVinnikov/`, with its own
  chapter in the book. It is to be *proved eventually*, not assumed permanently.
- Until then, the rest of the development may take it as an assumption. Keep that assumption in one
  place (a single named statement in the subproject, stubbed with a documented `sorry` or stated as
  an explicit hypothesis on the theorems that use it), so that finishing the subproject discharges it
  without touching the consumers. Do not scatter ad-hoc `axiom`s.
- Every session that touches the consumers must leave the assumption's statement unchanged unless
  the change is recorded in the session summary and mirrored in the book.

## The mathematics, at the level needed to navigate the paper

Objects (paper Sections 1–2): monic degree-`n` real-rooted polynomials `P_α = ∏(x − α_i)`, the
finite free additive convolution `⊞_n` (Walsh / Marcus–Spielman–Srivastava; coefficient formula in
Section 2), the score vector `s(α)_i = Σ_{j≠i} 1/(α_i − α_j)`, finite free Fisher information
`Φ_n`, entropy `χ_n`, entropy power `N_n`, and the Hermite polynomials `H_{n,τ}` with
`H_{n,τ} ⊞_n H_{n,σ} = H_{n,τ+σ}`. The root map is `Ω(α,β)` (roots of `P_α ⊞_n P_β`) with
Jacobian `J = DΩ`.

The central geometric object (Section 3): for velocity directions `w = u ⊕ v ∈ ℝ^{2n}`, the
ternary form `h_w(x,y,t) = F_n(x, yα + tu, yβ + tv)` and the *finite free curve*
`C_w = V(h_w) ⊂ ℙ²_ℝ`. `h_w` is hyperbolic in the `x` direction; Helton–Vinnikov gives
`h_w = det(xI − yA_w − tB_w)` with real symmetric `A_w, B_w`.

Main results and where they are proved:

| Statement | Content | Section |
|---|---|---|
| Theorem 1.1 (matrix defect) | `‖w‖² − ‖Jw‖² + 2n ū v̄ = ‖off_{A_w}(B_w)‖²_F` | 3 |
| Theorem 1.2 (split classification) | `h_{u⊕v}` splits into `n` real lines iff `u = a·1 + c·α°`, `v = b·1 + c·β°`; split locus `L_{α,β}` is 3-dimensional | 3 |
| Corollary 1.3 (unit singular direction) | `J` restricted to centered directions has operator norm 1, singular value 1 simple, kernel `span{α°⊕β°}` | 3 |
| Theorem 1.5 (Hermite equality) | Equality in finite free Stam / entropy-power iff both inputs are translated, positively scaled `He_n` | 4 |
| Section 5 | Strict contraction of the root map under convolution (uses Fujie's multiplicity theorem) | 5 |
| Theorem 6.x | Tangent convolution at a collision; discriminant and information at the boundary | 6 |
| Theorem 1.6 / 7.x | Real singularities of `C_w` are ordinary multiple points, in at most one fiber; ≥ `2n−2` non-real discriminant zeros for `n ≥ 3`; entropy detects the equality direction | 7 |
| Section 8 | Open questions (Conjecture 8.1) | 8 |

Dependency order for formalization follows the paper: Section 2 (convolution, score, Hermite
identities) → Section 3 (curve, defect, split locus) → Section 4 (equality) → Sections 5–7.
Section 4 needs Corollary 1.3, which needs Theorems 1.1–1.2.

### Reading the PDF

`pdftotext`/poppler are not installed, so the `Read` tool cannot render the PDF. Extract text with
Python instead (`pypdf` is available):

```bash
python3 -c 'import pypdf; r=pypdf.PdfReader("When Finite Free Curves Split.pdf"); print("\n".join(p.extract_text() for p in r.pages))'
```

Math symbols come out garbled (`∥𝑤∥ 2 2` for `‖w‖₂²`); read formulas in context or ask the user
when a statement is ambiguous.

## The book (`papers/`)

Layout the user has fixed: `papers/main.tex` includes `papers/chapter-X/section-Y.tex`, which
includes `papers/chapter-X/section-Y/subsection-Z.tex`. Build with `latexmk -pdf main.tex` from
`papers/` (`latexmk`, `pdflatex`, `lualatex`, `xelatex` are installed).

Purpose and audience: the book is the formalization *plan and explanation*, readable by
undergraduates and early graduates. The Helton–Vinnikov subproject gets its own chapter. Each milestone gets its definitions, the lemmas it needs, why
they are stated the way they are in Lean (e.g. which Mathlib notion of polynomial roots is used),
and the correspondence to the paper's numbering. Keep the book in sync with the Lean code: when a
statement's Lean form changes, update the corresponding subsection in the same session.

## Session records (`records/`)

Every Claude Code session writes `records/YYYYMMDD_HHMMSS/` where the timestamp is the time the
session's *first prompt* was sent, in UTC (the machine clock; confirmed by the user). At minimum the directory
contains a `summary.md` covering: the prompt(s) given, what was attempted, what compiled, open
`sorry`s, dead ends and why they failed, and Mathlib lemmas that were searched for and found or
missing. Write it before ending the session, and update it if the session continues. The point is
to make the autoformalization process reproducible and analysable, so record failures as carefully
as successes.
