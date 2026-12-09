# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this repository is

A Lean 4 / Mathlib formalization of the paper *When Finite Free Curves Split* (Hashemi–Hyun,
arXiv:2609.10367, `When Finite Free Curves Split.pdf` at the repo root), together with two
non-code deliverables that are part of the project, not afterthoughts:

- `papers/` — a LaTeX book that explains the formalized paper for undergraduates and early
  graduate students: the mathematics as the library proves it, every departure of the
  formalization from the literature, and every correction to the literature
  (`.claude/book.md`). The previous edition, the formalization plan, is frozen in `papers/old/`.
- `records/` — a log of the formalization process itself. This is also an experiment in
  autoformalization, so each Claude Code session gets its own summary.

Toolchain: `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0` (pinned in `lakefile.toml`; do not bump
without asking), plus `loogle` as a dependency for searching Mathlib.

## Git

Git: the working branch is `master`. **Never create commits**; the user makes every commit
themselves. Leave changes in the working tree and describe them in the session record.

## `formalization.yaml` and the code review

`formalization.yaml` at the repository root is the project's self-report in the
[formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4 standard. It
states the `sorry` count, the axioms, the headline results with their Comparator theorems, and
the paper-to-Lean statement map (`.claude/formalization-yaml.md` has the details). Three rules
govern it:

1. **A change that renames, moves, adds or removes a declaration named in `formalization.yaml`,
   or that changes `comparator.json`, the `sorry` count, the axioms, the book's statement
   map (Appendix A, generated from `alignment`), the license or the tools used, updates
   `formalization.yaml` in the same change.**
2. **`python3 tools/check-formalization-yaml.py` must pass, and so must its `--lean` mode after
   any change to Lean code** (build first).
3. **Every code review (`/code-review`) of this repository runs
   `python3 tools/check-formalization-yaml.py --lean` after `lake build` and reports each line it
   prints as a finding.** The review also checks the diff against rule 1: a diff that breaks rule 1
   without the matching change to `formalization.yaml` is a violation, and so is a stale prose
   field (`description`, `scope`, `fidelity`, `automation`) that the checker cannot see. With
   `--fix`, the review corrects `formalization.yaml` and reruns the checker.

## Where the rest of these instructions are

The files imported at the bottom apply exactly as if they were written here; a session that
changes something they describe updates the file that describes it. If they are not in your
context, read them before starting — `.claude/mathlib-pitfalls/` above all: it is the record of
what this pinned Mathlib does *not* do, and of the Lean traps previous sessions already paid for.

**Size budget.** Claude Code (2.1.283) warns when this file and its imports together exceed
max(120k, the per-file limit) characters, the per-file limit being max(40k, a share of the
context window): 150k for both on a 1M-context model, 120k and 40k on a 200k one. They were
315k until `records/20260928_032418` compacted them. **Keep the total under 100k and every file under
15k**; measure with
`python3 -c "f=['CLAUDE.md']+[l[1:].strip() for l in open('CLAUDE.md') if l[0]=='@'];print(sum(len(open(x).read()) for x in f))"`.
Write instruction files tersely: the current fact and the rule, not the story of how it was
found (that is what `records/` is for). A new pitfall goes in the file of its area — `00` if it is
a general Lean trap — without repeating one already recorded; a new area gets the next number and
its own `@` line. A Mathlib name found present or missing goes in the area's inventory
(`.claude/rules/mathlib-inventory/`), not in the pitfalls.

**Path-scoped rules** (`.claude/rules/`, each with a `paths:` header) are not imported and do not
count against the budget: Claude Code loads one, once per session, when the session reads a file
its header lists. Reference material for one part of the repository belongs there. **Read the
relevant one yourself before discussing or reopening its subject** when no file of that part has
been read. Keep the text in them: an `@` import inside a path-scoped rule loads at startup.

| Path-scoped rule | What is in it | Loaded by |
|---|---|---|
| `.claude/rules/chapter-status.md` | what is proved where, chapter by chapter; routes taken and deliberately not taken; review findings declined on the record | `FiniteFreeCurves/`, `Walsh/`, `Fujie/`, `papers/` |
| `.claude/rules/tomathlib-census.md` | `ToMathlib/`'s counts, how to recompute them, what each directory holds | `ToMathlib/`, book chapters 2 and C |
| `.claude/rules/book-guards.md` | the silent failure modes of the book build and the `make` guards | `papers/` |
| `.claude/rules/mathlib-inventory/01`–`03` | what this pin of Mathlib has and lacks, by the areas of the pitfalls: `01` the paper, Walsh, Fujie (pitfalls `01`, `03`); `02` the Helton–Vinnikov chains (`02`, `04`); `03` function fields to divisibility (`05`, `07`–`09`) — read the relevant one before adding a lemma | `01`: `FiniteFreeCurves/`, `Walsh/`, `Fujie/`, `ToMathlib/`; `02`, `03`: `HeltonVinnikov/`, `ToMathlib/` |
| `.claude/rules/helton-vinnikov/01`–`02` | the Helton–Vinnikov subproject: the real chain to Hanselka's Theorem 4.1, and the Hermitian chain | `HeltonVinnikov/`, book chapters 18–21, the chain's `ToMathlib/` modules |
| `.claude/rules/helton-vinnikov/03`–`07` | the programme that proved Theorem 4.1 (M2–M6, G0–G7): plan and places, Riemann–Roch, dimension and the curve, the incidence, the divisibility and M6's audit — read them before discussing, reopening or upstreaming any of it | the `ToMathlib/` modules it built, `HeltonVinnikov/Hanselka.lean`; `03` and `07` also book chapters 22–24 |

A module renamed or added in a rule's territory changes that rule's `paths:` header
(`.claude/library-rules.md`).

| Imported file | What is in it |
|---|---|
| `.claude/commands.md` | building, typechecking one file, searching Mathlib, reading the paper's PDF |
| `.claude/lean-conventions.md` | the `lakefile.toml` linter settings, and `lia` (never `omega`) |
| `.claude/mathlib-pitfalls/` | `00` recurring Lean traps; then by area: `01` polynomials, calculus, matrices; `02` trace and bilinear forms, power and Laurent series, Dedekind domains (the real Helton–Vinnikov chain); `03` analysis, finsets, combinatorics (the paper's §§3–8, App. A–B); `04` the Hermitian chain; `05` function fields; `06` moving the pin; `07` dimension, graded rings, `Proj`; `08` tensor products, fibre powers, the incidence; `09` dual numbers, derivations, dominance, change of constants (traps only; each area's Mathlib inventory is path-scoped, above) |
| `.claude/repository-layout.md` | the five libraries, and the rules for the three subprojects |
| `.claude/library-rules.md` | structural rules for the main library and `ToMathlib/` |
| `.claude/mathematics.md` | the paper's mathematics, the results table, the "use Mathlib's definition" rule |
| `.claude/book.md` | the book: its three requirements, layout, excerpt and box mechanics, generated appendices, keeping it in sync with the code |
| `.claude/records.md` | what a session record must contain |
| `.claude/comparator.md` | the Comparator setup in `comparator/` |
| `.claude/formalization-yaml.md` | `formalization.yaml`: its fields, checker and rules |

@.claude/commands.md
@.claude/lean-conventions.md
@.claude/mathlib-pitfalls/00-recurring-traps.md
@.claude/mathlib-pitfalls/01-chapters-3-to-5.md
@.claude/mathlib-pitfalls/02-helton-vinnikov-real-chain.md
@.claude/mathlib-pitfalls/03-chapters-6-to-15.md
@.claude/mathlib-pitfalls/04-hermitian-chain.md
@.claude/mathlib-pitfalls/05-function-fields.md
@.claude/mathlib-pitfalls/06-pin-moves.md
@.claude/mathlib-pitfalls/07-dimension-and-the-curve.md
@.claude/mathlib-pitfalls/08-fibre-powers-and-incidence.md
@.claude/mathlib-pitfalls/09-dominance-and-divisibility.md
@.claude/repository-layout.md
@.claude/library-rules.md
@.claude/mathematics.md
@.claude/book.md
@.claude/records.md
@.claude/comparator.md
@.claude/formalization-yaml.md
