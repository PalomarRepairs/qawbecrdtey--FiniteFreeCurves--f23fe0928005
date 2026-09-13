# Session 2026-09-12 08:27:29 UTC — write the book

## Prompt

> Please write a book based on `When Finite Free Curves Split.pdf`. The book is going to describe
> the outline of what's going to be formalized in which order, and for each milestone will explain
> them by showing definitions, lemmas, and more, so that undergraduates and early graduates will
> be able to understand. If you have any questions, please feel free to ask me.

(The session started with `/clear`; the prompt above is the first real prompt.)

## State at start

- Repository as left by the `/init` session (`records/20260912_075626`): skeleton project, no
  Lean modules beyond `FiniteFreeCurves/Basic.lean`, empty `papers/`, empty `HeltonVinnikov/`
  directory at the repo root (created by the user before this session; unused, left as is).
- `CLAUDE.md` fixes the book layout: `papers/main.tex` → `chapter-X/section-Y.tex` →
  `chapter-X/section-Y/subsection-Z.tex`.

## What was done

### Reading the paper

Extracted the full text with `pypdf` (47 pages) into the scratchpad and read all of it:
Sections 1–8 and Appendices A–C. Formulas with garbled symbols were reconstructed from
context; nothing had to be asked.

### The book (`papers/`)

Written from scratch, 14 chapters, ~115 subsection files, compiled with `latexmk -pdf -lualatex`
(LuaLaTeX + `unicode-math` so that Lean Unicode in listings prints as written; fonts Latin
Modern + DejaVu Sans Mono, all present on the machine). Bibliography via biblatex/biber
(`papers/refs.bib`).

Structure (Part / chapter → paper section):

- I Orientation: ch. 1 Introduction (story, ground rules, assumption policy, dependency graph
  as TikZ figure, order of milestones, out-of-scope list, Lean reading guide).
- II Foundations (§2): ch. 2 polynomials/root vectors, ch. 3 convolution, ch. 4 score /
  information / Hermite / root map.
- III Curve (§3): ch. 5 curves and pencils, ch. 6 Theorem 1.1, ch. 7 Theorem 1.2 + Cor. 1.3.
- IV Equality (§4): ch. 8.
- V Beyond equality (§5–7): ch. 9, 10, 11.
- VI Helton–Vinnikov subproject: ch. 12 (statement, single-assumption interface, consumers,
  proof strategies, plan).
- VII Outlook: ch. 13 (Conjecture 8.1, Questions 8.2–8.5, Appendices A–C).
- Appendix A: correspondence tables (every numbered paper statement → book section → planned
  Lean name), milestone order, planned file layout, status/maintenance rules.

Every paper statement has a "Milestone" box (planned Lean file, planned signature,
dependencies, status), external theorems have orange "Assumption" boxes, and representation
decisions are in grey "Why it is stated this way in Lean" boxes.

### Mathematical/planning decisions recorded in the book (non-obvious ones)

1. **Theorem 1.2 does not need Helton–Vinnikov.** The paper's proof uses the defect identity
   only in the case "all output slopes equal"; variance additivity replaces it
   (book §7.2.2, Lemma 7.4). So the split classification depends only on Fujie's theorem.
2. **Half of Fujie's atom theorem is provable in-project.** Part (i) (atoms and exact
   multiplicities) follows from the paper's own Theorem 6.1 identity (72) with zero velocities;
   only part (ii) ("every repeated output root is an atom") is assumed (book §3.4.2, §10.1.2).
3. **One-sided score transport needs no limiting argument.** The heat-flow proof of (25) gives
   `D₁Ω s(α) = s(γ)` directly for non-simple β (book §4.4.3), removing the approximation step
   in the paper's proof of Corollary 3.2 and Theorem 5.2.
4. **de Bruijn (55) is proved in-project** from "heat flow moves roots by the score", so the
   whole of §4 rests on Theorem 1.1 only (book §8.2.2).
5. **Convolution is defined by the coefficient formula**, associativity and the frozen operator
   come from the differential symbol (paper (108)), `H_{n,τ}` is defined by the heat operator
   (no square roots), entropy power is defined as `(∏ gaps²)^{2/(n(n-1))}` (correct at repeated
   roots with no case split), reciprocal Fisher information with an `if`.
6. **Representation choices:** root vectors are `Fin n → ℝ` with explicit sums of squares for
   norms; roots are Mathlib multisets, sorted only where the paper differentiates; `Ω`'s
   Jacobian is `fderiv`, with the IFT theorem making it honest at simple outputs; ternary forms
   are families `ℝ → ℝ → ℝ[X]` with homogeneous coefficient dependence; the HV interface is a
   single `theorem heltonVinnikov … := by sorry` in `HeltonVinnikov/Statement.lean`.
7. **Out of scope for now** (listed in book §1.3.3): normalization/genus/irreducibility parts of
   Theorem 7.4 and Cor. 7.7, Rouché-based multiset convergence in Theorem 6.1 (not needed in
   the simple-base-pair setting), the bridge `Polynomial.discr = ∏ gaps²`, the appendices.
8. **Nonnegativity of the one-sided Jacobian** (GVSS Lemma 3.4) is planned through the
   Hermite–Kakeya–Obreschkoff interlacing theorem, which becomes a milestone of its own.
9. **HV proof route recommendation:** Hanselka's algebraic proof (J. Algebra 2017), because it
   is algebraic and covers singular curves (split curves are singular). Flagged as "from memory
   of the literature, verify against the sources before writing Lean".

### Lean elaboration check of the quoted statements

Scratch file `BookCheck.lean` (scratchpad, not in the repo) containing the definitions and
theorem statements quoted in chapters 2–8 and 12 (proofs `sorry`), typechecked with
`lake env lean` against the pinned Mathlib. See "Results" below.

### Mathlib facts found (by grep in `.lake/packages/mathlib`, no loogle needed)

- `Polynomial.Splits (f : R[X]) : Prop` (no ring hom argument at this version),
  `splits_iff_card_roots`, `card_roots'`, `roots_multiset_prod_X_sub_C`, `count_roots`,
  `mem_roots`, `rootMultiplicity`, `derivative_rootMultiplicity_of_root` (CharZero).
- Rolle for polynomials: `Polynomial.card_roots_le_derivative`,
  `card_roots_toFinset_le_derivative` (Analysis/Calculus/LocalExtr/Polynomial.lean).
- `Polynomial.hermite : ℕ → ℤ[X]` (probabilists'), `hermite_succ`, `coeff_hermite_explicit`,
  `hermite_eq_deriv_gaussian`; no ODE, no real-rootedness.
- `Matrix.charpoly`, `eval_charpoly`, `Matrix.IsSymm`, `isHermitian_iff_isSymm`,
  `IsHermitian.spectral_theorem`, `eigenvalues`, `eigenvectorBasis`, `det_eq_prod_eigenvalues`.
- `Polynomial.discr` exists (RingTheory/Polynomial/Resultant/Basic.lean, via Sylvester matrix)
  with only degree ≤ 3 lemmas; no product-of-gaps formula.
- `doublyStochastic` (Analysis/Convex/DoublyStochasticMatrix.lean).
- Implicit function theorem: `Analysis/Calculus/Implicit.lean`, C^k version in
  `ImplicitContDiff.lean`.
- `MvPolynomial.IsHomogeneous`, `homogeneousComponent`.
- **Pitfall found:** at this Mathlib version `Finset.antidiagonal` (root namespace) resolves to
  the `Set.IsPWO` version from `Data/Finset/MulAntidiagonal.lean`; the generic
  `HasAntidiagonal` one must be written `Finset.HasAntidiagonal.antidiagonal k` from outside
  `namespace Finset`. Book updated accordingly.
- Notation `notation:70 p " ⊞[" n "] " q => …` without precedences on `p`, `q` swallows a
  following `=`; the book uses `p:71 … q:71`.

## Results

- **Book:** `papers/main.pdf`, 103 pages, builds with `latexmk -pdf -lualatex main.tex`
  (from `papers/`), zero LaTeX errors, zero undefined references, zero missing glyphs (a
  luaotfload fallback to Latin Modern Math / DejaVu Sans supplies `ℓ ⊓ ⊔ ⋃ 𝒟 𝒩 𝒱 𝓕` in the
  monospace listings). A dozen mildly overfull lines remain (long Lean identifiers in prose; max
  ~47pt). Note: latexmk did not rerun biber after new citations were added late in the session;
  `biber main` had to be run by hand once, after which the bibliography is complete.
- **Lean elaboration check:** `BookCheck.lean` (scratchpad) typechecks with `lake env lean`
  against Mathlib v4.33.1 with 0 errors; every declaration is a `sorry`-stubbed statement.
  So every Lean definition and theorem signature displayed in chapters 2–8 and 12 of the book is
  a well-typed Lean statement. Three fixes were needed and are reflected in the book:
  `Finset.HasAntidiagonal.antidiagonal` instead of `Finset.antidiagonal`, notation precedences
  `p:71 … q:71`, and explicit `ℝ` annotations on `t` in two `HasDerivAt` statements (`t / (n - 1)`
  and `t • B` otherwise elaborate with `t : ℕ`).
- **Not checked:** the statements in chapters 9–11 and 13 that use helper objects whose
  definitions are only sketched (`CollisionData`, `Composition'`, `curvePolyAffine`, `localEq`,
  `collisionComposition`, `coordSubspace`). The book says so in Appendix A.2.1.

## Lean code written

None in the repository. No `sorry`s in the repository. The scratch check file lives only in the
session scratchpad.

## Dead ends

- First LaTeX build: `\PP^2_\R`-style subscripts with a macro argument break under
  `unicode-math` ("Missing { inserted"); fixed by bracing all `_\macro` subscripts.
- First Lean check: the two pitfalls listed above (antidiagonal name, notation precedence).

## Open questions for the user

- Chapter/section numbering scheme chosen: `chapter-1 … chapter-13`, `chapter-A` for the
  appendix. Fine to rename.
- The book is in English; nothing was said about language.
- Depth: each milestone has a proof sketch and a planned signature; proofs are not written out
  in full. If a more textbook-like level of detail is wanted for some chapter, say which.

## Files touched

- `papers/`: `main.tex`, `preamble.tex`, `refs.bib`, `chapter-{1..13,A}/…` (all new),
  `papers/.gitignore` (LaTeX build artifacts; `main.pdf` is not ignored, decide whether to
  commit it).
- `records/20260912_082729/summary.md` (this file).
- Nothing under `FiniteFreeCurves/` was changed.

## Follow-up prompt (same session)

> Please also write a Makefile under `papers/`, so that calling `make` will build the book PDF,
> and `make clean` will clean all files generated during `make`, including the PDF.

Added `papers/Makefile`: `make` runs `latexmk -pdf -lualatex -bibtex main.tex` with all
`chapter-*/**/*.tex`, `preamble.tex` and `refs.bib` as prerequisites; `make clean` runs
`latexmk -C` and removes the biber leftovers (`.bbl`, `.bcf`, `.blg`, `.run.xml`) and the log
files. Verified: `make clean` leaves only sources; `make` from a clean tree rebuilds the PDF
with the bibliography resolved (latexmk's own biber handling works from a clean state; the
earlier "rerun Biber" problem only occurred in an incremental rebuild). `papers/.gitignore` now
also ignores `main.pdf` and `make.log`, since the PDF is a build product; remove the line if
the PDF should be committed. The build instructions in the book (Appendix A.2.2, comments in
`main.tex`/`preamble.tex`) now say `make`.

## Follow-up prompt 2 (same session)

> I looked at the paper, and each inline code block have their spaces removed. Please check
> that, and make a fix.

Cause: `\lean{…}` and `\file{…}` had been switched to `\path` from the `url` package (to let long
Lean identifiers break across lines), and `url` drops spaces by default. Fix: pass the `url`
options `obeyspaces,spaces` (print spaces, allow breaks at them). Because `biblatex` loads `url`
before the preamble reaches it, a plain `\usepackage[…]{url}` gives an option clash; the options
are set with `\PassOptionsToPackage{obeyspaces,spaces}{url}` as the first line of
`preamble.tex`. Verified by extracting the PDF text with `pypdf`: `p.roots.card = p.natDegree`,
`1 / 0 = 0`, `X - C (α i)`, `∑ i, f i`, `p.coeff (n - k)` all appear with their spaces.
Build is clean (0 errors, 0 undefined references, 103 pages).
