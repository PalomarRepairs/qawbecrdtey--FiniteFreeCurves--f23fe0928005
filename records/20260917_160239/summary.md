# Session 20260917_160239 — Helton–Vinnikov: reading Hanselka, designing the subproject, and the reduction

## Prompts

1. "Now let's work on Helton-Vinnikov Theorem. Let's follow Hanselka's route. Before starting
   the implementation, please thoroughly read the proof, design how the proof should be
   organized, and only after that start formalizing."
2. (mid-turn) "If doing all at once is too much, then please split it into milestones just like
   the main project, and then work on it step by step, so that you may take a break between
   milestones."

## What was done

Read Hanselka's paper in full, designed the subproject as a milestone chain, and implemented the
first three milestones: **`FiniteFree.heltonVinnikov` is now proved**, and the project's single
`sorry` has moved one layer down, to Hanselka's Theorem 1.

## Reading the source

Downloaded `arXiv:1610.06634` (Christoph Hanselka, *Characteristic polynomials of symmetric
matrices over the univariate polynomial ring*, = J. Algebra 487 (2017) 340–356) and extracted
its text with `pypdf`. 14 pages, read in full. Also checked `arXiv:2101.03589` (Stefan–Welters,
"A short proof of the symmetric determinantal representation of polynomials"), which turned out
to be about the *HMV* theorem — every real polynomial has *some* symmetric determinantal
representation, of unconstrained size and with no definiteness — and is therefore irrelevant.

**Hanselka Theorem 1.** `f ∈ R[x][t]` monic in `t`, real-rooted at every `a ∈ R` (`R` real
closed), is `det(t I − M)` for a symmetric `M ∈ Sym_n R[x]`, `n = deg_t f`.
**Theorem 2 (Helton–Vinnikov)** is derived from it in §6 by a single degree argument.

Proof of Theorem 1 for irreducible `f`, with the ingredient each step needs:

| step | statement | ingredient |
|---|---|---|
| (a) | reduce to `f` irreducible | Gauss + block diagonal matrices |
| (b) | `B` = integral closure of `A = R[x]` in `L = K[t]/(f)`; codifferent `∆ = ∆(B|A)` | Mathlib has `integralClosure`, `differentIdeal`, `FractionalIdeal.dual` |
| (c) | real-rootedness ⟹ `B|A` unramified at every real prime (Cor 3.5) | `f` splits over `R((x))` (Lem 3.3, 3.4): **Newton–Puiseux** |
| (d) | unramified ⟹ the prime does not divide `∆` (Lem 2.3) | Dedekind's different theorem |
| (e) | `∆ = c I²` with `c` a sum of squares (Cor 4.2) | **2-divisibility of `Cl(B ⊗ ℂ)` (Thm 4.1)** |
| (f) | `(a,b) ↦ Tr_{L|K}(abc)` is unimodular on `I` (Lem 2.1, Bender) | trace forms, fractional-ideal duality |
| (g) | a unimodular form over `k[x]` has an orthogonal basis with *constant* diagonal (Thm 1.2) | Harder/Djoković, not in Mathlib |
| (h) | those constants are positive | Sylvester: signature of the trace form counts distinct real roots (Lem 1.1) |
| (i) | `M` := matrix of multiplication by `t` in that basis | linear algebra |

### The feasibility finding

Step (e) rests on **the divisibility of the class group of a smooth affine curve over ℂ**, i.e.
surjectivity of multiplication by `n` on the Jacobian. Mathlib has Dedekind domains, fractional
ideals, class groups and the different ideal, but **no Jacobians, no Riemann–Roch, no
Abel–Jacobi**; step (c) needs Newton–Puiseux, also absent. Steps (g) and (h) are each a serious
but ordinary Mathlib-scale development. Steps (a), (b), (d), (f), (i) are reachable today.

So Hanselka's route is the right choice (it is the only algebraic proof valid for singular
curves, which the split forms of Theorem 1.1 are) but it cannot be finished now. The response
was to lay the subproject out as a milestone chain and to prove, completely, the part *above*
Theorem 1 — which is exactly the part that is specific to this project's representation of
forms. The design is in
`/tmp/claude-1000/.../scratchpad/DESIGN.md` (scratchpad, not committed; its content is now in
the book, chapter 14 §3).

## The milestone chain (book, chapter 14 §14.3.3–§14.3.4)

| milestone | file | status |
|---|---|---|
| `ms:hv-bivariate` | `HeltonVinnikov/Bivariate.lean` | **done** |
| `ms:hv-degree` | `HeltonVinnikov/Degree.lean` | **done** |
| `ms:hv-reduction` | `HeltonVinnikov/Reduction.lean`, `Statement.lean` | **done** |
| `ms:hv-hanselka` | `HeltonVinnikov/Hanselka.lean` | **assumed** (the one `sorry`) |
| `ms:hv-easy` | `HeltonVinnikov/Easy.lean` | **dropped** in the follow-up (see below) |
| `ms:hv-irreducible` | `HeltonVinnikov/Irreducible.lean` | planned — step (a) |
| `ms:hv-sylvester` | `HeltonVinnikov/Sylvester.lean` | planned — step (h) |
| `ms:hv-unramified` | `HeltonVinnikov/Unramified.lean` | planned — step (c), needs Puiseux |
| `ms:hv-codifferent` | `HeltonVinnikov/Codifferent.lean` | planned — steps (b), (d), (f) |
| `ms:hv-classgroup` | `HeltonVinnikov/ClassGroup.lean` | planned — step (e), **the deep input** |
| `ms:hv-harder` | `HeltonVinnikov/Harder.lean` | planned — step (g) |
| `ms:hv-main` | `HeltonVinnikov/Main.lean` | planned — step (i), assembly |

## What compiled

`lake build` is green over all five libraries (3255 jobs). **Exactly one `sorry` in the
package**, `HeltonVinnikov.hanselka`; `#print axioms FiniteFree.heltonVinnikov` shows
`[propext, sorryAx, Classical.choice, Quot.sound]` (the `sorryAx` is that one), and the three
new reduction theorems are `sorryAx`-free. The statement of `FiniteFree.heltonVinnikov` is
**unchanged**, so no consumer is affected; no module of `FiniteFreeCurves/` imports anything of
`HeltonVinnikov/` yet.

### New files

* `HeltonVinnikov/Bivariate.lean` — `RealRootedFamily (f : ℝ[X][X])` (`∀ a : ℝ, RealRooted
  (f.map (evalRingHom a))`), closure under products and monic factors, and the easy direction
  `realRootedFamily_charpoly` (the charpoly of a symmetric matrix over `ℝ[x]` is real rooted).
* `HeltonVinnikov/Hanselka.lean` — `hanselka`, the one assumption, with the proof skeleton and
  the feasibility finding in its module docstring.
* `HeltonVinnikov/Degree.lean` — Hanselka §6:
  `sum_sq_apply_eq_charpoly_coeff (hn : 2 ≤ n) (hS : S.IsSymm) : ∑ i, ∑ j, S i j ^ 2 =
  S.charpoly.coeff (n-1) ^ 2 - 2 * S.charpoly.coeff (n-2)`;
  `natDegree_le_one_of_isSymm` (Cor 6.2, no hypothesis on `n`); `exists_isSymm_map_C_add_X_smul`
  — the last of these moved to `ToMathlib/LinearAlgebra/Matrix/Polynomial.lean` in the code
  review below.
* `HeltonVinnikov/Reduction.lean` — `exists_bivariate` (dehomogenise at `t = 1`) and
  `represents_of_forall_charpoly` (rehomogenise).
* `HeltonVinnikov/Statement.lean` — rewritten: `heltonVinnikov` **proved** from the above.
* `ToMathlib/Algebra/Polynomial/Degree/Lemmas.lean` — `Polynomial.coeff_sq_two_mul`,
  `Polynomial.natDegree_sum_sq : (∑ i ∈ s, f i ^ 2).natDegree = 2 * s.sup fun i ↦ (f i).natDegree`
  over `[CommRing R] [LinearOrder R] [IsStrictOrderedRing R]`.
* `ToMathlib/Algebra/MvPolynomial/Eval.lean` — `MvPolynomial.eval_aeval`.
* `ToMathlib/Algebra/MvPolynomial/Degrees.lean` — `MvPolynomial.natDegree_aeval_le`.
* `ToMathlib/RingTheory/MvPolynomial/Homogeneous.lean` — `MvPolynomial.IsHomogeneous.eval_smul`.

### Edited

* `ToMathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean` — added `Matrix.charpoly_smul :
  (c • M).charpoly = M.charpoly.scaleRoots c`, proved from `charpoly_coeff_eq_sum_minors` and
  `det_smul`; module docstring reorganised (the file now holds two unrelated lemmas with the
  same Mathlib destination).
* `FiniteFreeCurves/Curve/TernaryForm.lean` — added `IsMonicTernaryForm.scaleRoots :
  h (c * y) (c * t) = (h y t).scaleRoots c`, the only consequence of homogeneity the whole
  reduction uses. Also swapped the `Mathlib.RingTheory.MvPolynomial.Homogeneous` import for the
  `ToMathlib` one (which re-exports it).
* `ToMathlib.lean`, `HeltonVinnikov.lean` — roots.
* `papers/` — see below.

## Mathematical route of the reduction (what replaced what)

Hanselka's Proposition 6.1 is stated for an arbitrary real valuation: rescale `M` by an entry of
minimal value, the reduction is a nonzero symmetric matrix over a formally real residue field,
hence not nilpotent, hence the degree bound is attained. Over `ℝ[x]` the same content is
available with no valuations: for a real symmetric `S`,
`∑ᵢⱼ Sᵢⱼ² = trace(S²) = c_{n-1}² − 2c_{n-2}`, and over `ℝ[x]` the degree of a sum of squares is
*twice* the largest degree of a summand, because leading coefficients of squares cannot cancel.
"Nonzero symmetric ⟹ not nilpotent" becomes "a sum of squares does not cancel".

Getting the coefficient identity over a general commutative ring (`2 * charpoly.coeff (n-2) =
trace² − trace(M²)`) would need a `Finset.powersetCard 2` computation on
`charpoly_coeff_eq_sum_minors`, which is awkward. Over `ℝ` it is instead Vieta applied to the
eigenvalues: `rootPoly hH.eigenvalues = S.charpoly` and then the main library's
`FiniteFree.coeff_rootPoly_succ` / `two_mul_coeff_rootPoly`, with
`Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow` for `∑ λᵢ² = trace(S²)`. This deliberately
avoids `FiniteFree.sum_sq_sortedRoots_charpoly` (`Curve/Pencil.lean`), which is the same fact
phrased with `sortedRoots`: the subproject must not import the curve chapter, and the eigenvalue
route is a different derivation, not a copy.

The rehomogenisation is pure scaling: `h (cy) (ct) = (h y t).scaleRoots c` on one side,
`(c • M).charpoly = M.charpoly.scaleRoots c` on the other. Every `(y, t)` with `t ≠ 0` is
`t·(y/t, 1)` and every `(y, 0)` is `y·(1, 0)` — including `(0,0)`, which needs no separate case.
The single point `(1, 0)` is the one scaling cannot reach from the line `t = 1`, and it is
settled by a density argument in `t`: both `(h 1 t).coeff m` and `((A + t • B).charpoly).coeff m`
are polynomial functions of `t` and agree off `0`.

## Method

Same spec-first, parallel-worker pattern as the chapter-4 and chapter-5 sessions: the design
spec was written first; the lead wrote the shared layer (four `ToMathlib` modules,
`Curve/TernaryForm.lean`, `Bivariate.lean`, `Hanselka.lean`) and froze it with a `lake build`;
two forked workers then wrote `Degree.lean` and `Reduction.lean` in parallel, each confined to
its own new file and building only its own module by name; the lead wrote the book while they
ran, then `Statement.lean`, the roots, the full build, the book build and this record.

## Open `sorry`s

One: `HeltonVinnikov.hanselka` (`HeltonVinnikov/Hanselka.lean:57`).

## Mathlib names: found, missing, and traps

**Found and used (new to this project):** `Matrix.charpoly_coeff_eq_sum_minors`,
`Matrix.det_smul`, `Matrix.IsHermitian.splits_charpoly`,
`Matrix.IsHermitian.roots_charpoly_eq_eigenvalues`, `Matrix.IsSymm.map`, `Matrix.IsSymm.apply`,
`Matrix.trace_fin_one`, `Polynomial.funext`, `Polynomial.eq_zero_of_infinite_isRoot`,
`Polynomial.eq_X_add_C_of_natDegree_le_one`, `Polynomial.scaleRoots_zero`,
`Polynomial.monic_of_natDegree_le_of_coeff_eq_one`,
`Polynomial.natDegree_eq_of_le_of_coeff_ne_zero`, `Polynomial.natDegree_sum_le_of_forall_le`,
`Polynomial.natDegree_monomial_le`, `Finset.exists_mem_eq_sup`, `Finset.prod_pow_eq_pow_sum`,
`MvPolynomial.comp_aeval`, `MvPolynomial.aeval_eq_eval`, `MvPolynomial.le_totalDegree`,
`MvPolynomial.IsHomogeneous.totalDegree_le`, `Set.Finite.infinite_compl`, `Set.Infinite.mono`.
Mathlib also has `Mathlib/FieldTheory/IsRealClosed/Basic.lean` (`IsRealClosed`, very basic) and
`Mathlib/LinearAlgebra/QuadraticForm/Signature.lean` (`sigPos`, `sigNeg`, Sylvester's law of
inertia) — both relevant to `ms:hv-sylvester` later.

**Searched for and not found:**
* `MvPolynomial.eval_aeval` (composition of a multivariate substitution with a univariate
  evaluation) — written in `ToMathlib`.
* any bound on `natDegree (aeval f P)` in terms of `totalDegree P` — written in `ToMathlib`.
* `MvPolynomial.IsHomogeneous.eval_smul` (`eval (c • x) φ = c ^ n * eval x φ`), the defining
  property of homogeneity — Mathlib has homogeneity only as a support condition. Written in
  `ToMathlib`.
* `Matrix.charpoly_smul` — written in `ToMathlib`.
* any expression of `charpoly.coeff (n-2)` through `trace` and `trace (M*M)`; no Newton
  identities for `Matrix.charpoly`, and no Newton identity for `Multiset.esymm`.
* no Puiseux series anywhere in Mathlib (`grep -rl Puiseux Mathlib/` is empty).

**Traps, all of which cost a compile:**
* `Mathlib.Algebra.Order.Ring.Lemmas` does not exist at this version (`Order/Ring/Defs` does).
* `Polynomial.natDegree_pow` needs `[NoZeroDivisors R]`; over a bare `CommSemiring` use
  `Polynomial.natDegree_pow_le`.
* `Finset.le_sup hi` usually cannot infer `f`; pass `(f := fun i ↦ …)` explicitly. Same for
  `Finset.sum_le_sum` when the majorant is not yet fixed — name it in a `have` first.
* `set x := e with h` produces `h : x = e`, and a lemma proved afterwards still mentions `e`;
  `rw [h]`-ing the goal then fails. Chain the equations instead (`hd.trans hkd`).
* `rw [submatrix_smul]` turns `(c • M).submatrix f f` into `(c • M.submatrix) f f` (a `Pi`-smul
  of a *function*), which `Matrix.det_smul` no longer matches; state
  `(c • M).submatrix f f = c • M.submatrix f f` as `rfl` instead, with **both** coercions
  type-ascribed or the implicit index type is not determined.
* `rw [Matrix.charpoly_map]` leaves the matrix type displayed as `Fin n → Fin n → ℝ`, so
  dot-notation (`.IsHermitian`, `.IsSymm`) on the result fails; ascribe
  `(M.map (evalRingHom a) : Matrix (Fin n) (Fin n) ℝ)`.
* `rw [Matrix.charpoly_add_smul_eq_map]` with no explicit arguments rewrites the *wrong*
  occurrence: `(A.map C + X • B.map C).charpoly` itself matches the pattern with `t := X`. Pass
  `A B t`.
* `rw [MvPolynomial.eval_aeval]` leaves `eval (fun i ↦ Polynomial.eval y (![X, 1] i))`; `congr 1`
  then splits at `MvPolynomial.eval` and leaves an unprovable goal. Prove
  `(fun i ↦ Polynomial.eval y (![X, 1] i)) = ![y, 1]` by `funext i; fin_cases i <;> simp` and
  rewrite with it.
* `rw [← Fintype.sum_prod_type]` does not fire on `∑ i, ∑ j, M i j ^ 2` (higher-order pattern);
  supply the equation as a `have` proved by `(Fintype.sum_prod_type _).symm`, which is accepted
  up to defeq.
* `ext i j` on an equation of `Matrix _ _ ℝ[X]` descends *three* levels (it also applies
  `Polynomial.ext`); use `refine Matrix.ext fun i j ↦ ?_` to stop at the entries.
* `simp [mul_comm]` on `B i j * y = y * B i j` loops (max recursion); finish with `ring`.

## The book

Chapter 14 rewritten where the source contradicted the first draft, which had been written from
memory:
* §14.3 intro: says the descriptions are now checked against the source.
* §14.3.2 (algebraic proofs): the Hanselka paragraph replaced by the actual proof —
  `\cref{thm:hanselka}` is now a numbered theorem in the book, with the two obstructions
  (singular trace form, no orthonormal basis) and their repairs, and the explicit statement that
  the class-group divisibility is the one deep input. The Plaumann–Vinzant paragraph gained the
  observation that the compactness half of the limiting argument is cheap (entries of a symmetric
  representation are bounded by the largest root of the form) and that the density half is not.
* §14.3.3 (new, `ssec:hv-reduction`): the reduction, with Milestones `ms:hv-bivariate`,
  `ms:hv-degree`, `ms:hv-reduction`, all `\statusdone`.
* §14.3.4 (new, `ssec:hv-plan` = `ssec:hv-chain`): Milestone `ms:hv-hanselka` (an orange
  milestone box: `\begin{milestone}[label=…, colback=assumption, colframe=assumptionframe]`) and
  the seven remaining ones, each with its cost; the "a word on size" paragraph revised — the
  first draft's estimate was right for six of the seven and a serious underestimate for
  `ms:hv-classgroup`.
* §14.2.1: the assumption box keeps the unchanged statement of `heltonVinnikov` but its status is
  the new `\statusreduced{…}{…}` (proved in Lean from an assumption that is itself not proved);
  the leannote gained `IsMonicTernaryForm.scaleRoots`.
* §14.2.3: rewritten around the new assumption; the `ms:hv-easy` box gained the `n = 2` route
  (a positive semidefinite binary quadratic form is a sum of two squares of linear forms).
* `preamble.tex`: new `\statusreduced` macro.
* `refs.bib`: added `Ben67`, `Djo76`, `Dub85`.
* Chapter 5 §5.1.2: the subproject now imports three modules of the main library, not one.
* Appendix A.1.2 (milestone letters), A.1.3 (file tables: four new `ToMathlib` modules, the new
  `charpoly_smul` in an existing one, and all twelve `HeltonVinnikov/` files), A.2.1 (status
  table: Helton–Vinnikov proved, Hanselka assumed, nineteen `ToMathlib` modules — twenty after
  the code review below).

`make` in `papers/` is green: 146 pages, both guards (`check-listings`, `check-glyphs`) pass, no
LaTeX warnings, no undefined references.

## Dead ends

* **Stefan–Welters `arXiv:2101.03589`** ("a short proof of the symmetric determinantal
  representation") looked like a shortcut and is not one: it proves the HMV theorem, with
  matrices of unconstrained size and no definiteness, which is a different statement.
* **A general-ring `2 * charpoly.coeff (n-2) = trace² − trace(M*M)`.** Attempted through
  `Matrix.charpoly_coeff_eq_sum_minors` with `k = 2`; the 2×2 determinant is indexed by `↥s`
  for `s ∈ univ.powersetCard 2`, so it needs an equiv `↥s ≃ Fin 2` and a double-counting
  argument to become a sum over ordered pairs. Abandoned in favour of the `ℝ`-specific
  eigenvalue route. It remains the right `ToMathlib` lemma if anyone wants it.
* **An analytic route to Corollary 6.2** (bound the entries of `M(a)` by the operator norm,
  i.e. by the largest root of `f(a, ·)`, and use a Cauchy root bound to make the bound linear in
  `a`) was worked out and rejected: it needs a normalised Cauchy bound and a
  "polynomial of linear growth has degree ≤ 1" lemma, both of which are more work than the
  algebraic route.

## Follow-up prompt

> "Let's first discuss about the milestone for Helton-Vinnikov. I believe we may omit the `easy`
> examples. Let's work on `ms:hv-irreducible` next (not now; I'll first ask you to work on
> `/code-review`)."

`ms:hv-easy` is **dropped** (not postponed, as `ms:walsh-easy` and `ms:fujie-easy` are): after
the reduction of this session neither half of it is in the right place.

* The split case, "a split form has a diagonal representation", contains no hyperbolicity, no
  homogeneity and no Hanselka: it is `y·diag γ + t·diag z = diag (y•γ + t•z)` together with
  Mathlib's `Matrix.charpoly_diagonal` (`charpoly (diagonal d) = ∏ i, (X - C (d i))`, which is
  `rootPoly d` by definition) against the definition of `SplitsIntoLines`. Both predicates live
  in `Curve/TernaryForm.lean`, and the consumer is the splitting criterion of chapter 6, so the
  lemma is now listed as `represents_diagonal_of_splitsIntoLines` in Milestone `ms:defect-split`
  (book chapter 6). Leaving it in the subproject would have made `Curve/Defect.lean` depend on
  `HeltonVinnikov/` for a fact about diagonal matrices.
* The `n = 2` case was scheduled as a test of the interface; the proof of `heltonVinnikov` now
  runs the whole reduction end to end, so the only thing it would still buy is an
  *unconditional* (Hanselka-free) instance of the theorem. The degree-two route is recorded in
  book §14.2.3 so that it need not be found again if a later chapter wants a sorry-free example.

Book changes: §14.2.3 rewritten (the box removed, the two reasons and the degree-two route
recorded); chapter 5 §5.1.2 and the `ms:defect-split` leannote in chapter 6 no longer justify
`SplitsIntoLines` living in `Curve/TernaryForm.lean` by "the subproject's easy cases";
`ms:defect-split` gained `represents_diagonal_of_splitsIntoLines`; appendix A.1.2 and A.1.3
updated. `make` green, no dangling `\ms{ms:hv-easy}`. `CLAUDE.md` updated.

**Next milestone: `ms:hv-irreducible`**, after a `/code-review` pass which the user will request.

## Follow-up prompt (2): the code review

> `/code-review xhigh --fix`

Twelve findings: seven fixed by the review itself, four more fixed afterwards (two of them
violations of this repository's own `ToMathlib/` rule that the review had classified as design
changes, one a book-layout defect this session's edits had made measurably worse, one an import
the review judged not worth removing), and one left. Half of a twelfth is deferred to the user,
with a reason. Fixing them turned up a book-sync gap that the review had not looked for.

### Fixed by the review

| # | Where | What |
|---|---|---|
| 1 | `papers/chapter-A/section-1/subsection-2.tex` | the rewritten `H:` row widened an already-overfull table; cells shortened, back to its previous 51.64pt |
| 2 | `CLAUDE.md` | `Easy.lean` was still in the "Planned:" list three sentences above the paragraph saying it is dropped |
| 4 | `HeltonVinnikov/Reduction.lean` | hand-rolled `Polynomial.eq_of_infinite_eval_eq` out of `eq_zero_of_infinite_isRoot`; now calls the Mathlib lemma |
| 5 | `papers/chapter-5/section-1/subsection-2.tex` | `ms:ternary` did not list `IsMonicTernaryForm.scaleRoots`, which this session added to the file that box owns |
| 7 | `HeltonVinnikov/Statement.lean` | non-terminal bare `simp` feeding `ring`; now one `simp only [...]` with the rewrite set named, and no `ring` |
| 8 | `records/20260917_160239/summary.md` | the milestone table still listed `ms:hv-easy` as planned |
| 9 | `papers/chapter-A/section-1/subsection-3.tex` | the four new `ToMathlib/` rows were out of path order |

### Fixed after the review (findings 3, 6, 11, 12)

The review skipped 3 and 6 as "a design change for the user to make, not a review edit". They
are violations of the rule in `CLAUDE.md` ("a lemma that is about Mathlib's own objects and
nothing else … goes in the `ToMathlib/` library, in Mathlib's own namespace, over the weakest
typeclass the proof supports") introduced by this session, so they were fixed here.

* **Finding 6, the duplicated eigenvalue step.** `Curve/Pencil.lean` and
  `HeltonVinnikov/Degree.lean` each derived `∑ λᵢ² = trace (M * M)` from
  `trace_pow_eq_sum_eigenvalues_pow 2` plus the `RCLike.ofReal_real_eq_id` cleanup. That step is
  now `Matrix.IsHermitian.trace_mul_self_eq_sum_sq_eigenvalues` in
  `ToMathlib/Analysis/Matrix/Spectrum.lean`, next to the lemma it specialises, and both sites
  call it — four lines become one at each.
* **Finding 3, partly.** `exists_isSymm_map_C_add_X_smul` moved to a new module
  `ToMathlib/LinearAlgebra/Matrix/Polynomial.lean` as `Matrix.exists_isSymm_map_C_add_X_smul`,
  generalized from `Fin n` over `ℝ` to **any index type with no typeclass at all** and any
  `CommRing`: the proof is `Polynomial.eq_X_add_C_of_natDegree_le_one` entrywise, so it needs
  neither `Fintype` nor `DecidableEq`. Mathlib's destination
  `Mathlib/LinearAlgebra/Matrix/Polynomial.lean` already exists ("Matrices of polynomials and
  polynomials of matrices"); the merge costs it one import,
  `Mathlib/LinearAlgebra/Matrix/Symmetric.lean`.
  The other two lemmas the finding named, `sum_sq_apply_eq_charpoly_coeff` and
  `natDegree_le_one_of_isSymm`, **stay in `HeltonVinnikov/Degree.lean`**: their statements
  mention only Mathlib's objects but their proofs go through `FiniteFree.rootPoly` and its
  Vieta formulas `coeff_rootPoly_succ` / `two_mul_coeff_rootPoly`, which `CLAUDE.md` classes as
  this project's vocabulary and keeps in the main library. `ToMathlib/` may import only Mathlib,
  so moving them means first reproving them through `Multiset.prod_X_sub_C_coeff` — a change to
  the main library, for the user to decide. Recorded in the module docstring and in book
  §14.3.3.
* **Finding 12, the overfull appendix tables.** Pre-existing (311pt and 451pt over the page,
  with the right-hand column truncated at the paper edge), but the new rows of this session
  pushed the second to **604pt**, so more content disappeared. Fixed at the depth the review
  suggested: the three `{@{}ll@{}}` tables of appendix A.1.3 became
  `{@{}>{\raggedright\arraybackslash}p{0.44\textwidth} >{\raggedright\arraybackslash}p{0.52\textwidth}@{}}`.
  Both columns now wrap (`\path` breaks at `/`), and the two large overfull boxes are **gone**:
  the worst box in the whole book is now 53pt, which is prose, not a table. Verified by
  rendering page 145.
* **Finding 11, `Mathlib.Tactic.IntervalCases` imported for a single `interval_cases n`.** The
  review judged this not worth restructuring a working proof for; it is two lines.
  `match n, hn, M, h₁, h₂, i, j with` listing the cases `0` and `1` does the same job, and has
  the advantage that the hypotheses depending on `n` are re-bound explicitly rather than
  rewritten in place. The import is gone from `HeltonVinnikov/Degree.lean`, and so from
  `HeltonVinnikov/Statement.lean` and the library root.

### Also found while fixing: the `ms:tomathlib` box was never updated

Not in the review's list. The main part of this session added six lemmas to `ToMathlib/` but
updated only the appendix file table and the status table, not Milestone `ms:tomathlib`
(book §2.1.4), whose listing and `\statusdonesessions` narrative enumerate every lemma of the
library session by session. Both are now extended with this session's eight (the six, plus the
two of the review), and all eight displayed statements were typechecked in a scratch file
against the pinned Mathlib before being added, as the book's rule requires.

### Left

* **Finding 10**, the two near-identical `harg` helpers in `Reduction.lean` (`funext i;
  fin_cases i <;> simp`, differing only in which slot of `![_, _]` holds `X`). Restructuring two
  working three-line proofs to share a private lemma is churn, and the shared lemma would need
  the slot as a parameter, which is not obviously clearer than the duplication.
* **Half of finding 3**, the two `rootPoly`-dependent lemmas, as set out above: for the user to
  decide, because the fix is a main-library change, not a subproject one.

### Bookkeeping that came with the fixes

* **ToMathlib counts** are now **twenty modules, thirty-four lemmas** (was nineteen and
  thirty-two): corrected in `CLAUDE.md`, in the A.1.3 file table, and in the A.2.1 status table
  — whose prose still said *fifteen* modules, stale since `records/20260917_145632`.
* `CLAUDE.md`: `Easy.lean` out of the "Planned:" list; the `Degree.lean` description no longer
  claims `exists_isSymm_map_C_add_X_smul`, and says where it went and why the other two stayed;
  `LinearAlgebra/Matrix/Polynomial.lean` added to the chapter-5 ToMathlib list; the
  `records/20260917_160239` pitfalls sentence extended with the three Mathlib facts below.
* Book: `ms:hv-degree` lost the moved declaration and gained a paragraph on where it went;
  `ms:tomathlib` gained eight listing entries and a narrative sentence; A.1.3 gained the new
  module row and its Spectrum row now names both lemmas; A.2.1 gained this session's record.

### Mathlib names, found and confirmed

* `Polynomial.eq_of_infinite_eval_eq (p q : R[X]) (h : Set.Infinite {x | eval x p = eval x q}) :
  p = q` — `Mathlib/Algebra/Polynomial/Roots.lean:156`. This is the lemma `Reduction.lean` had
  rebuilt by hand out of `Polynomial.eq_zero_of_infinite_isRoot` plus `sub_eq_zero`; the
  hand-rolled version also leaned on a `simp` that had to unfold `IsRoot` and `eval_sub`.
* `Mathlib/LinearAlgebra/Matrix/Polynomial.lean` exists ("Matrices of polynomials and
  polynomials of matrices", `natDegree_det_X_add_C_le`, `coeff_det_X_add_C_zero`, …). It is the
  upstream home of the moved pencil lemma, and it does **not** import
  `Mathlib/LinearAlgebra/Matrix/Symmetric.lean`, which is the cost of that merge.
* `show` where `change` would do trips Mathlib's `linter.style.show`.
* The LaTeX side: `papers/preamble.tex` loads `array` and `longtable` but **not** `tabularx`, so
  a wrapping column is `>{\raggedright\arraybackslash}p{0.44\textwidth}`, not an `X` column.
  `\file{}` is `\path`, which does break at `/` inside a `p` column — which is why the fix
  works at all on a column of long module paths.

### Files touched in this follow-up

New (one module, one lemma):

* `ToMathlib/LinearAlgebra/Matrix/Polynomial.lean` — `Matrix.exists_isSymm_map_C_add_X_smul`.

Edited by the review:

* `HeltonVinnikov/Reduction.lean`, `HeltonVinnikov/Statement.lean`, `CLAUDE.md`,
  `papers/chapter-5/section-1/subsection-2.tex`, `papers/chapter-A/section-1/subsection-2.tex`,
  `papers/chapter-A/section-1/subsection-3.tex`, and this file.

Edited afterwards:

* `ToMathlib.lean` (the new import, in path order), `ToMathlib/Analysis/Matrix/Spectrum.lean`
  (the new lemma and its docstring entry), `HeltonVinnikov/Degree.lean` (the moved lemma out,
  the shared lemma in, the `IntervalCases` import out, module docstring rewritten),
  `HeltonVinnikov/Statement.lean` (calls `Matrix.exists_isSymm_map_C_add_X_smul`, new import),
  `FiniteFreeCurves/Curve/Pencil.lean` (`sum_sq_sortedRoots_charpoly` now calls the shared
  lemma), `papers/chapter-2/section-1/subsection-4.tex` (`ms:tomathlib`),
  `papers/chapter-14/section-3/subsection-3.tex` (`ms:hv-degree`),
  `papers/chapter-A/section-1/subsection-3.tex` (new row, Spectrum row, three column specs),
  `papers/chapter-A/section-2/subsection-1.tex` (counts, record list), `CLAUDE.md`.

No file of `FiniteFreeCurves/` other than `Curve/Pencil.lean` changed, and that change is
internal to one proof: the subproject-import invariant is untouched, and no module of
`FiniteFreeCurves/` imports a `Statement.lean` that did not already.

### Verification

`lake build`: 3256 jobs, green, exactly one `sorry` (`HeltonVinnikov/Hanselka.lean:57`, the
documented stub). `#print axioms`: `FiniteFree.heltonVinnikov` still
`[propext, sorryAx, Classical.choice, Quot.sound]`; `Matrix.exists_isSymm_map_C_add_X_smul`,
`Matrix.IsHermitian.trace_mul_self_eq_sum_sq_eigenvalues` and
`FiniteFree.sum_sq_sortedRoots_charpoly` are all `sorryAx`-free. `heltonVinnikov`'s signature is
unchanged. `papers/make`: green, 150 pages, `check-listings` and `check-glyphs` both pass, zero
LaTeX warnings, no undefined references.

**Next milestone: `ms:hv-irreducible`** (`HeltonVinnikov/Irreducible.lean`), unchanged.
