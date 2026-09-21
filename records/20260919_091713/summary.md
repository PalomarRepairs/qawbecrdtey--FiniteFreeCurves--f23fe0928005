# Session 2026-09-19 09:17:13 UTC — Chapter 6: Theorem 1.1 (matrix defect) and Corollary 3.2 (Stam)

## Prompt

> Now let's work on Chapter 6. Please take special care of the correctness of definitions and
> theorems along with code quality as the codebase is getting large.

Chapter 6 of the book is paper Section 3's first half: Theorem 1.1 (the matrix defect identity
and the splitting criterion), Example 3.1 (the quadratic pencil) and Corollary 3.2 (a matrix
proof of the finite free Stam inequality). Its four milestone boxes — `ms:defect`,
`ms:defect-split`, `ms:defect-example`, `ms:stam` — are all **done**.

Method: the spec-first pattern of `records/20260917_064020` and `records/20260917_145632` (a
written design spec before any proof, in
`<scratchpad>/chapter6-spec.md`), but written by the lead alone rather than by parallel
workers: the chapter is two new modules and the second depends on the first, so there was
nothing disjoint to fork, and the prompt asked for care over speed.

## What was built

### New modules

| file | lines | content |
|---|---|---|
| `FiniteFreeCurves/Curve/Defect.lean` | 363 | Theorem 1.1 and Example 3.1; the single consumer of `HeltonVinnikov.Statement` |
| `FiniteFreeCurves/Curve/Stam.lean` | 125 | Corollary 3.2 |
| `ToMathlib/LinearAlgebra/Matrix/Symmetric.lean` | 52 | orthogonal conjugation preserves and reflects `Matrix.IsSymm` |

### Declarations

`Curve/Defect.lean`:

* `sortedRoots_curvePoly_one` — the ordered roots of the fiber `h_w(·, 1, t)` are
  `Ω(α + tu, β + tv)` (one `one_smul` away from the definitions);
* `sum_sq_rootMap_second_difference` — paper eq. (31) in the shape Theorem 1.1 uses it;
* `exists_symm_pencil` — paper eq. (9); **the only call of `heltonVinnikov` in the package**;
* `Represents.charpoly_curvePoly` — eq. (9), second half, `spec(A_w) = {γᵢ}`;
* `exists_transpose_mul_eq_diagonal_rootMap` — an increasingly ordered orthonormal eigenbasis of
  `A`, with `Ω(α, β)` itself on the diagonal, and `exists_represents_and_eigenbasis`, the two
  together (the only place the consumers below meet Helton–Vinnikov);
* `defect` (def), `diag_eq_jacobian` (eq. (30)), `trace_mul_self_eq_of_represents` (eq. (32)),
  `defect_eq_offDiagEnergy` (eq. (10)), `defect_nonneg`;
* `defect_eq_zero_of_splitsIntoLines`, `offDiagEnergy_eq_zero_iff_splitsIntoLines`,
  `defect_eq_zero_iff` (eq. (34));
* `curvePoly_quadratic` (eq. (35)), `represents_quadratic` (eq. (36)).

`Curve/Stam.lean`: `sum_sq_jacobian_le`, `weighted_score_contraction` (eq. (38)),
`invFisher_le_invFisher_rootMap`, `stam` (eq. (3)).

### Additions to existing modules

* `Curve/TernaryForm.lean`: `represents_diagonal_of_splitsIntoLines` — a split family is
  represented by a pair of diagonal matrices, **with `Monotone γ`** (the lines may be listed in
  any order, `Tuple.sort`). The `Monotone` conjunct is a strengthening of the book's planned
  statement and is what the splitting criterion needs. New import:
  `Mathlib.Data.Fin.Tuple.Sort` (private). Also `IsProductOfLinearForms` and
  `splitsIntoLines_iff_isProductOfLinearForms` (added after the code review, see below): the
  paper's unnormalised "product of `n` real linear forms" and its equivalence, for a family
  monic of degree `n` in `x`, with `SplitsIntoLines`.
* `Curve/Pencil.lean`: `splitsIntoLines_of_offDiagEnergy_eq_zero` — eq. (34) forwards; it
  mentions no convolution, so it belongs with the pencil calculus, not in `Defect.lean`.
* `Score/Def.lean`: `sum_sq_score_pos` (`0 < ∑ score α i ^ 2` for simple `α`, `2 ≤ n`),
  **extracted from the proof of `fisherInfo_pos`**, which now quotes it.
* `Score/Information.lean`: `fisherInfo_of_le_one`, `invFisher_of_le_one`, and
  `invFisher_of_injective_eq_mul_inv` (`1/Φₙ` as the fixed positive multiple `n(n-1)²/4` of
  `‖s(α)‖⁻²`), which is how `Curve/Stam.lean` compares reciprocal Fisher informations.
* `ToMathlib/LinearAlgebra/Matrix/Trace.lean`: import weakened from
  `Mathlib.LinearAlgebra.Matrix.NonsingularInverse` to
  `Mathlib.LinearAlgebra.Matrix.SemiringInverse`, and the module docstring's merge cost
  corrected: `mul_eq_one_comm` is the generic `IsDedekindFiniteMonoid` lemma of
  `Mathlib/Algebra/Group/Defs.lean`, and what a merge would cost is the
  `IsStablyFiniteRing`-for-a-commutative-ring instance, which is in `SemiringInverse.lean`.
  (Defect found in passing while writing the same merge note for the new `Symmetric.lean`.)
* Roots: `FiniteFreeCurves.lean` gains `Curve.Defect`, `Curve.Stam`; `ToMathlib.lean` gains
  `LinearAlgebra.Matrix.Symmetric`.

## What compiled

`lake build` is clean: 3870 jobs, no error, no linter warning, and the only `sorry` is the
package's one assumption, `HeltonVinnikov.classGroup_exists_pow_eq` (Hanselka's Theorem 4.1)
in `HeltonVinnikov/Hanselka.lean:95`.

`make` in `papers/` builds `main.pdf` (169 pages) with all three guards passing
(`check-listings`, `check-glyphs`, `check-overflow`) and no undefined reference.

### `#print axioms`: exactly which half of Chapter 6 rests on the assumption

Checked in a scratch file (not committed):

* **unconditional** (`propext, Classical.choice, Quot.sound` only) —
  `sum_sq_rootMap_second_difference`, `diag_eq_jacobian`, `trace_mul_self_eq_of_represents`,
  `defect_eq_offDiagEnergy`, `defect_eq_zero_of_splitsIntoLines`,
  `offDiagEnergy_eq_zero_iff_splitsIntoLines`, `splitsIntoLines_of_offDiagEnergy_eq_zero`,
  `represents_diagonal_of_splitsIntoLines`, `splitsIntoLines_iff_isProductOfLinearForms`,
  `curvePoly_quadratic`, `represents_quadratic`;
* **reaches `sorryAx`** — `exists_symm_pencil`, `exists_represents_and_eigenbasis`,
  `defect_nonneg`, `defect_eq_zero_iff`, and all four declarations of `Curve/Stam.lean`
  (`sum_sq_jacobian_le`, `weighted_score_contraction`, `invFisher_le_invFisher_rootMap`,
  `stam`).

So everything that takes a determinantal representation as a *hypothesis* is unconditional; only
the declarations that assert one *exists* use Helton–Vinnikov. In particular **Example 3.1 is
sorry-free**, which retires the reason the book gave for wanting an unconditional degree-two
case of Helton–Vinnikov (book §14.2.3).

## Design decisions (all mirrored in the book in the same session)

1. **`hn : 2 ≤ n` dropped from every statement of the chapter.** Each is true for `n ≤ 1`:
   the defect is `0`, the off-diagonal energy is `0`, `h_w` already splits into lines, and
   `invFisher` is `0` because the constant `4/(n(n-1)²)` is `4/0 = 0`. Added
   `fisherInfo_of_le_one` / `invFisher_of_le_one` to make the `n ≤ 1` branch of `stam` a
   one-liner. (CLAUDE.md: check whether a hypothesis is part of the statement before adding it.)
2. **`hA : A.IsSymm` dropped from `defect_eq_offDiagEnergy`.** `hU` and `hdiag` already force
   `A = U (diagonal γ) Uᵀ`. The general fact is the new `Matrix.IsSymm.of_transpose_mul_mul`
   / `Matrix.isSymm_of_transpose_mul_mul_eq_diagonal`. `hB : B.IsSymm` stays (used twice).
   Same deletion the velocity theorem underwent in `records/20260917_145632`.
3. **`norm_jacobian_le` renamed `sum_sq_jacobian_le`**: root vectors are plain functions and the
   statement has no norm in it, only two sums of squares. Its hypothesis is `∑ᵢ uᵢ = 0`, not
   the paper's `w ∈ 𝒱` (see the code-review section, finding 11).
4. **The `t²`-coefficient is taken as a second difference.** The paper compares the
   `t²`-coefficients of `∑ᵢ γᵢ(t)² = ‖α+tu‖² + ‖β+tv‖² + 2n(…)(…)` and of
   `tr((A+tB)²)`. Presenting either side as a `Polynomial` in `t` is avoidable: a quadratic `f`
   satisfies `f(1) + f(-1) - 2f(0) = 2c₂`, so it is enough that the two second differences
   agree. On the root side that is `sum_sq_rootMap_second_difference` (three instances of
   `sum_sq_sortedRoots_conv` plus sum algebra); on the matrix side
   `(A+B)² + (A-B)² = 2A² + 2B²` and additivity of `trace`.
5. **The converse half of the splitting criterion uses no derivative.** The paper's route
   (match the lines against the output roots, note that `γ + tz` is still increasing for small
   `t`, differentiate) needs an ε-argument over the finitely many pairs `i < j`. Instead
   `represents_diagonal_of_splitsIntoLines` turns a splitting into a *diagonal* representation
   whose `γ` may be taken increasing — hence equal to `Ω(α, β)`, a monotone root vector being
   its own sorted root vector — and `defect_eq_offDiagEnergy` applies to it with `U = 1`, where
   the off-diagonal energy of a diagonal matrix is `0`. This is why the `Monotone γ` conjunct
   was added to that lemma.
6. **Example 3.1 is two named theorems, not two anonymous `example`s** (the book's first draft
   planned `example`s). The paper numbers the two statements, so the project's docstring
   convention wants declarations that name them, and the second is proved from the first, which
   an anonymous `example` cannot be. The paper's `a, b > 0` is weakened to `0 < a² + b²`, which
   is all that is used (it is what makes `c = √(a²+b²)` nonzero).
7. **Boxes use `\statusreduced`, not `\statusdone`**, wherever a declaration reaches
   `sorryAx` — `ms:defect`, `ms:defect-split`, `ms:stam` — with the `#print axioms` split above
   spelled out; `ms:defect-example` is `\statusdone`.

The `\deps` line of `ms:defect` was corrected from
`ms:conv-derivative, ms:roots-smooth, ms:hyperbolic, ms:pencil, ms:eigvelocity, ms:trace` to
`ms:conv-additivity, ms:roots-smooth, ms:curvepoly, ms:hyperbolic, ms:eigvelocity, ms:trace`:
the derivative formula of `Convolution/Derivative.lean` and
`hyperbolicFamily_of_represents` (`ms:pencil`) are not used, while the additivity of the second
moment and `isMonicTernaryForm_curvePoly` are. **Figure 1.1 does not change**: it is grouped by
theme, and `ms:conv-additivity` and `ms:curvepoly` sit in nodes (`conv`, `curve`) that already
reach the defect node.

## Mathlib lemmas: found

`Matrix.charpoly_fin_two`, `Matrix.trace_fin_two_of`, `Matrix.det_fin_two_of`,
`Matrix.charpoly_diagonal`, `Matrix.isSymm_diagonal`, `Matrix.diagonal_add`,
`Matrix.diagonal_smul`, `Matrix.diag` / `Matrix.diag_apply`, `Matrix.mul_smul`,
`Matrix.smul_mul`, `mul_eq_one_comm` (the generic `IsDedekindFiniteMonoid` lemma;
`IsStablyFiniteRing` for a `CommSemiring` is `Matrix.instIsStablyFiniteRingOfCommSemiring` in
`Mathlib/LinearAlgebra/Matrix/SemiringInverse.lean`), `inv_anti₀`, `le_of_mul_le_mul_left`,
`Finset.expect_add_distrib`, `Finset.expect_sub_distrib`, `HasDerivAt.smul_const`,
`HasDerivAt.const_add`, `HasDerivAt.prodMk`, `Tuple.monotone_sort`, `Real.sq_sqrt`,
`Real.sqrt_pos`.

## Mathlib lemmas: missing (hence the new `ToMathlib` module)

Mathlib has nothing about `Matrix.IsSymm` under conjugation: neither `(U * M * Uᵀ).IsSymm` for
symmetric `M` (its `IsSymm` file has `add`, `sub`, `smul`, `pow`, `map`, `submatrix`,
`reindex`, `fromBlocks`, but no conjugation) nor the converse for `Uᵀ * U = 1`. Added as
`Matrix.IsSymm.mul_mul_transpose`, `Matrix.IsSymm.transpose_mul_mul`,
`Matrix.IsSymm.of_transpose_mul_mul`, `Matrix.isSymm_of_transpose_mul_mul_eq_diagonal`. Merge
cost: nothing for the first two; for the last two, `Symmetric.lean` would need
`Mathlib/LinearAlgebra/Matrix/SemiringInverse.lean`, which does **not** import `Symmetric.lean`
(checked by walking the import graph), so there is no cycle.

## Dead ends and traps (all at Mathlib `v4.33.1`)

* **An implicit matrix argument that only the `by simp` side goals would determine stays a
  metavariable.** `defect_eq_offDiagEnergy hout hB hrep (by simp) (by simp)` leaves `U` open,
  and the two tactic blocks then fail with `function expected  (?Uᵀ * diagonal z * ?U) i`
  (and a cascade of "simp made no progress"). Pass `(U := 1)`. Same family as the
  `records/20260914_055709` trap with `(by lia)` and an open index.
* **`rw [← Matrix.diag_apply]` fails**: the pattern `?A ?i ?i` is a metavariable. Use
  `congrFun` on the function-level equation `(Uᵀ * B * U).diag = jacobian α β (u, v)` instead,
  and let defeq turn `Matrix.diag M i` into `M i i`.
* **`rw [h]` rewrites every occurrence of the instantiated pattern.** In
  `U * (Uᵀ * A * U) * Uᵀ = A`, `rw [hU' : U * Uᵀ = 1]` fires on both copies at once, so the
  follow-up `rw [← Matrix.mul_assoc A U Uᵀ]` has nothing to match. Written as a two-step `calc`
  (`simp only [Matrix.mul_assoc]` to a common normal form, then `hU'`, `one_mul`, `mul_one`) it
  goes through.
* **One `Matrix.mul_assoc` too many in a `rw` chain is an error, not a no-op**: `rw` closes a
  goal that has become `rfl`, and the next rewrite then reports "did not find an occurrence"
  against `a = a`.
* **`simp` turns `C (p ^ 2)` into `C p ^ 2`** (`map_pow`), after which `coeff` lemmas no longer
  apply. State the coefficient lemmas of `X ^ 2 - C w` for a *generic* constant `w` and
  instantiate.
* `Polynomial.coeff_X_pow` produces `if n = k`, but after `coeff_sub` the goal displayed
  `if k + 3 = 2`; `if_neg (by lia : ¬(2 = k + 3))` fails and `if_neg (by lia : ¬(k + 3 = 2))`
  works.
* `norm_num` normalises `((0 : ℝ) + 1) / (0 + 2)` to `1 / 2`, not to `2⁻¹`; state the helper
  with `1 / 2`.
* `simp` on `(1ᵀ * diagonal z * 1) i j = 0` expands the matrix products into sums and leaves
  `z i = 0 ∨ 1 i j = 0`; `rw [transpose_one, Matrix.one_mul, Matrix.mul_one,
  diagonal_apply_ne _ hij]` is the deterministic route.
* `Matrix.mul_eq_one_comm` is not a `Matrix` lemma at this version: it is the root-namespace
  `mul_eq_one_comm` for `IsDedekindFiniteMonoid`. (`Matrix.mul_eq_one_comm_of_equiv` and
  `_of_card_eq` are the rectangular versions.)

## Open `sorry`s

One, unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean`),
Hanselka's Theorem 4.1. Nothing in this session added or removed a `sorry`.

## Book changes

* `chapter-6/section-1/subsection-3.tex` rewritten: both milestone boxes with the real Lean
  statements, `\statusreduced`, and a second `leannote` recording the four deviations of §1 above.
* `chapter-6/section-2/subsection-1.tex`: `ms:stam` box rewritten (rename, no `hn`, the extra
  `invFisher_le_invFisher_rootMap`), plus a `leannote`.
* `chapter-6/section-2/subsection-2.tex`: `ms:defect-example` box becomes two named theorems,
  with the weakened hypothesis and the proof route.
* `chapter-1/section-2/subsection-2.tex`: a sixth ground rule, "Mathlib's definition, and no
  hypothesis that is not needed" — the CLAUDE.md rule the book had nowhere stated, and which
  chapter 6 now cites twice.
* `chapter-2/section-1/subsection-4.tex`: the `ms:tomathlib` status gains this session's module;
  the trace module's merge cost corrected to `SemiringInverse.lean`.
* `chapter-4/section-1/subsection-3.tex`, `chapter-4/section-2/subsection-1.tex`: the four new
  `Score/` lemmas.
* `chapter-5/section-1/subsection-2.tex`, `chapter-5/section-2/subsection-3.tex`: notes that
  `represents_diagonal_of_splitsIntoLines` gained `Monotone γ` and that
  `splitsIntoLines_of_offDiagEnergy_eq_zero` now lives in `Curve/Pencil.lean`.
* `chapter-14/section-2/subsection-3.tex`: what discharging Hanselka's Theorem 4.1 changes now
  that chapter 6 is done, the `#print axioms` split, and the retirement of the "unconditional
  degree-two case" wish.
* `chapter-A`: milestone table (stages 3a, 3b done), file table (`Curve/Defect.lean`,
  `Curve/Stam.lean`, the new `ToMathlib` module), status section (five chapters of the main
  library done, sixty-eight `ToMathlib` modules, two hundred and nineteen lemmas).

## Code review

`/code-review xhigh` was run on the Lean diff before the book was written (the pattern of
`records/20260917_145632`). It reported twelve findings plus "the record directory does not
exist yet"; it found no false theorem, and it checked the defect identity numerically against
`represents_quadratic` (defect `= 2e² =` off-diagonal energy, paper eq. (37)). All twelve were
acted on:

1. **`[CommRing α]` too strong in `ToMathlib/…/Symmetric.lean`.** The only ingredient beyond
   `NonUnitalCommSemiring` is `mul_eq_one_comm`, whose instance
   `Matrix.instIsStablyFiniteRingOfCommSemiring` is stated for `[CommSemiring R]`. Weakened.
2. **`Matrix.IsSymm.transpose_mul_mul` was dead code.** Removed; nothing used it, not even its
   own file (`of_transpose_mul_mul` goes through `mul_mul_transpose`).
3. **The docstrings said "Paper Theorem 1.1" about `SplitsIntoLines`, whose reconciliation with
   the paper's unnormalised "product of `n` real linear forms" the book promised and this
   session had deleted from the leannote.** Written instead: `IsProductOfLinearForms` and
   `splitsIntoLines_iff_isProductOfLinearForms` in `Curve/TernaryForm.lean`. Each `aᵢ` is
   nonzero, because at `(y, t) = (bᵢ, cᵢ)` a vanishing one makes the `i`-th factor constant and
   `natDegree_prod_le` then bounds the fiber's degree by `n - 1`; monicity gives `∏ aᵢ = 1`;
   dividing the `i`-th factor by `aᵢ` normalises the splitting.
4. **The module docstring of `Curve/Defect.lean` claimed "everything else takes a
   representation as a hypothesis", which is false for three theorems.** Replaced by the
   `#print axioms` split above, which is what a reader actually wants.
5. **`ms:defect-example`'s `\deps` omitted `ms:conv-additivity`**, which the prose in the same
   subsection names. Added.
6. **CLAUDE.md's `ToMathlib` census was not updated.** Done (now sixty-eight modules, two
   hundred and eighteen lemmas — 218, not 219, because finding 2 removed one).
7. **`hn : 1 < n` was passed where `2 ≤ n` is expected**, typechecking only through the
   `Nat.lt` unfolding. `have hn2 : 2 ≤ n := hn` now names the step.
8. **`fisherConst_pos` was named after a `fisherConst` that does not exist** and duplicated the
   normalising constant. Deleted; `fisherInfo_pos` is back to proving the constant's positivity
   inline (keeping the `sum_sq_score_pos` extraction, which was the point), and `Curve/Stam.lean`
   now goes through the new `invFisher_of_injective_eq_mul_inv`,
   `invFisher α = (n(n-1)²/4) ‖s(α)‖⁻²`, so it never names the constant at all.
9. **`defect_nonneg` and `defect_eq_zero_iff` repeated a three-line preamble.** Extracted
   `exists_represents_and_eigenbasis`.
10. **A leannote sentence was garbled by an edit** ("the last declaration of the first box's
    companion"). Rewritten.
11. **`sum_sq_jacobian_le` demanded `w ∈ 𝒱` but used only `∑ uᵢ = 0`.** Weakened to
    `∑ i, u i = 0`, with the docstring saying how a consumer with `w ∈ 𝒱` supplies it. This is
    the house rule "state with the minimal hypothesis, and let the consumer supply it" (book
    §3.3.2) applied once more.
12. **`invFisher_of_le_one` re-unfolded `invFisher`** instead of using
    `invFisher_of_injective` / `invFisher_of_not_injective`. Rewritten.

Finding 13 was that `records/20260919_091713` did not exist; it was written immediately after
the review and is this file.

## Follow-up: second code review

`/code-review xhigh --fix` was run again after the record was written. It found no false
theorem; what it changed:

1. **`splitsIntoLines_iff_isProductOfLinearForms` carried an unnecessary hypothesis.** `hd :
   ∀ y t, (h y t).natDegree = n` was used only to derive a contradiction from `aᵢ = 0` by a
   degree count at `(y, t) = (bᵢ, cᵢ)`. At `(0, 0)` a vanishing `aᵢ` makes the `i`-th factor
   `0`, so the whole fiber is `0`, which `Monic.ne_zero` already refutes: `hd` is dropped and
   the nine-line `ha` becomes four lines using `Finset.prod_eq_zero`. (The project rule this
   session had just written into the book, §1.2.2 ground rule 6, applied to the session's own
   new lemma.) The book's listing and prose in §5.1.2 follow.
2. **The `ms:defect` status line omitted `exists_represents_and_eigenbasis`** from what rests
   on Helton–Vinnikov, although it does reach `sorryAx` (rechecked with `#print axioms`, and
   the chapter-14 text and the module docstring both list it). Fixed, together with the
   `#print axioms` list above, which had omitted `invFisher_le_invFisher_rootMap`.
3. **The merge-cost note of `ToMathlib/LinearAlgebra/Matrix/Trace.lean` became false with the
   import swap.** `NonsingularInverse.lean` imports both `Symmetric.lean` and `Trace.lean`, so
   "merging in either of those files costs nothing" was true of it; `SemiringInverse.lean`
   imports neither (checked transitively), so a merge there would cost `Trace.lean`. Rewritten
   to state the cost of the stated destination and the absence of a cycle.
4. **Appendix A.1.1 was not updated by the session**: it still named `norm_jacobian_le` for
   Corollary 3.2 and `example` blocks for Example 3.1. Both rows corrected, and the
   `Curve/TernaryForm.lean` row of Appendix A.1.3 gained `IsProductOfLinearForms`.
5. **The milestone table of Appendix A.1.2 ran off the right margin.** Its third column is a
   bare `l`, and the two rows this session lengthened (stages 3a and 3b) took the overfull
   `\hbox` from 57pt to 110pt --- about 3.9 cm past the text block, visible in the PDF but not
   caught by `make check-overflow`, which only fails on an overfull `\vbox`. The column is now
   `>{\raggedright\arraybackslash}p{7cm}` and the table fits; `make` reports no overfull box
   there at all.
6. Two docstrings sharpened: `invFisher_of_injective_eq_mul_inv` called `n(n-1)²/4` "positive"
   although its statement has no hypothesis on `n` (it is `0` for `n ≤ 1`), and the
   `Curve/Defect.lean` module docstring called `defect_nonneg` and `defect_eq_zero_iff`
   "declarations that assert a pencil exists", which they are not.

Reported but not applied, all cleanups rather than defects: the "undo the orthogonal
conjugation" computation `U * (Uᵀ * A * U) * Uᵀ = A` is written twice (inside
`Matrix.IsSymm.of_transpose_mul_mul` and inside `charpoly_eq_rootPoly_of_transpose_mul`) and
could be one `ToMathlib` lemma; `Curve/Defect.lean` twice rewrites `A + t • B` as
`(1 : ℝ) • A + t • B` by hand, which a `Represents.charpoly_add_smul` next to
`Represents.charpoly_left` would remove; and the thirteen-line real-arithmetic `have arith`
inside `stam` is about Mathlib's objects only and belongs in `ToMathlib/`. Each of the three
would add a declaration to a shared layer (or a new `ToMathlib` module, with its four-place
census update), which is more churn than the duplication costs.

## Next

Chapter 7 (`Curve/Collision.lean`, `Curve/Rigidity.lean`, `Curve/Split.lean`,
`Curve/SingularDirection.lean`): Lemmas 3.3–3.4, Theorem 1.2 and Corollary 1.3. `defect_eq_zero_iff`
is the interface it consumes.
