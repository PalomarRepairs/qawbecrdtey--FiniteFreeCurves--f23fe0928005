# Session 2026-09-21 02:06 UTC — Chapter 9, strict contraction

## Prompt

> Now let's work on Chapter 9. Please take special care of the correctness of definitions and
> theorems along with code quality as the codebase is getting large.

Book chapter 9 = paper Section 5: Theorem 5.1 (the one-sided root Jacobian is doubly stochastic
with strictly positive entries), Theorem 5.2 (strict score monotonicity in every `ℓᵖ`, `p > 1`),
Theorem 5.3 (strict contraction of the centered root distance) and Example 5.4 (the
repeated-root factor `xⁿ(x-b)`, with paper eq. (69)).

## Result

Chapter 9 is done. Five new modules of `FiniteFreeCurves/Contraction/` (the book planned four),
six new `ToMathlib/` modules and two lemmas added to older ones, additions to four existing
main-library modules, the book chapter rewritten, no new `sorry`. `lake build` is clean with the
package's single known `sorry`, `HeltonVinnikov.classGroup_exists_pow_eq`; `make` in `papers/`
builds a 186-page PDF with all three guards passing.

**Every declaration of chapter 9 is unconditional** — `#print axioms` reports only
`propext, Classical.choice, Quot.sound` for all of `jacobianLeft_pos`,
`jacobianLeft_mem_doublyStochastic`, `jacobianLeft_eq_div`, `eval_wronskian_pencil_pos`,
`simpleRooted_conv_rootPoly_update`, `sum_abs_score_rootMap_rpow_lt`,
`sum_abs_score_rootMap_rpow_eq_iff`, `score_rootMap_lpNorm_lt`, `centeredDist_rootMap_lt`,
`centeredDist_rootMap_const`, `jacobianLeft_eq_inv_sq_div`, `conv_example`, `rootMap_example`,
`jacobianLeft_example`, `score_example`. That is what the book predicted ("Section 5 of the paper
uses Fujie and not the determinantal representation"), and it is the first chapter since
chapter 5 with no conditional statement at all. Nothing in `Contraction/` imports `Curve/`.

## Method

Spec first (`chapter-sessions-parallel-workers`), in the scratchpad (`SPEC.md`): module map,
import graph, exact statement shapes, hypotheses, routes, file ownership, and the two deviations
from the book's plan below. **No forks**: `Frozen → Jacobian → {Score, Transport, Mixing}` is a
chain with one three-way fork at the end, which is not enough disjoint work to be worth a worker
(same conclusion as chapters 6, 7 and 8).

Before any Lean, the paper's claims were checked numerically (`scratchpad/ch9.py`,
`scratchpad/ch9b.py`) against a finite-difference Jacobian on four `(α, β)` pairs: `E` doubly
stochastic to 8 digits with all entries positive, the concrete cubic's output
`x³-4x²-9x+12`, its middle root `1`, the second row `(1,16,4)/21`, the score average `1/14`,
`E s(α) = s(γ)`, paper eq. (69), and — the point of the second script — that the Wronskian
`W = b_j a_j' - b_j' a_j` is monic of degree `2n`, positive on a wide grid, and that
`E[:,j] = W(γ)/r'(γ)²`. The Wronskian route was therefore known to be right before it was
written.

## The one real design decision: the Wronskian replaces Hermite–Kakeya–Obreschkoff

The book planned the positivity of `E` through **interlacing**: `r_t = a_j - t b_j` is
real-rooted for every real `t` with `deg a_j = n`, `deg b_j = n-1`, so the roots of `a_j` and
`b_j` interlace (one direction of HKO), and the signs of `r'(γ_i)` and `b_j(γ_i)` are then both
`(-1)^{n-i}`. The book itself called the HKO proof "elementary but not short" and gave it a
milestone of its own; it follows the `n` continuous, never-colliding root functions of the
pencil as `t → ±∞`.

**Nothing of that is needed.** With `W = wronskian b_j a_j = b_j a_j' - b_j' a_j`:

* `W` is monic of degree `2n` — the leading coefficients `1·(n+1)` of `b_j a_j'` and `n·1` of
  `b_j' a_j` cancel to `1`;
* `W` has **no real root**, by a two-line case split on `b_j(x)`:
  - `b_j(x) ≠ 0`: the member of the pencil through `x` is `t = a_j(x)/b_j(x)`, and
    `W(x) = b_j(x) r_t'(x) ≠ 0` because `r_t` is monic of degree `n+1` with `roots.Nodup`;
  - `b_j(x) = 0`: then `W(x) = -b_j'(x) a_j(x)`, where `b_j'(x) ≠ 0` because `b_j` is
    simple-rooted, and `a_j(x) ≠ 0` because otherwise `t = a_j'(x)/b_j'(x)` would give a double
    root;
* hence `W > 0` on `ℝ`, by Mathlib's `Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg`
  whose root hypothesis `∀ y, P.IsRoot y → y < x` is **vacuous** for a rootless `P`;
* and `a_j(γ_i) = α_j b_j(γ_i)` because `r_{α_j}(γ_i) = 0`, so `W(γ_i) = b_j(γ_i) r'(γ_i)` and

      E_ij = b_j(γ_i)/r'(γ_i) = W(γ_i)/r'(γ_i)² > 0.

This gives the paper's nonnegativity (which the paper takes from [GVSS26, Lemma 3.4] plus an
approximation of `β` by simple vectors) and the strict positivity in **one** statement, with no
limit, no approximation and no continuity of roots in `t`. Both hypotheses it needs —
`b_j` simple-rooted and every `a_j - t b_j` simple-rooted — were already in the milestone.

A counterexample found while stating it: `b.roots.Nodup` cannot be dropped. For
`a = X³ - X`, `b = X²` every `a - tX² = X(X² - tX - 1)` has three distinct real roots, yet
`W = X⁴ + X²` vanishes at `0`; `a` and `b` share the root `0` there, and `b'(0) = 0`.

## Second deviation: Theorem 5.3 needs no mean value inequality and no compactness

The book's `leannote` planned `Convex.norm_image_sub_le_of_norm_fderiv_le` on the segment plus
`IsCompact.exists_isMaxOn` for the constant `κ < 1`. Two problems: `Fin n → ℝ` carries the
**supremum** norm in Mathlib, not the Euclidean one that `d₂` uses, so the mean value inequality
would have to be transported through `EuclideanSpace`; and the compactness step also needs
`t ↦ E_t` continuous, i.e. one more application of the smooth-roots theorem.

Both disappear by pairing the path with the *fixed* vector `e = Ω(α̃°,β) - Ω(α°,β)`. Then
`ψ t = ⟨Ω(α_t,β), e⟩` is a **real** function of a real variable, with
`ψ' t = ⟨E_t v, e⟩ ≤ ‖E_t v‖₂‖e‖₂ < ‖v‖₂‖e‖₂ =: M` by Cauchy–Schwarz and strict Jensen for `x²`;
so `t ↦ M t - ψ t` has positive derivative on `(0,1)` and is continuous on `[0,1]`, hence is
strictly increasing (`strictMonoOn_of_deriv_pos`), and `‖e‖₂² = ψ 1 - ψ 0 < M` gives
`‖e‖₂ < ‖v‖₂`. The case `e = 0` is split off first, because the Cauchy–Schwarz step is strict
only for `e ≠ 0`.

## Hypotheses dropped

* **`2 ≤ n` everywhere.** "`β` is not constant" already forces it: in degree `n ≤ 1` every root
  vector is constant (`two_le_of_not_const`, `Contraction/Jacobian.lean`). No statement of the
  chapter carries a hypothesis on `n`.
* **`StrictMono α` in Theorem 5.1**, replaced by `Function.Injective α`: the entries of `E` do
  not see the order of the input roots. (`StrictMono` stays in Theorem 5.3, where it is real:
  `d₂` compares two vectors coordinatewise, which is the paper's "increasing matching".)

## A statement the book had wrong

The book planned `score_rootMap_const (hα : Function.Injective α) (b : ℝ) :
score (rootMap α (fun _ => b)) = score α`. **That is false** for an `α` that is not increasing:
convolution with `(x-b)ⁿ` translates the roots by `b`, but `Ω` returns them *sorted*, so the
score comes back permuted. What is true, and what the equality case of Theorem 5.2 needs, is
`exists_perm_score_rootMap_const : ∃ π, score (rootMap α (fun _ => b)) = score α ∘ π` and hence
the preservation of every `ℓᵖ` norm (`sum_abs_score_rootMap_rpow_const`). The book is corrected.

## Modules

### New, `FiniteFreeCurves/Contraction/` (5)

| file | content |
|---|---|
| `Frozen.lean` | `ms:onerootpencil`. `pencilConst` (`a_j = T_q(x p_j)`), `pencilSlope` (`b_j = T_q p_j`), paper eq. (66) as `conv_rootPoly_update`, eq. (65) as `pencilSlope_eq_conv_normDeriv`, monicity and degrees, `simpleRooted_pencilSlope`, `simpleRooted_conv_rootPoly_update`, `eval_wronskian_pencil_pos` |
| `Jacobian.lean` | `ms:thm51`. `jacobianLeft`, `jacobianLeft_mulVec`, `jacobianLeft_mulVec_score`, `jacobian_one_zero`, `sum_row_jacobianLeft`, `sum_col_jacobianLeft`, `hasDerivAt_rootMap_update`, `jacobianLeft_eq_div`, `jacobianLeft_pos`, `jacobianLeft_mem_doublyStochastic` |
| `Score.lean` | `ms:thm52`. `exists_score_ne`, `sum_abs_score_rootMap_rpow_lt`, `exists_perm_score_rootMap_const`, `sum_abs_score_rootMap_rpow_const`, `_le`, `_eq_iff`, `score_rootMap_lpNorm_lt` |
| `Transport.lean` | `ms:thm53`. `centeredDist`, `centeredDist_congr`, `centeredDist_eq_of_expect_eq`, `centeredDist_rootMap_eq`, `centeredDist_rootMap_lt`, `centeredDist_rootMap_const`, `centeredDist_rootMap_lt_iff` |
| `Mixing.lean` | `ms:ex54`. `frozen_X_pow_mul_X_sub_C`, `conv_eq_sub_smul_derivative`, `rootMap_ne_of_eq_X_pow_mul`, `jacobianLeft_eq_inv_sq_div` (paper eq. (69)), and the concrete cubic: `rootPoly_example`, `rootPoly_example_factor`, `conv_example`, `rootMap_example`, `jacobianLeft_example`, `score_example`, `score_rootMap_example` |

`Mixing.lean` is the fifth module the book did not plan: the book put Example 5.4 at the end of
`Contraction/Jacobian.lean`, but paper eq. (69) is a statement in its own right and the file rule
is one paper concept per file. Its content is named theorems, not the planned anonymous
`example` blocks — the chapter-6 precedent.

### New, `ToMathlib/` (6 modules, 9 lemmas; 72 modules → 78, 222 theorems → 231)

| file | content | merge cost |
|---|---|---|
| `Algebra/Polynomial/FieldDivision.lean` | `eval_derivative_ne_zero_of_roots_nodup` | none |
| `RingTheory/Polynomial/Wronskian.lean` | `IsMonicOfDegree.wronskian`, `eval_wronskian_ne_zero` (over **any** field) | `Degree/IsMonicOfDegree.lean` + `Algebra/Polynomial/FieldDivision.lean`, no cycle |
| `Analysis/Polynomial/Wronskian.lean` | `eval_wronskian_pos` | a new Mathlib file over `Analysis/Polynomial/Order.lean` |
| `Analysis/Convex/SpecificFunctions/Basic.lean` | `strictConvexOn_abs_rpow` | none |
| `Analysis/Convex/DoublyStochasticMatrix.lean` | `sum_lt_sum_of_mem_doublyStochastic` | `Analysis/Convex/Jensen.lean` |
| `Data/Fintype/EquivFin.lean` | `Fintype.two_le_card_of_not_const` | none |

plus two lemmas in existing modules: `Fintype.exists_ne_of_sum_eq_zero`
(`Algebra/BigOperators/Group/Finset/Basic.lean`) and
`eq_pow_X_sub_C_of_natDegree_le_rootMultiplicity` (`Algebra/Polynomial/RingDivision.lean`).

A seventh module, `Analysis/Real/Sqrt.lean` (Cauchy–Schwarz for finsets in square-root form), was
written and then **deleted**: Mathlib already has it as `Real.sum_mul_le_sqrt_mul_sqrt`, in
exactly the file it was destined for, two lines below the `Real.sum_sqrt_mul_sqrt_le` that the
first search *did* turn up. The code review caught it.

### Additions to existing main-library modules

* `Polynomial/RootVector.lean`: `rootPoly_const`, `rootPoly_eq_X_sub_C_mul`, `rootPoly_update`,
  `monic_X_mul_rootPoly`, `natDegree_X_mul_rootPoly`, `rootPoly_eq_pow_iff` (the point-mass
  criterion on root vectors).
* `Convolution/Derivative.lean`: `natDegree_normDeriv_le`, `coeff_normDeriv_self`,
  `monic_normDeriv`, `natDegree_normDeriv` — the file's own docstring had claimed the monicity
  since `records/20260914_055709` without stating it.
* `Convolution/Covariance.lean`: `conv_rootPoly_const` (convolving a root vector with a point
  mass translates it), and `rootPoly_zero_conv` — its case `b = 0` — now uses `rootPoly_const`
  instead of re-proving it inline.
* `Score/RootMap.lean`: `sum_rootMap`, `expect_rootMap`, `rootMap_add_const` (translation
  covariance of `Ω`, which is the `E 1 = 1` of Theorem 5.1), `rootMap_const` (`Ω(ρ, b·1) = ρ + b`
  for increasing `ρ`) and `balance_rootMap_balance` (what makes `centeredDist` computable from
  the centered inputs).

## Mathlib lemmas found and used

`doublyStochastic`, `mem_doublyStochastic_iff_sum`, `sum_row_of_mem_doublyStochastic`,
`sum_col_of_mem_doublyStochastic` (`Analysis/Convex/DoublyStochasticMatrix.lean`);
`StrictConvexOn.map_sum_lt` (`Analysis/Convex/Jensen.lean`); `strictConvexOn_rpow`,
`Even.strictConvexOn_pow`; `Polynomial.wronskian` (note `wronskian a b = a b' - a' b`, so the
one wanted here is `wronskian b a`); `Polynomial.IsMonicOfDegree` with `.mul`, `.sub`,
`.ne_zero`, `isMonicOfDegree_iff`, `isMonicOfDegree_one_iff`, `isMonicOfDegree_zero_iff`;
`Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg` (`Analysis/Polynomial/Order.lean`);
`Polynomial.one_lt_rootMultiplicity_iff_isRoot`; `Polynomial.natDegree_derivative`,
`leadingCoeff_derivative` (both unconditional, under `IsAddTorsionFree`);
`Finset.sum_mul_sq_le_sq_mul_sq` and `Real.sum_mul_le_sqrt_mul_sqrt`;
`Fintype.card_le_one_iff_subsingleton` (in `Data/Fintype/EquivFin.lean`, not `Card.lean`);
`strictMonoOn_of_deriv_pos`; `hasDerivAt_pi`;
`HasDerivAt.sum` (+ `Finset.sum_fn`); `Finset.univ_sum_single`; `Fin.prod_univ_succAbove`,
`Fin.succAbove_right_injective`, `Fin.succAbove_ne`; `Function.update_eq_self`,
`Function.update_of_ne`; `Fintype.expect_balance`, `Fintype.sum_balance`;
`Finset.sum_erase_eq_sub`; `Monic.of_mul_monic_left`, `Monic.natDegree_eq_zero`;
`IsAddTorsionFree.nsmul_right_injective`.

Searched for and **not** in Mathlib: strict convexity of `|x|^p` on `ℝ` (only `x^p` on
`[0,∞)`); any Jensen
statement for `doublyStochastic`; anything about `Polynomial.wronskian` over `ℝ` or about
real pencils; "a monic polynomial whose multiplicity at a point equals its degree is
`(X - C a)^n`"; "a root of a polynomial with `roots.Nodup` is simple".
Searched for and **wrongly** believed missing: the square-root form of Cauchy–Schwarz for
finsets — see the deleted module above.

## Dead ends and traps (new ones)

* **`Finset.sum_subset` direction.** `Finset.sum_subset h hf : ∑ x ∈ s₁, f x = ∑ x ∈ s₂, f x`
  needs `hf : ∀ x ∈ s₂, x ∉ s₁ → f x = 0`; `rw [← Finset.sum_subset …]` is how a sum over
  `range (n+2)` collapses to one over `range 2`. `simp only [mem_range, not_lt] at hk2` is
  needed for the `x ∉ s₁` hypothesis.
* **`LinearMap.sum_apply` leaves the smul outside**: `(∑ k, c k • (derivative ^ k)) f` becomes
  `∑ k, ((c k • derivative ^ k) f)`, not `∑ k, c k • (derivative ^ k) f`; a following
  `simp only [LinearMap.smul_apply, Module.End.pow_apply]` is what puts it in the shape the rest
  of the proof wants.
* **`add_le_add_right h s` proves `s + a ≤ s + b`**, not `a + s ≤ b + s`; the one that adds on
  the right is `add_le_add_left`. Cost two rounds.
* **`hasDerivAt_id t` introduces an `id`** that `ring` cannot see through: a goal
  `a + s * v = a + v * id s` needs `id_eq` in the `simp only` set. Where the composed derivative
  is wanted in closed form, `rw [hfun]; simp` beat every explicit `HasDerivAt` chain.
* **`HasDerivAt.sub` on `ℝ → ℝ` can pick a `Pi` instance path.** `((hasDerivAt_id t).const_mul M).sub h`
  elaborated to a statement about `(fun y ↦ M * id y) - ψ` with
  `RCLike.toInnerProductSpaceReal.toModule` in place of `Semiring.toModule`, so `hd.deriv`
  did not match the goal. Naming the first factor in its own `have` with an explicit type
  (`HasDerivAt (fun s : ℝ ↦ M * s) M t`) fixed it.
* **`rw [← hsq]` rewrites inside square roots too**: turning `∑ e²` into `√(∑ e²) * √(∑ e²)`
  by `rw` also rewrote the `∑ e²` *under* the other `√`. Stating the cancellation as a `have`
  and `rw`ing it in the goal after `refine lt_of_mul_lt_mul_right ?_ _` is the way round.
* **`set x := e with h` inside a `refine` whose later arguments mention `e`** left
  `rootPoly ?m` metavariables in `exists_atom_of_two_le_rootMultiplicity_conv`; writing the
  argument out (`realRooted_rootPoly (Function.update α j t)`) instead of `set` fixed it. Same
  trap as the eleventh and twelfth parts of `records/20260917_180012`.
* **`field_simp` needs the nonvanishing facts in the context**, and in
  `Contraction/Mixing.lean` it expanded `(x - α k)⁻¹ ^ 2` into `((x - α k)^2)⁻¹` and then failed
  to clear `((n : ℝ) + 1)⁻¹`; the working shape was a `calc` that multiplies by `d ^ 2`
  explicitly and a `linear_combination` with the coefficients written out.
* **`![a, b, c] 2` is `rfl` but neither `simp` nor `norm_num` evaluates it** (index `0` and `1`
  are fine). Every numeric goal in `Contraction/Mixing.lean` needed a
  `have : ![…] 2 = … := rfl` in its `rw`/`norm_num` set. `Fin.sum_univ_three` does fire on a
  `∑ k : Fin (2+1)`.
* **`norm_num` normalises `-1/2` to `-(1/2)` inside `![…]`**, so a `show … from rfl` fact about
  the literal vector stops matching after it; the `rw` has to come first.
* `abs_add` is `abs_add_le` at this version. `Finset.card_univ` is not in scope in
  `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean` (use `Finset.card_pos`).
  `NoZeroSMulDivisors` is not in scope there either — `IsAddTorsionFree` is.
  `field_simp` and `linear_combination` are **not** available in
  `ToMathlib/RingTheory/Polynomial/Wronskian.lean` (its imports stop below the tactic files),
  which is why its two divisions are introduced opaquely with
  `obtain ⟨c, hc⟩ : ∃ c, a = c * b := ⟨a / b, (div_mul_cancel₀ _ h).symm⟩` and finished by `ring`.

## Open `sorry`s

One, unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` (Hanselka's Theorem 4.1).

## Files touched

New: `FiniteFreeCurves/Contraction/{Frozen,Jacobian,Score,Transport,Mixing}.lean`;
`ToMathlib/Algebra/Polynomial/FieldDivision.lean`,
`ToMathlib/RingTheory/Polynomial/Wronskian.lean`,
`ToMathlib/Analysis/Polynomial/Wronskian.lean`,
`ToMathlib/Analysis/Convex/{DoublyStochasticMatrix,SpecificFunctions/Basic}.lean`,
`ToMathlib/Data/Fintype/EquivFin.lean`; `records/20260921_020638/summary.md`.

Modified: `FiniteFreeCurves.lean`, `ToMathlib.lean`,
`FiniteFreeCurves/Polynomial/RootVector.lean`,
`FiniteFreeCurves/Convolution/{Covariance,Derivative}.lean`,
`FiniteFreeCurves/Score/RootMap.lean`,
`ToMathlib/Algebra/BigOperators/Group/Finset/Basic.lean`,
`ToMathlib/Algebra/Polynomial/RingDivision.lean`;
`papers/chapter-9/section-1/subsection-{1,2}.tex`,
`papers/chapter-9/section-2/subsection-{1,2,3}.tex`,
`papers/chapter-2/section-1/subsection-4.tex`,
`papers/chapter-A/section-1/subsection-{1,2,3}.tex`; `CLAUDE.md`.

## Code review

`/code-review xhigh` on the Lean diff returned fifteen findings; all were acted on. Three were
substantive:

1. **`Finset.sum_mul_le_sqrt_mul_sqrt` restated Mathlib.** The whole
   `ToMathlib/Analysis/Real/Sqrt.lean` was a copy of `Real.sum_mul_le_sqrt_mul_sqrt`, in the file
   it was destined for. Module deleted, `Contraction/Transport.lean` turned over to Mathlib's,
   and the false claim removed from the book and from this record.
2. **`ToMathlib/Analysis/Real/Sqrt.lean` was missing from `ToMathlib.lean`** (it built only
   because a consumer imported it). Moot after the deletion, but the check is now part of the
   close-out: `comm` the modules on disk against the `public import` lines of both roots.
3. **`eval_wronskian_ne_zero` carried an unused `[CharZero K]`.** Dropped; the lemma holds over
   any field.

The other twelve were placement and documentation, all real: `two_le_of_not_const` mentions no
project vocabulary and became `Fintype.two_le_card_of_not_const` in
`ToMathlib/Data/Fintype/EquivFin.lean` (its proof uses `Fintype.card_le_one_iff_subsingleton`,
which lives in `EquivFin.lean`, not in `Card.lean` — so that, and not the existing
`ToMathlib/Data/Fintype/Card.lean`, is the destination); `balance_rootMap_balance` is root-map
vocabulary and moved to `Score/RootMap.lean`; `rootMap_balance`'s inline `have hmean` was a
verbatim copy of the new `expect_rootMap`, so the two new mean lemmas moved above it and it now
quotes one; a dead `have hsum` in `Mixing.lean`; `Jacobian.lean`'s docstring still described the
Example 5.4 section that had moved to `Mixing.lean`; the `ms:onerootpencil` status line claimed
`rootPoly_update` was in `Frozen.lean` when it is in `Polynomial/RootVector.lean`; three new
declarations had no docstring; a duplicated `variable` binder; "not a point mass as soon as
`n ≥ 2`" should be `n ≥ 1` in this file's indexing; `score_example`'s docstring claimed `1/14`
is the score of the middle output root without proving it (now `score_rootMap_example`); an
identifier split across a line break in a module docstring; and an overstated merge cost.

## A book failure mode found while rendering

`\lean{...}` is `\path`, and an em-dash `---` placed at the *start of the next line* right after
a `\lean{...}` is **silently dropped** from the PDF: the rendered text runs
"…`b * a' - b' * a`  note the order of the arguments — and…" with the first dash missing and only
whitespace in its place. `make check-glyphs` does not catch it (nothing is missing from a font),
and `make check-overflow` does not either. On the *same* line the same `---` renders, which is
what the rest of the book does. Found by rendering page 99 with
`gs -sDEVICE=png16m -r200 -dFirstPage=107 -dLastPage=107`; fixed by moving the `---` up to the
line the `\lean{}` ends.

## Second code review, over the whole tree

Run after the book, as `records/20260919_154912` and `records/20260921_003521` recommend. Thirteen
findings, all documentation, placement or hygiene — no mathematical error, in either pass. All
acted on:

* **imports that were not where their use is.** `Contraction/Jacobian.lean` imported the two
  `ToMathlib/` convexity and fintype modules but uses neither; `Score.lean` and `Transport.lean`
  use them and did not import them (they built only through `Jacobian.lean`). Corrected in both
  directions; `Jacobian.lean` now imports Mathlib's `Analysis/Convex/DoublyStochasticMatrix` for
  `doublyStochastic` itself.
* **the point-mass translation proved twice.** The four-line
  `rootPoly ρ ⊞[n] rootPoly (b·1) = rootPoly (ρ + b)` appeared verbatim in `Score.lean` and
  `Transport.lean`; it is now `conv_rootPoly_const` in `Convolution/Covariance.lean` (whose
  `rootPoly_zero_conv` is its case `b = 0`) and `rootMap_const` in `Score/RootMap.lean`.
* **`eval_wronskian_ne_zero` assumed `b.Monic` where the proof uses only `b ≠ 0`.** Weakened.
* **Theorem 5.3 was not packaged as the paper's equivalence**, unlike Theorem 5.2 in the same
  session; `centeredDist_rootMap_lt_iff` now is, with `StrictMono` endpoints, and the point-mass
  half is supplied through `StrictMono.monotone`.
* **the shared frozen-operator step of `Contraction/Mixing.lean`** was an inline `have` in two
  consecutive theorems, with the cast written two different ways; it is now
  `conv_eq_sub_smul_derivative`.
* `centeredDist_nonneg` and `centeredDist_comm` were used nowhere and were deleted.
* three stale or inaccurate docstrings (`count_roots` is in `Roots.lean`, not in the destination
  `FieldDivision.lean`; Mathlib's Wronskian file has four public imports, not one; the module
  docstring of `Jacobian.lean` cited a lemma it does not use), the `\deps` line of `ms:thm51`
  missing `ms:transport` (the figure already has that arrow, since its root-map node *is* score
  transport), a straight ASCII opening quote in the book that rendered as a closing one, a
  garbled sentence in the CLAUDE.md directory census, and one stale lemma name in CLAUDE.md left
  over from the first review's rename.
