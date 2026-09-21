module

public import FiniteFreeCurves.Tangent.Convolution

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Paper Example 6.5: a double collision with a surviving root

Book chapter 10 §2.3. In degree `n = 3`, take `p_ε = (x² - ε²)(x - 2)` and `q_ε = x³ - 4ε²x`,
that is the root vectors

  `α = (0, 0, 2)`,  `u = (-1, 1, 0)`,  `β = (0, 0, 0)`,  `v = (-2, 0, 2)`.

At `ε = 0` the first input has a double root at `0` with velocities `-1, 1` and the second a
triple root at `0` with velocities `-2, 0, 2`, so `m = 2`, `k = 3` and `r = 2`. The example
checks the definitions of the chapter against the paper's computation:

* the tangent polynomial is `Q = (z² - 1) ⊞[2] (z² - 4/3) = z² - 7/3`
  (`tangentPoly_doubleCollision`);
* the tangent constant is `c_tan = -2` (`tangentConst_doubleCollision`), the remaining input root
  entering only through `0 - 2`;
* the moving inputs really are the root polynomials of `α + εu` and `β + εv`
  (`rootPoly_doubleCollision_left`, `rootPoly_doubleCollision_right`), so the two halves of the
  example are about the same family;
* the output is `h_ε = x³ - 2x² - 5ε²x + (14/3)ε²` (`conv_doubleCollision`, paper eq. (81)),
  whose rescaling `ε^{-2} h_ε(εz) = -2(z² - 7/3) + ε(z³ - 5z)` exhibits both the leading term
  `c_tan Q` and the remainder of eq. (72) (`eval_conv_doubleCollision`).

Like paper Example 3.1 (`Curve/Defect.lean`) and Example 5.4 (`Contraction/Mixing.lean`) these
are named theorems and not anonymous `example`s, so that the book can point at them.

The convolutions are computed from the differential-operator form
`conv_eq_sum_iterate_derivative` — the derivatives first, so that `C (ε²)` is still a single
`C` when `derivative_C` fires — and the resulting polynomial identity is checked pointwise with
`Polynomial.funext`, which turns the constants `C (14/3)` into real numbers that `ring` can
compute with.
-/

open Polynomial Finset

namespace FiniteFree

/-- The blocks of the first input of paper Example 6.5: the double root at `0`. -/
theorem block_doubleCollision_left : block (![0, 0, 2] : Fin 3 → ℝ) 0 = {0, 1} := by
  ext i
  fin_cases i <;> simp [mem_block]

/-- The blocks of the second input of paper Example 6.5: the triple root at `0`. -/
theorem block_doubleCollision_right : block (![0, 0, 0] : Fin 3 → ℝ) 0 = univ := by
  ext i
  fin_cases i <;> simp [mem_block]

/-- Paper Example 6.5: the collision at `0 + 0` has multiplicity `r = 2 + 3 - 3 = 2`. -/
theorem tangentDegree_doubleCollision :
    tangentDegree (![0, 0, 2] : Fin 3 → ℝ) ![0, 0, 0] 0 0 = 2 := by
  rw [tangentDegree, block_doubleCollision_left, block_doubleCollision_right]
  simp

/-- The velocity polynomial of the colliding block of the first input, `U = z² - 1`. -/
theorem blockPoly_doubleCollision_left :
    blockPoly (![-1, 1, 0] : Fin 3 → ℝ) {0, 1} = X ^ 2 - C 1 := by
  rw [blockPoly, Finset.prod_pair (by decide)]
  simp
  ring

/-- The velocity polynomial of the colliding block of the second input, `V = z³ - 4z`. -/
theorem blockPoly_doubleCollision_right :
    blockPoly (![-2, 0, 2] : Fin 3 → ℝ) univ = X ^ 3 - C 4 * X := by
  have h4 : (C 4 : ℝ[X]) = C 2 * C 2 := by rw [← map_mul]; norm_num
  rw [blockPoly, Fin.prod_univ_three, h4]
  simp
  ring

/-- Paper Example 6.5: `(z² - 1) ⊞[2] (z² - 4/3) = z² - 7/3`, the tangent polynomial. -/
theorem conv_tangentPoly_doubleCollision :
    (X ^ 2 - C 1) ⊞[2] (X ^ 2 - C (4 / 3)) = X ^ 2 - C (7 / 3 : ℝ) := by
  have hp : ((X : ℝ[X]) ^ 2 - C 1).natDegree ≤ 2 := by compute_degree
  rw [conv_eq_sum_iterate_derivative hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Function.iterate_zero_apply, Function.iterate_succ_apply', Nat.factorial, derivative_sub,
    derivative_X_pow, derivative_C, coeff_sub, coeff_X_pow, coeff_C]
  refine Polynomial.funext fun z ↦ ?_
  simp
  ring

/-- Paper Example 6.5, eq. (70): the tangent polynomial is `Q(z) = z² - 7/3`. -/
theorem tangentPoly_doubleCollision :
    tangentPoly (![0, 0, 2] : Fin 3 → ℝ) ![0, 0, 0] ![-1, 1, 0] ![-2, 0, 2] 0 0 =
      X ^ 2 - C (7 / 3 : ℝ) := by
  have hU : normIterDeriv 2 2 (blockPoly (![-1, 1, 0] : Fin 3 → ℝ) {0, 1}) = X ^ 2 - C 1 := by
    rw [blockPoly_doubleCollision_left, normIterDeriv]
    simp
  have hV : normIterDeriv 3 2 (blockPoly (![-2, 0, 2] : Fin 3 → ℝ) univ) =
      X ^ 2 - C (4 / 3) := by
    rw [blockPoly_doubleCollision_right, normIterDeriv]
    refine Polynomial.funext fun z ↦ ?_
    simp [Nat.factorial]
    ring
  rw [tangentPoly_eq, tangentDegree_doubleCollision, block_doubleCollision_left,
    block_doubleCollision_right]
  rw [show #({0, 1} : Finset (Fin 3)) = 2 by decide,
    show #(univ : Finset (Fin 3)) = 3 by decide, hU, hV, conv_tangentPoly_doubleCollision]

/-- Paper Example 6.5, eq. (71): the tangent constant is `c_tan = -2`. -/
theorem tangentConst_doubleCollision :
    tangentConst (![0, 0, 2] : Fin 3 → ℝ) ![0, 0, 0] 0 0 = -2 := by
  rw [tangentConst, tangentDegree_doubleCollision, block_doubleCollision_left,
    block_doubleCollision_right]
  rw [show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide,
    show (univ : Finset (Fin 3))ᶜ = ∅ by decide,
    show #({0, 1} : Finset (Fin 3)) = 2 by decide,
    show #(univ : Finset (Fin 3)) = 3 by decide]
  simp [Nat.factorial]
  norm_num

/-- Paper Example 6.5: the moving first input is `p_ε = (x² - ε²)(x - 2)`, which is what ties
the root vectors `α`, `u` of the example to the polynomial `conv_doubleCollision` convolves. -/
theorem rootPoly_doubleCollision_left (ε : ℝ) :
    rootPoly ((![0, 0, 2] : Fin 3 → ℝ) + ε • ![-1, 1, 0]) = (X ^ 2 - C (ε ^ 2)) * (X - C 2) := by
  refine Polynomial.funext fun z ↦ ?_
  rw [eval_rootPoly, Fin.prod_univ_three]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, eval_mul, eval_sub, eval_pow,
    eval_X, eval_C]
  ring

/-- Paper Example 6.5: the moving second input is `q_ε = x³ - 4ε²x`. -/
theorem rootPoly_doubleCollision_right (ε : ℝ) :
    rootPoly ((![0, 0, 0] : Fin 3 → ℝ) + ε • ![-2, 0, 2]) = X ^ 3 - C (4 * ε ^ 2) * X := by
  refine Polynomial.funext fun z ↦ ?_
  rw [eval_rootPoly, Fin.prod_univ_three]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, eval_mul, eval_sub, eval_pow,
    eval_X, eval_C]
  ring

/-- Paper Example 6.5, eq. (81): the output of the affine family,
`h_ε = x³ - 2x² - 5ε²x + (14/3)ε²`. -/
theorem conv_doubleCollision (ε : ℝ) :
    ((X ^ 2 - C (ε ^ 2)) * (X - C 2)) ⊞[3] (X ^ 3 - C (4 * ε ^ 2) * X) =
      X ^ 3 - C 2 * X ^ 2 - C (5 * ε ^ 2) * X + C (14 / 3 * ε ^ 2) := by
  have hexp : ((X : ℝ[X]) ^ 2 - C (ε ^ 2)) * (X - C 2) =
      X ^ 3 - C 2 * X ^ 2 - C (ε ^ 2) * X + C 2 * C (ε ^ 2) := by ring
  have hp : ((X : ℝ[X]) ^ 3 - C 2 * X ^ 2 - C (ε ^ 2) * X + C 2 * C (ε ^ 2)).natDegree ≤ 3 := by
    compute_degree
  rw [hexp, conv_eq_sum_iterate_derivative hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Function.iterate_zero_apply, Function.iterate_succ_apply', Nat.factorial, derivative_add,
    derivative_sub, derivative_X_pow, derivative_C, derivative_mul, derivative_X,
    coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X]
  refine Polynomial.funext fun z ↦ ?_
  simp
  ring

/-- Paper Example 6.5, eq. (72) on the example: rescaling the output by `ε` exhibits the leading
term `c_tan · Q = -2(z² - 7/3)` and a remainder of order `ε`. This is the identity the two
halves of the example are for; it is stated at the level of *evaluations*, since the rescaling
`ε⁻²h_ε(εz)` is not a polynomial identity in `ε`. -/
theorem eval_conv_doubleCollision (ε z : ℝ) :
    (rootPoly ((![0, 0, 2] : Fin 3 → ℝ) + ε • ![-1, 1, 0]) ⊞[3]
        rootPoly ((![0, 0, 0] : Fin 3 → ℝ) + ε • ![-2, 0, 2])).eval (ε * z) =
      ε ^ 2 * (-2 * (z ^ 2 - 7 / 3) + ε * (z ^ 3 - 5 * z)) := by
  rw [rootPoly_doubleCollision_left, rootPoly_doubleCollision_right, conv_doubleCollision]
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  ring

end FiniteFree
