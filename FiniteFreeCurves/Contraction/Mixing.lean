module

public import FiniteFreeCurves.Contraction.Jacobian

import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# A repeated-root factor that strictly mixes velocities

Paper Example 5.4 (book, ch. 14). In the degree `n + 1` this file works in, the factor
`q = xⁿ(x - b)` with `b ≠ 0` has a root of multiplicity `n` — repeated as soon as `n ≥ 2` —
and is not a point mass as soon as `n ≥ 1`, so paper Theorem 5.1 applies to it; here its
one-sided Jacobian is computed in closed form.

Only two coefficients of `q` are nonzero, so its frozen operator is the first-order
`T_q = I - (b/(n+1)) ∂` (`frozen_X_pow_mul_X_sub_C`), and the whole example is an exercise in
that single differentiation. Writing `pⱼ` for the cofactor of `αⱼ` in `P_α` and `d = γᵢ - αⱼ`,
the two relations `P_α = (x - αⱼ) pⱼ` and `T_q P_α (γᵢ) = 0` give

  `T_q pⱼ (γᵢ) = (b/(n+1)) · P_α(γᵢ) / d²`,

and the row sum `∑ⱼ Eᵢⱼ = 1` of paper Theorem 5.1 identifies the common factor, leaving paper
eq. (69),

  `Eᵢⱼ = (γᵢ - αⱼ)⁻² / ∑ₖ (γᵢ - αₖ)⁻²`   (`jacobianLeft_eq_inv_sq_div`),

visibly positive. No output root meets an input root, because `T_q P_α (αⱼ) = -(b/(n+1)) P_α'(αⱼ)`
does not vanish; that is what makes the denominators legitimate.

The last part is the paper's concrete cubic `f = x³ - 9x`, `q = x²(x - 4)`: the output is
`x³ - 4x² - 9x + 12 = (x - 1)(x² - 3x - 12)`, its middle root is `1`, and the second row of `E`
is `(1, 16, 4)/21`, which averages the input score `(-1/2, 0, 1/2)` to `1/14` — and `1/14` is
indeed the score of that output root, which is score transport read off one row.
-/

open Polynomial Finset Matrix

namespace FiniteFree

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
/-- Paper Example 5.4: the frozen operator of `q = xⁿ(x - b)` is the first-order operator
`I - (b/(n+1)) ∂`, because only the top two coefficients of `q` are nonzero. -/
theorem frozen_X_pow_mul_X_sub_C (b : K) (f : K[X]) :
    frozen (n + 1) (X ^ n * (X - C b)) f = f - (b / (n + 1)) • derivative f := by
  have hexp : (X : K[X]) ^ n * (X - C b) = X ^ (n + 1) - C b * X ^ n := by
    rw [mul_sub, ← pow_succ, mul_comm ((X : K[X]) ^ n) (C b)]
  have hc0 : ((X : K[X]) ^ n * (X - C b)).coeff (n + 1) = 1 := by
    rw [hexp, coeff_sub, coeff_X_pow, ite_eq_left rfl, coeff_C_mul, coeff_X_pow,
      ite_eq_right (by lia)]
    ring
  have hc1 : ((X : K[X]) ^ n * (X - C b)).coeff n = -b := by
    rw [hexp, coeff_sub, coeff_X_pow, ite_eq_right (by lia), coeff_C_mul, coeff_X_pow,
      ite_eq_left rfl]
    ring
  have hcz : ∀ m, m < n → ((X : K[X]) ^ n * (X - C b)).coeff m = 0 := fun m hm ↦ by
    rw [hexp, coeff_sub, coeff_X_pow, ite_eq_right (by lia), coeff_C_mul, coeff_X_pow,
      ite_eq_right (by lia)]
    ring
  rw [frozen, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, Module.End.pow_apply]
  have hsplit : ∑ k ∈ range (n + 1 + 1),
      (((X : K[X]) ^ n * (X - C b)).coeff (n + 1 - k) / ((n + 1).descFactorial k : K)) •
        derivative^[k] f
      = ∑ k ∈ range 2, (((X : K[X]) ^ n * (X - C b)).coeff (n + 1 - k) /
        ((n + 1).descFactorial k : K)) • derivative^[k] f := by
    refine (Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hk2 ↦ ?_)).symm
    · rw [mem_range] at hk ⊢
      lia
    · rw [mem_range] at hk
      simp only [mem_range, not_lt] at hk2
      rw [hcz _ (by lia), zero_div, zero_smul]
  rw [hsplit, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.descFactorial_zero, Nat.descFactorial_one, hc0, hc1, Function.iterate_zero_apply,
    Function.iterate_one, Nat.cast_one, div_one, one_smul,
    show (-b : K) / ((n + 1 : ℕ) : K) = -(b / ((n : K) + 1)) from by push_cast; ring, neg_smul,
    ← sub_eq_add_neg]

variable {α β : Fin (n + 1) → ℝ}

/-- Paper Example 5.4, on root vectors: for `P_β = xⁿ(x - b)` convolution of degree `n + 1` is
`f ↦ f - (b/(n+1)) f'`. -/
theorem conv_eq_sub_smul_derivative {b : ℝ} (hq : rootPoly β = X ^ n * (X - C b)) {f : ℝ[X]}
    (hf : f.natDegree ≤ n + 1) :
    f ⊞[n + 1] rootPoly β = f - (b / ((n : ℝ) + 1)) • derivative f := by
  rw [← frozen_apply hf, hq, frozen_X_pow_mul_X_sub_C]

/-- Paper Example 5.4: no output root meets an input root, since
`T_q P_α (αⱼ) = -(b/(n+1)) P_α'(αⱼ) ≠ 0`. -/
theorem rootMap_ne_of_eq_X_pow_mul (hα : Function.Injective α) {b : ℝ} (hb : b ≠ 0)
    (hq : rootPoly β = X ^ n * (X - C b)) (i j : Fin (n + 1)) : rootMap α β i ≠ α j := by
  have hne : (rootPoly α ⊞[n + 1] rootPoly β).eval (α j) ≠ 0 := by
    rw [conv_eq_sub_smul_derivative hq (natDegree_rootPoly α).le, eval_sub, eval_smul,
      smul_eq_mul, eval_rootPoly,
      Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), zero_sub, neg_ne_zero]
    exact mul_ne_zero (div_ne_zero hb (by positivity))
      (eval_derivative_rootPoly_ne_zero hα j)
  intro h
  refine hne ?_
  rw [← h, ← rootPoly_rootMap α β, eval_rootPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

/-- Paper eq. (69): for the repeated-root factor `q = xⁿ(x - b)` with `b ≠ 0` the entries of the
one-sided Jacobian have the closed form `Eᵢⱼ ∝ (γᵢ - αⱼ)⁻²`, visibly positive. -/
theorem jacobianLeft_eq_inv_sq_div (hα : Function.Injective α) {b : ℝ} (hb : b ≠ 0)
    (hq : rootPoly β = X ^ n * (X - C b)) (i j : Fin (n + 1)) :
    jacobianLeft α β i j =
      (rootMap α β i - α j)⁻¹ ^ 2 / ∑ k, (rootMap α β i - α k)⁻¹ ^ 2 := by
  have hc : (b / ((n : ℝ) + 1)) ≠ 0 := div_ne_zero hb (by positivity)
  -- no output root meets an input root, and `P_α` does not vanish at an output root
  have hd : ∀ k, rootMap α β i - α k ≠ 0 := fun k ↦
    sub_ne_zero.2 (rootMap_ne_of_eq_X_pow_mul hα hb hq i k)
  have hPx : (rootPoly α).eval (rootMap α β i) ≠ 0 := by
    rw [eval_rootPoly]
    exact Finset.prod_ne_zero_iff.2 fun k _ ↦ hd k
  -- `T_q P_α (γᵢ) = 0` relates `P_α` and its derivative at `γᵢ`
  have hroot : (rootPoly α).eval (rootMap α β i) =
      (b / ((n : ℝ) + 1)) * (derivative (rootPoly α)).eval (rootMap α β i) := by
    have h0 : (rootPoly α ⊞[n + 1] rootPoly β).eval (rootMap α β i) = 0 := by
      rw [← rootPoly_rootMap α β, eval_rootPoly]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rw [conv_eq_sub_smul_derivative hq (natDegree_rootPoly α).le, eval_sub, eval_smul,
      smul_eq_mul] at h0
    linarith
  -- the key computation: `T_q pⱼ (γᵢ) = (b/(n+1)) P_α(γᵢ) / (γᵢ - αⱼ)²`
  have hslope : ∀ k : Fin (n + 1), (pencilSlope (rootPoly β) α k).eval (rootMap α β i)
      = (b / ((n : ℝ) + 1)) * (rootPoly α).eval (rootMap α β i) *
        (rootMap α β i - α k)⁻¹ ^ 2 := by
    intro k
    have hfac := rootPoly_eq_X_sub_C_mul α k
    have h1 : (rootPoly α).eval (rootMap α β i) = (rootMap α β i - α k) *
        (rootPoly (α ∘ k.succAbove)).eval (rootMap α β i) := by
      rw [hfac]
      simp
    have h2 : (derivative (rootPoly α)).eval (rootMap α β i) =
        (rootPoly (α ∘ k.succAbove)).eval (rootMap α β i) + (rootMap α β i - α k) *
          (derivative (rootPoly (α ∘ k.succAbove))).eval (rootMap α β i) := by
      conv_lhs => rw [hfac]
      rw [derivative_mul]
      simp
    have h4 : (b / ((n : ℝ) + 1)) *
        (derivative (rootPoly (α ∘ k.succAbove))).eval (rootMap α β i) * (rootMap α β i - α k)
        = ((rootMap α β i - α k) - b / ((n : ℝ) + 1)) *
          (rootPoly (α ∘ k.succAbove)).eval (rootMap α β i) := by
      have h3 : (rootPoly α).eval (rootMap α β i) = (b / ((n : ℝ) + 1)) *
          ((rootPoly (α ∘ k.succAbove)).eval (rootMap α β i) + (rootMap α β i - α k) *
            (derivative (rootPoly (α ∘ k.succAbove))).eval (rootMap α β i)) := by
        rw [hroot, h2]
      linear_combination h1 - h3
    have hkey : (rootPoly (α ∘ k.succAbove)).eval (rootMap α β i) -
        (b / ((n : ℝ) + 1)) * (derivative (rootPoly (α ∘ k.succAbove))).eval (rootMap α β i)
        = (b / ((n : ℝ) + 1)) * (rootPoly α).eval (rootMap α β i) *
          (rootMap α β i - α k)⁻¹ ^ 2 := by
      have hgoal : ((rootPoly (α ∘ k.succAbove)).eval (rootMap α β i) -
          (b / ((n : ℝ) + 1)) *
            (derivative (rootPoly (α ∘ k.succAbove))).eval (rootMap α β i)) *
          (rootMap α β i - α k) ^ 2
          = (b / ((n : ℝ) + 1)) * (rootPoly α).eval (rootMap α β i) := by
        linear_combination (-(rootMap α β i - α k)) * h4 + (-(b / ((n : ℝ) + 1))) * h1
      calc (rootPoly (α ∘ k.succAbove)).eval (rootMap α β i) -
            (b / ((n : ℝ) + 1)) *
              (derivative (rootPoly (α ∘ k.succAbove))).eval (rootMap α β i)
          = (((rootPoly (α ∘ k.succAbove)).eval (rootMap α β i) -
              (b / ((n : ℝ) + 1)) *
                (derivative (rootPoly (α ∘ k.succAbove))).eval (rootMap α β i)) *
            (rootMap α β i - α k) ^ 2) * (rootMap α β i - α k)⁻¹ ^ 2 := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ (hd k), one_pow, mul_one]
        _ = (b / ((n : ℝ) + 1)) * (rootPoly α).eval (rootMap α β i) *
              (rootMap α β i - α k)⁻¹ ^ 2 := by rw [hgoal]
    have hpj : (rootPoly (α ∘ k.succAbove)).natDegree ≤ n + 1 := by
      rw [natDegree_rootPoly]
      lia
    rw [pencilSlope, conv_eq_sub_smul_derivative hq hpj, eval_sub, eval_smul, smul_eq_mul]
    exact hkey
  -- the row sum identifies the derivative of the output polynomial
  have hr' : (derivative (rootPoly α ⊞[n + 1] rootPoly β)).eval (rootMap α β i) ≠ 0 := by
    rw [← rootPoly_rootMap α β]
    exact eval_derivative_rootPoly_ne_zero (injective_rootMap_of_injective_left hα β) i
  have hrow : (derivative (rootPoly α ⊞[n + 1] rootPoly β)).eval (rootMap α β i)
      = (b / ((n : ℝ) + 1)) * (rootPoly α).eval (rootMap α β i) *
        ∑ k, (rootMap α β i - α k)⁻¹ ^ 2 := by
    have h := sum_row_jacobianLeft (simpleRooted_conv_of_injective_left hα β) i
    have h2 : ∀ k, jacobianLeft α β i k =
        ((b / ((n : ℝ) + 1)) * (rootPoly α).eval (rootMap α β i) *
          (rootMap α β i - α k)⁻¹ ^ 2) /
        (derivative (rootPoly α ⊞[n + 1] rootPoly β)).eval (rootMap α β i) := fun k ↦ by
      rw [jacobianLeft_eq_div hα i k, hslope k]
    rw [Finset.sum_congr rfl fun k _ ↦ h2 k, ← Finset.sum_div, ← Finset.mul_sum,
      div_eq_iff hr', one_mul] at h
    exact h.symm
  rw [jacobianLeft_eq_div hα, hslope j, hrow,
    mul_div_mul_left _ _ (mul_ne_zero hc hPx)]

/-! ### The concrete cubic of paper Example 5.4 -/

/-- Paper Example 5.4: the input `α = (-3, 0, 3)` has `P_α = x³ - 9x`. -/
theorem rootPoly_example : rootPoly ![(-3 : ℝ), 0, 3] = X ^ 3 - C 9 * X := by
  rw [rootPoly, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_neg, map_ofNat,
    map_zero, sub_zero]
  ring

/-- Paper Example 5.4: the fixed factor `q = x²(x - 4)` is `P_β` for `β = (0, 0, 4)`. -/
theorem rootPoly_example_factor : rootPoly ![(0 : ℝ), 0, 4] = X ^ 2 * (X - C 4) := by
  rw [rootPoly, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, sub_zero]
  ring

/-- Paper Example 5.4: `T_q f = x³ - 4x² - 9x + 12 = (x - 1)(x² - 3x - 12)`. -/
theorem conv_example :
    rootPoly ![(-3 : ℝ), 0, 3] ⊞[3] rootPoly ![(0 : ℝ), 0, 4]
      = (X - C 1) * (X ^ 2 - C 3 * X - C 12) := by
  have h : frozen 3 ((X : ℝ[X]) ^ 2 * (X - C 4)) (rootPoly ![(-3 : ℝ), 0, 3])
      = rootPoly ![(-3 : ℝ), 0, 3] - (4 / 3 : ℝ) • derivative (rootPoly ![(-3 : ℝ), 0, 3]) := by
    have h2 := frozen_X_pow_mul_X_sub_C (n := 2) (4 : ℝ) (rootPoly ![(-3 : ℝ), 0, 3])
    norm_num at h2
    exact h2
  rw [← rootPoly_example_factor, frozen_apply (natDegree_rootPoly _).le] at h
  have hd : derivative ((X : ℝ[X]) ^ 3 - C 9 * X) = C 3 * X ^ 2 - C 9 := by
    simp only [derivative_sub, derivative_X_pow, derivative_C_mul, derivative_X, mul_one]
    norm_num
  have hsm : (4 / 3 : ℝ) • ((C 3 : ℝ[X]) * X ^ 2 - C 9) = C 4 * X ^ 2 - C 12 := by
    rw [smul_eq_C_mul, mul_sub, ← mul_assoc, ← C_mul, ← C_mul]
    norm_num
  rw [h, rootPoly_example, hd, hsm]
  simp only [map_one, map_ofNat]
  ring

/-- Paper Example 5.4: the output roots are `(3 ± √57)/2` and `1`, so the middle one is `1`. -/
theorem rootMap_example :
    rootMap ![(-3 : ℝ), 0, 3] ![(0 : ℝ), 0, 4]
      = ![(3 - Real.sqrt 57) / 2, 1, (3 + Real.sqrt 57) / 2] := by
  have h57 : Real.sqrt 57 ^ 2 = 57 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < Real.sqrt 57 := by nlinarith [h57, Real.sqrt_nonneg 57]
  have hmono : Monotone ![(3 - Real.sqrt 57) / 2, 1, (3 + Real.sqrt 57) / 2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  rw [rootMap, ← sortedRoots_rootPoly hmono]
  congr 1
  rw [conv_example, rootPoly, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_one]
  have hexp : ((X : ℝ[X]) - C ((3 - Real.sqrt 57) / 2)) * (X - C ((3 + Real.sqrt 57) / 2))
      = X ^ 2 - C ((3 - Real.sqrt 57) / 2 + (3 + Real.sqrt 57) / 2) * X
        + C ((3 - Real.sqrt 57) / 2 * ((3 + Real.sqrt 57) / 2)) := by
    rw [C_add, C_mul]
    ring
  have hprod : ((X : ℝ[X]) - C ((3 - Real.sqrt 57) / 2)) * (X - C ((3 + Real.sqrt 57) / 2))
      = X ^ 2 - C 3 * X - C 12 := by
    rw [hexp, show (3 - Real.sqrt 57) / 2 + (3 + Real.sqrt 57) / 2 = 3 from by ring,
      show (3 - Real.sqrt 57) / 2 * ((3 + Real.sqrt 57) / 2) = -12 from by nlinarith [h57],
      map_neg]
    ring
  rw [mul_comm ((X : ℝ[X]) - C ((3 - Real.sqrt 57) / 2)) (X - 1), mul_assoc]
  rw [show ((X : ℝ[X]) - 1) = X - C 1 from by rw [map_one]]
  rw [hprod]

/-- Paper Example 5.4, the concrete cubic: the row of `E` at the middle output root `γ₂ = 1` is
`(1, 16, 4)/21`. -/
theorem jacobianLeft_example (j : Fin 3) :
    jacobianLeft ![(-3 : ℝ), 0, 3] ![(0 : ℝ), 0, 4] 1 j = ![1 / 21, 16 / 21, 4 / 21] j := by
  have hv2 : (![(-3 : ℝ), 0, 3]) 2 = 3 := rfl
  have hw2 : (![(1 : ℝ) / 21, 16 / 21, 4 / 21]) 2 = 4 / 21 := rfl
  have hinj : Function.Injective ![(-3 : ℝ), 0, 3] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all <;> norm_num at hab
  rw [jacobianLeft_eq_inv_sq_div hinj (b := (4 : ℝ)) (by norm_num) rootPoly_example_factor 1 j,
    rootMap_example]
  fin_cases j <;> rw [Fin.sum_univ_three, hv2] <;> norm_num [hw2]

/-- Paper Example 5.4: `1/14` is the score of the middle output root, so the weighted average
below is exactly the score transport `E s(α) = s(γ)` of `jacobianLeft_mulVec_score` in that
row. -/
theorem score_rootMap_example :
    score (rootMap ![(-3 : ℝ), 0, 3] ![(0 : ℝ), 0, 4]) 1 = 1 / 14 := by
  have h57 : Real.sqrt 57 ^ 2 = 57 := Real.sq_sqrt (by norm_num)
  have h1 : (1 : ℝ) < Real.sqrt 57 := by nlinarith [h57, Real.sqrt_nonneg 57]
  have hv2 : (![(3 - Real.sqrt 57) / 2, (1 : ℝ), (3 + Real.sqrt 57) / 2]) 2
      = (3 + Real.sqrt 57) / 2 := rfl
  have hd0 : (2 : ℝ) - (3 - Real.sqrt 57) ≠ 0 := by intro h; nlinarith
  have hd2 : (2 : ℝ) - (3 + Real.sqrt 57) ≠ 0 := by intro h; nlinarith
  rw [rootMap_example, score_apply, Finset.sum_erase_eq_sub (Finset.mem_univ 1),
    Fin.sum_univ_three, hv2]
  norm_num
  field_simp
  nlinarith [h57]

/-- Paper Example 5.4: those weights average the input score `(-1/2, 0, 1/2)` to `1/14`. -/
theorem score_example :
    ∑ j, (![1 / 21, 16 / 21, 4 / 21] : Fin 3 → ℝ) j * score ![(-3 : ℝ), 0, 3] j = 1 / 14 := by
  have hv2 : (![(-3 : ℝ), 0, 3]) 2 = 3 := rfl
  have hs : score ![(-3 : ℝ), 0, 3] = ![-1 / 2, 0, 1 / 2] := by
    funext i
    rw [score_apply, Finset.sum_erase_eq_sub (Finset.mem_univ i), Fin.sum_univ_three, hv2]
    fin_cases i <;> norm_num
  rw [hs, Fin.sum_univ_three, show (![(1 : ℝ) / 21, 16 / 21, 4 / 21]) 2 = 4 / 21 from rfl,
    show (![(-1 : ℝ) / 2, 0, 1 / 2]) 2 = 1 / 2 from rfl]
  norm_num

end FiniteFree
