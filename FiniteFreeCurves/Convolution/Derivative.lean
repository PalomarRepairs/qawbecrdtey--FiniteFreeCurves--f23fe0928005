module

public import FiniteFreeCurves.Convolution.Def
public import ToMathlib.Algebra.Polynomial.Derivative

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The derivative formula for `⊞[n]`

Paper eq. (21), book §3.3.3: differentiation commutes with the finite free convolution, up to
the change of degree,

  `∂p ⊞[n] ∂q = (n + 1) · ∂(p ⊞[n+1] q)`

for `p` of degree `≤ n + 1` (no hypothesis on `q` is needed). In the paper's normalization,
with `p̂ = ∂p / (n+1)` and `q̂ = ∂q / (n+1)` the monic derivatives, this reads
`∂(p ⊞[n+1] q) / (n+1) = p̂ ⊞[n] q̂`.

The proof is the differential-operator form `conv_eq_sum_iterate_derivative` on both sides:
`∂p ⊞[n] ∂q = ∑ₖ (n-k)!/n! · (∂q).coeff (n-k) · ∂ᵏ⁺¹p`, and `(∂q).coeff (n-k)` is
`(n+1-k) · q.coeff (n+1-k)`, which is exactly the factor turning `(n-k)!/n!` into
`(n+1) · (n+1-k)!/(n+1)!`.

This is what the Fujie subproject uses to reduce a root of multiplicity `r ≥ 3` of `p ⊞[n] q`
to a root of multiplicity `r - 1` of a convolution in degree `n - 1`.

The second half of the file is the normalized derivative `normDeriv n p = p' / n` and the two
identities that lower the degree of a convolution. Both are stated in degree `n + 1` rather
than with an `n - 1`, so that no truncated subtraction and no hypothesis `1 ≤ n` appears:

* paper eq. (65), `conv_succ`: for `p` of degree `≤ n`, `p ⊞[n+1] q = p ⊞[n] (q' / (n+1))`.
  `Convolution/Symbol.lean` repackages it as `frozen_succ_apply`, the same statement for the
  frozen operator, which is why the operator itself is not defined here;
* `X_mul_conv`: `(X p) ⊞[n+1] q = X (p ⊞[n+1] q) + p ⊞[n] (q - X q'/(n+1))`, from Leibniz's
  rule `∂ᵏ⁺¹(X p) = X ∂ᵏ⁺¹p + (k+1) ∂ᵏp` (`Polynomial.iterate_derivative_X_mul_succ`,
  `ToMathlib/Algebra/Polynomial/Derivative.lean`). This is the identity behind the permutation
  formula of `Convolution/Permutation.lean`.

`normDeriv_conv` is the derivative formula above written in the paper's normalization.
-/

open Polynomial Finset

namespace FiniteFree

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- Paper eq. (21): `∂p ⊞[n] ∂q = (n + 1) · ∂(p ⊞[n+1] q)` for `p` of degree `≤ n + 1`. -/
theorem derivative_conv {p : K[X]} (hp : p.natDegree ≤ n + 1) (q : K[X]) :
    derivative p ⊞[n] derivative q = ((n : K) + 1) • derivative (p ⊞[n + 1] q) := by
  have hp' : (derivative p).natDegree ≤ n := (natDegree_derivative_le p).trans (by lia)
  rw [conv_eq_sum_iterate_derivative hp', conv_eq_sum_iterate_derivative hp, derivative_sum,
    Finset.sum_range_succ _ (n + 1), smul_add]
  have hlast : derivative ((((n + 1 - (n + 1)).factorial : K) / (n + 1).factorial *
      q.coeff (n + 1 - (n + 1))) • derivative^[n + 1] p) = 0 := by
    rw [derivative_smul, ← Function.iterate_succ_apply' derivative,
      iterate_derivative_eq_zero (by lia), smul_zero]
  rw [hlast, smul_zero, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [derivative_smul, ← Function.iterate_succ_apply' derivative, smul_smul]
  congr 1
  rw [show n + 1 - k = n - k + 1 by lia, coeff_derivative, Nat.factorial_succ (n - k),
    Nat.factorial_succ n]
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h2 : ((n - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (n - k).factorial_ne_zero
  have h3 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h4 : ((n - k : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast (n - k).succ_ne_zero
  push_cast
  field_simp

/-- Differentiating `p ⊞[n] q` in the left argument only: `∂(p ⊞[n] q) = ∂p ⊞[n] q` for `p` of
degree `≤ n`. (The operator `T_q` of `conv_eq_sum_iterate_derivative` has constant
coefficients.) -/
theorem derivative_conv_left {p : K[X]} (hp : p.natDegree ≤ n) (q : K[X]) :
    derivative (p ⊞[n] q) = derivative p ⊞[n] q := by
  have hp' : (derivative p).natDegree ≤ n := (natDegree_derivative_le p).trans (by lia)
  rw [conv_eq_sum_iterate_derivative hp, conv_eq_sum_iterate_derivative hp', derivative_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [derivative_smul, derivative_iterate_derivative]

/-! ### The normalized derivative and lowering the degree: paper eq. (65) -/

/-- The normalized derivative `p ↦ p' / n`; monic of degree `n - 1` when `p` is monic of
degree `n`. -/
noncomputable def normDeriv (n : ℕ) (p : K[X]) : K[X] := (n : K)⁻¹ • derivative p

omit [CharZero K] in
/-- The coefficients of the normalized derivative. -/
theorem coeff_normDeriv (n : ℕ) (p : K[X]) (m : ℕ) :
    (normDeriv n p).coeff m = (n : K)⁻¹ * (p.coeff (m + 1) * (m + 1)) := by
  rw [normDeriv, coeff_smul, coeff_derivative, smul_eq_mul]

/-- Paper eq. (65): on a polynomial of degree `≤ n`, convolution of degree `n + 1` with `q` is
convolution of degree `n` with the normalized derivative `q' / (n + 1)`. -/
theorem conv_succ {p : K[X]} (hp : p.natDegree ≤ n) (q : K[X]) :
    p ⊞[n + 1] q = p ⊞[n] normDeriv (n + 1) q := by
  rw [conv_eq_sum_iterate_derivative (hp.trans n.le_succ), conv_eq_sum_iterate_derivative hp,
    sum_range_succ _ (n + 1), iterate_derivative_eq_zero (by lia), smul_zero, add_zero]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  congr 1
  simp_rw [coeff_normDeriv, show n + 1 - k = n - k + 1 by lia, Nat.factorial_succ]
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h2 : ((n - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have h3 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have h4 : ((n - k : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast (n - k).succ_ne_zero
  push_cast
  field_simp

/-- The coefficients of `q - X · q' / (n + 1)`, the polynomial that appears when a factor `X`
is moved across `⊞[n + 1]`. -/
theorem coeff_sub_X_mul_normDeriv (q : K[X]) {m : ℕ} (hm : m ≤ n + 1) :
    (q - X * normDeriv (n + 1) q).coeff m = ((n + 1 - m : ℕ) : K) / (n + 1) * q.coeff m := by
  have h3 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rcases m with _ | m
  · rw [coeff_sub, coeff_X_mul_zero, sub_zero, Nat.sub_zero]
    push_cast
    field_simp
  · rw [coeff_sub, coeff_X_mul, coeff_normDeriv, Nat.cast_sub hm]
    push_cast
    field_simp

/-- Moving a factor `X` across `⊞[n + 1]`: for `p` of degree `≤ n`,
`(X p) ⊞[n+1] q = X (p ⊞[n+1] q) + p ⊞[n] (q - X q'/(n+1))`. This is the identity behind the
permutation formula (`Convolution/Permutation.lean`). -/
theorem X_mul_conv {p : K[X]} (hp : p.natDegree ≤ n) (q : K[X]) :
    (X * p) ⊞[n + 1] q = X * (p ⊞[n + 1] q) + p ⊞[n] (q - X * normDeriv (n + 1) q) := by
  have hXp : (X * p).natDegree ≤ n + 1 :=
    natDegree_mul_le.trans (by have := natDegree_X_le (R := K); lia)
  rw [conv_eq_sum_iterate_derivative hXp, conv_eq_sum_iterate_derivative (hp.trans n.le_succ),
    conv_eq_sum_iterate_derivative hp, sum_range_succ', sum_range_succ' _ (n + 1),
    mul_add, mul_sum, Function.iterate_zero_apply, Function.iterate_zero_apply,
    mul_smul_comm, add_right_comm, ← sum_add_distrib]
  simp only [Nat.succ_eq_add_one]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  rw [iterate_derivative_X_mul_succ, smul_add, mul_smul_comm, ← Nat.cast_smul_eq_nsmul K,
    smul_smul]
  congr 2
  rw [coeff_sub_X_mul_normDeriv q (by lia), show n + 1 - (k + 1) = n - k by lia,
    show n + 1 - (n - k) = k + 1 by lia, n.factorial_succ]
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h3 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp

/-- The derivative formula in the paper's normalization: the normalized derivative of
`p ⊞[n+1] q` is the convolution of degree `n` of the normalized derivatives. -/
theorem normDeriv_conv {p : K[X]} (hp : p.natDegree ≤ n + 1) (q : K[X]) :
    normDeriv (n + 1) (p ⊞[n + 1] q) = normDeriv (n + 1) p ⊞[n] normDeriv (n + 1) q := by
  have h3 : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  simp only [normDeriv, conv_smul_left, conv_smul_right, derivative_conv hp, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ h3, mul_one]

end FiniteFree
