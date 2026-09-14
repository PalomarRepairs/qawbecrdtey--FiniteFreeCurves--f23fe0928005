module

public import FiniteFreeCurves.Convolution.Def
public import Mathlib.Algebra.Polynomial.Taylor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Covariance of `⊞[n]` under translation

The most basic form of translation covariance (book §3.3.1): convolution with the point mass
`(X - a)ⁿ` is translation by `a`,

  `(X - C a) ^ n ⊞[n] q = taylor (-a) q`,

for every `q` of degree `≤ n`. It follows from the differential-operator form
`conv_eq_sum_iterate_derivative`: the coefficients of `(X - a)ⁿ` turn the operator into
`∑ₖ (-a)ᵏ/k! · ∂ᵏ`, the Taylor expansion. This is the identity from which the covariance
statements for root vectors follow once associativity is available. (The Walsh subproject
does *not* use it: the corresponding diagonal restriction there is
`Walsh.pair_X_sub_C_pow`, proved directly from `Polynomial.coeff_X_add_C_pow`, and nothing
under `Walsh/` imports this module.)

The remaining covariance and additivity statements planned for this file (book, Milestones
"Covariance of `⊞`" and "Additivity of mean and variance") are not yet formalized.
-/

open Polynomial Finset
open scoped BigOperators

namespace FiniteFree

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

open Nat in
/-- Convolution with the point mass `(X - a)ⁿ` is translation by `a`. -/
theorem pow_X_sub_C_conv (a : K) {q : K[X]} (hq : q.natDegree ≤ n) :
    (X - C a) ^ n ⊞[n] q = taylor (-a) q := by
  rw [conv_comm, conv_eq_sum_iterate_derivative hq]
  ext m
  rw [finsetSum_coeff, taylor_coeff,
    eval_eq_sum_range' (n := n + 1) ((natDegree_hasseDeriv_le q m).trans_lt (by lia))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h1 : ((m + k).factorial : K) = (m.factorial : K) * (m + k).descFactorial k := by
    rw [← cast_mul, ← factorial_mul_descFactorial (le_add_left k m), Nat.add_sub_cancel]
  have h2 : ((k + m).choose m : K) * k.factorial * m.factorial = (m + k).factorial := by
    rw [← cast_mul, ← cast_mul, add_choose_mul_factorial_mul_factorial, add_comm]
  have h4 : (n.factorial : K) ≠ 0 := cast_ne_zero.2 n.factorial_ne_zero
  have h5 : (m.factorial : K) ≠ 0 := cast_ne_zero.2 m.factorial_ne_zero
  have h6 : (k.factorial : K) ≠ 0 := cast_ne_zero.2 k.factorial_ne_zero
  have h7 : ((n - k).factorial : K) ≠ 0 := cast_ne_zero.2 (n - k).factorial_ne_zero
  have hd : ((m + k).descFactorial k : K) = (m + k).factorial / m.factorial := by
    rw [eq_div_iff h5, h1]
    ring
  have hc1 : ((k + m).choose m : K) = (m + k).factorial / (k.factorial * m.factorial) := by
    rw [eq_div_iff (mul_ne_zero h6 h5), ← h2]
    ring
  have hc2 : (n.choose k : K) = n.factorial / (k.factorial * (n - k).factorial) :=
    Nat.cast_choose K (show k ≤ n by lia)
  rw [coeff_smul, coeff_iterate_derivative, hasseDeriv_coeff, sub_eq_add_neg, ← C_neg,
    coeff_X_add_C_pow, Nat.sub_sub_self (by lia), choose_symm (by lia), smul_eq_mul,
    nsmul_eq_mul, hd, hc1, hc2, add_comm k m]
  field_simp

/-- Evaluated form: `((X - a)ⁿ ⊞[n] q)(x) = q(x - a)`. -/
theorem eval_pow_X_sub_C_conv (a : K) {q : K[X]} (hq : q.natDegree ≤ n) (x : K) :
    ((X - C a) ^ n ⊞[n] q).eval x = q.eval (x - a) := by
  rw [pow_X_sub_C_conv a hq, taylor_eval, sub_eq_add_neg]

end FiniteFree
