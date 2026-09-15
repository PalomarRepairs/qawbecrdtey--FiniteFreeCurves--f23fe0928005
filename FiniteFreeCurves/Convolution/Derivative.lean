module

public import FiniteFreeCurves.Convolution.Def

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The derivative formula for `⊞[n]`

Paper eq. (21), book §3.3.2: differentiation commutes with the finite free convolution, up to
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
  rw [derivative_smul, ← Function.iterate_succ_apply' derivative, Function.iterate_succ_apply]

end FiniteFree
