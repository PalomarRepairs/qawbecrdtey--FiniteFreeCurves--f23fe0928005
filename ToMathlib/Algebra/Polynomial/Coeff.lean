module

public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-!
# Coefficients of a product

Destined for `Mathlib/Algebra/Polynomial/Coeff.lean`, whose `Polynomial.coeff_mul` this is the
only consequence of that the project needs and Mathlib does not state.

It was written inside `FiniteFreeCurves/Convolution/Symbol.lean`, where the symbol of a product is
compared with a product of symbols degree by degree, and moved here in
`records/20260917_053415`.
-/

open Finset

namespace Polynomial

/-- Two products agree in degree `k` as soon as the factors agree in all degrees `≤ k`. -/
theorem coeff_mul_eq_of_coeff_eq {R : Type*} [Semiring R] {a a' b b' : R[X]} {k : ℕ}
    (ha : ∀ i ≤ k, a.coeff i = a'.coeff i) (hb : ∀ j ≤ k, b.coeff j = b'.coeff j) :
    (a * b).coeff k = (a' * b').coeff k := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun _ h ↦ ?_
  rw [mem_antidiagonal] at h
  rw [ha _ (by lia), hb _ (by lia)]

end Polynomial
