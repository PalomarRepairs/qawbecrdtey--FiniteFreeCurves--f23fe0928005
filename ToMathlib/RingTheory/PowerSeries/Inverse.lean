module

public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-!
# Membership in the maximal ideal of `k⟦X⟧`

Destined for `Mathlib/RingTheory/PowerSeries/Inverse.lean`, next to
`PowerSeries.ker_coeff_eq_max_ideal`, of which this is the elementwise form. No new import is
needed.

Reducing a power series modulo the maximal ideal is taking its constant coefficient; the
Weierstrass and Hensel theorems are stated in terms of the maximal ideal and everything
computable is stated in terms of coefficients, so the translation is used constantly.
-/

namespace PowerSeries

/-- A power series over a field lies in the maximal ideal of `k⟦X⟧` exactly when its constant
coefficient vanishes. -/
theorem mem_maximalIdeal_iff {k : Type*} [Field k] {φ : k⟦X⟧} :
    φ ∈ IsLocalRing.maximalIdeal k⟦X⟧ ↔ constantCoeff φ = 0 := by
  rw [← ker_coeff_eq_max_ideal]
  rfl

end PowerSeries
