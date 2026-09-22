module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import ToMathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import ToMathlib.RingTheory.FractionalIdeal.Operations

@[expose] public section

/-!
# The order of a fractional ideal at a prime: rigidity and transport

`FractionalIdeal.count F v I` is the exponent of the height-one prime `v` in the factorization of
a fractional ideal `I`. Mathlib proves that `I = ∏ᶠ v, v ^ count F v I`; this file records the two
consequences that turn `count` into a usable coordinate system.

* `FractionalIdeal.eq_of_forall_count_eq`: the orders determine the ideal — two nonzero
  fractional ideals with the same order at every prime are equal.
* `FractionalIdeal.count_ringEquivOfRingEquiv`: the orders of `σ(I)` are those of `I`, permuted
  by `σ`. No hypothesis on `I`: both sides vanish at `I = 0`.

Destined for `Mathlib/RingTheory/DedekindDomain/Factorization.lean`, which already reaches
`Mathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean` and
`Mathlib/RingTheory/FractionalIdeal/Operations.lean`, the destinations of the two `ToMathlib`
files imported here, so the merge costs no import.
-/

open scoped nonZeroDivisors
open IsDedekindDomain

namespace FractionalIdeal

variable {A B : Type*} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
variable (F F' : Type*) [Field F] [Field F'] [Algebra A F] [Algebra B F']
  [IsFractionRing A F] [IsFractionRing B F']

/-- Two nonzero fractional ideals with the same order at every height-one prime are equal. -/
theorem eq_of_forall_count_eq {I J : FractionalIdeal A⁰ F} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : ∀ v : HeightOneSpectrum A, count F v I = count F v J) : I = J := by
  rw [← finprod_heightOneSpectrum_factorization' F hI,
    ← finprod_heightOneSpectrum_factorization' F hJ]
  exact finprod_congr fun v ↦ by rw [h v]

/-- Transporting a fractional ideal along a ring isomorphism permutes its orders: `σ(I)` has at
`w` the order that `I` has at `σ⁻¹(w)`. -/
theorem count_ringEquivOfRingEquiv (σ : A ≃+* B) (w : HeightOneSpectrum B)
    (I : FractionalIdeal A⁰ F) :
    count F' w (ringEquivOfRingEquiv F F' σ I) = count F (w.map σ.symm) I := by
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero, count_zero, count_zero]
  have hfin : ∀ᶠ u : HeightOneSpectrum B in Filter.cofinite, count F (u.map σ.symm) I = 0 := by
    rw [Filter.eventually_cofinite]
    exact Set.Finite.preimage (HeightOneSpectrum.map_injective σ.symm).injOn
      (Filter.eventually_cofinite.1 (finite_factors I))
  have key : ringEquivOfRingEquiv F F' σ I = ∏ᶠ u : HeightOneSpectrum B,
      ((u.asIdeal : FractionalIdeal B⁰ F') ^ count F (u.map σ.symm) I) := by
    conv_lhs => rw [← finprod_heightOneSpectrum_factorization' F hI]
    rw [MulEquivClass.map_finprod, ← finprod_comp_equiv (HeightOneSpectrum.mapEquiv σ)]
    refine finprod_congr fun v ↦ ?_
    rw [map_zpow₀, ringEquivOfRingEquiv_coeIdeal]
    simp only [HeightOneSpectrum.mapEquiv_apply, HeightOneSpectrum.map_asIdeal,
      HeightOneSpectrum.map_symm_map]
  rw [key, count_finprod F' w _ hfin]

end FractionalIdeal
