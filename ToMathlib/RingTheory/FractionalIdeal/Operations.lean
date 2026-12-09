module

public import Mathlib.RingTheory.FractionalIdeal.Operations

@[expose] public section

/-!
# Fractional ideals under a ring isomorphism

`FractionalIdeal.ringEquivOfRingEquiv K L σ : FractionalIdeal R⁰ K ≃+* FractionalIdeal S⁰ L` is
Mathlib's transport of fractional ideals along a ring isomorphism `σ : R ≃+* S` of the base
rings. This file adds the three facts its use needs: what its elements are, what it does to an
integral ideal, and that an involution of the base transports to an involution.

* `FractionalIdeal.mem_ringEquivOfRingEquiv`: membership, phrased through the induced isomorphism
  `IsFractionRing.ringEquivOfRingEquiv σ : K ≃+* L` of the fraction fields rather than through
  the semilinear equivalence the definition is built from.
* `FractionalIdeal.ringEquivOfRingEquiv_coeIdeal`: on an integral ideal it is `Ideal.map σ`.
* `FractionalIdeal.ringEquivOfRingEquiv_involutive`: `σ ∘ σ = id` transports to the fractional
  ideals.

Destined for `Mathlib/RingTheory/FractionalIdeal/Operations.lean`, the file that defines
`ringEquivOfRingEquiv`, so the merge costs no import.
-/

open scoped nonZeroDivisors

namespace FractionalIdeal

variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
variable (F F' : Type*) [CommRing F] [CommRing F'] [Algebra A F] [Algebra B F']
  [IsFractionRing A F] [IsFractionRing B F']

-- as in `Mathlib/RingTheory/FractionalIdeal/Operations.lean`, to apply a semilinear equivalence
local instance (σ : A ≃+* B) : RingHomInvPair (σ : A →+* B) σ.symm :=
  RingHomInvPair.of_ringEquiv σ

set_option backward.isDefEq.respectTransparency.types false in
-- without this, `simp` unfolds `IsFractionRing.ringEquivOfRingEquiv` to `IsLocalization.map` on
-- one side of the `↔` only and cannot close the goal; on merging, the two sides should be
-- matched by hand instead, since Mathlib does not use this backward-compatibility option
/-- The elements of `σ(I)` are the images under `σ` of the elements of `I`, where `σ` also
denotes the induced isomorphism of the fraction fields. -/
theorem mem_ringEquivOfRingEquiv {σ : A ≃+* B} {I : FractionalIdeal A⁰ F} {x : F'} :
    x ∈ ringEquivOfRingEquiv F F' σ I ↔
      ∃ y ∈ I, IsFractionRing.ringEquivOfRingEquiv σ y = x := by
  have h : (↑(ringEquivOfRingEquiv F F' σ I) : Submodule B F')
      = Submodule.map (IsFractionRing.semilinearEquivOfRingEquiv F F' σ).toLinearMap ↑I :=
    ringEquivOfRingEquiv_apply_val F F' σ I
  rw [← mem_coeToSubmodule, h, Submodule.mem_map]
  simp [IsFractionRing.semilinearEquivOfRingEquiv_apply]

/-- On an integral ideal, transport along `σ` is `Ideal.map σ`. -/
@[simp]
theorem ringEquivOfRingEquiv_coeIdeal (σ : A ≃+* B) (J : Ideal A) :
    ringEquivOfRingEquiv F F' σ (J : FractionalIdeal A⁰ F)
      = (J.map (σ : A →+* B) : FractionalIdeal B⁰ F') := by
  refine FractionalIdeal.ext fun x ↦ ?_
  rw [mem_ringEquivOfRingEquiv, mem_coeIdeal]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_coeIdeal _).1 hy
    exact ⟨σ a, Ideal.mem_map_of_mem _ ha,
      (IsFractionRing.ringEquivOfRingEquiv_algebraMap σ a).symm⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ σ.surjective).1 hb
    exact ⟨algebraMap A F a, (mem_coeIdeal _).2 ⟨a, ha, rfl⟩,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap σ a⟩

/-- A ring involution of the base transports to an involution of the fractional ideals. -/
theorem ringEquivOfRingEquiv_involutive {σ : A ≃+* A} (hσ : Function.Involutive σ) :
    Function.Involutive (ringEquivOfRingEquiv F F σ) := fun I ↦ by
  rw [← ringEquivOfRingEquiv_trans_apply (K := F) (L := F) F σ σ I,
    show σ.trans σ = RingEquiv.refl A from RingEquiv.ext hσ, ringEquivOfRingEquiv_refl,
    RingEquiv.refl_apply]

end FractionalIdeal
