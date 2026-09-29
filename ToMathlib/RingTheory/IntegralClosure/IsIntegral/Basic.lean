module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

@[expose] public section

/-!
# Integrality over a larger base

Destined for `Mathlib/RingTheory/IntegralClosure/IsIntegral/Basic.lean`, just after
`IsIntegral.map_of_comp_eq`, from which it is immediate. The merge costs nothing.

* `IsIntegral.of_algebraMap_comp_eq`: if the `R`-algebra structure on `A` factors through `S`,
  an element of `A` integral over `R` is integral over `S`. This is `IsIntegral.tower_top`
  without the `IsScalarTower` instance, which is what one wants when the factorisation is
  through a subring built inside the proof.
* `IsIntegral.mono`: the special case of two subalgebras, one contained in the other.
-/

namespace IsIntegral

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra R A] [Algebra S A]

/-- If the `R`-algebra structure on `A` factors through `S` via `φ`, then an element of `A`
integral over `R` is integral over `S`. -/
theorem of_algebraMap_comp_eq (φ : R →+* S) (hφ : (algebraMap S A).comp φ = algebraMap R A)
    {x : A} (hx : IsIntegral R x) : IsIntegral S x :=
  hx.map_of_comp_eq φ (RingHom.id A) (by simpa using hφ)

/-- Integrality is monotone in the base subalgebra. -/
theorem mono {B : Type*} [CommRing B] [Algebra R B] {P Q : Subalgebra R B} (h : P ≤ Q) {x : B}
    (hx : IsIntegral P x) : IsIntegral Q x :=
  hx.of_algebraMap_comp_eq (Subalgebra.inclusion h) rfl

end IsIntegral
