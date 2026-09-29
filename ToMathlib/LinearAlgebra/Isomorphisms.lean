module

public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-!
# Comparing the images of two maps out of one module

Destined for `Mathlib/LinearAlgebra/Isomorphisms.lean`, where `LinearMap.quotKerEquivRange` and
`LinearMap.quotKerEquivOfSurjective` already are; the merge costs no import.

If `f : M →ₗ[R] N` is surjective and its kernel is contained in the kernel of `g : M →ₗ[R] P`,
then `g` factors through `f`, and the image of `g` is the quotient of `N` by the image of the
kernel of `g`. This is the form of the first isomorphism theorem needed when two maps out of one
module are compared and only one of them has a manageable target.
-/

namespace LinearMap

variable {R M N P : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module R N] [Module R P]

/-- If `f` is surjective and `ker f ≤ ker g`, the image of `g` is isomorphic to the target of `f`
modulo the image of `ker g`. -/
noncomputable def rangeEquivQuotientMapKer (f : M →ₗ[R] N) (g : M →ₗ[R] P)
    (hf : Function.Surjective f) (h : ker f ≤ ker g) :
    ↥(range g) ≃ₗ[R] (N ⧸ (ker g).map f) := by
  have hsurj : Function.Surjective (((ker g).map f).mkQ ∘ₗ f) :=
    ((ker g).map f).mkQ_surjective.comp hf
  have hker : ker (((ker g).map f).mkQ ∘ₗ f) = ker g := by
    rw [ker_comp, Submodule.ker_mkQ, Submodule.comap_map_eq, sup_eq_left.2 h]
  exact g.quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (quotKerEquivOfSurjective _ hsurj))

end LinearMap
