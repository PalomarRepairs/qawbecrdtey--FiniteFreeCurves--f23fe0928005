module

public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

/-!
# Nondegeneracy is preserved by composition with an automorphism

Destined for `Mathlib/LinearAlgebra/BilinearForm/Properties.lean`, next to
`LinearMap.BilinForm.Nondegenerate.congr`. The merge costs nothing.

* `LinearMap.BilinForm.Nondegenerate.compLeft`, `compRight`: if `B` is nondegenerate and `e` is
  a linear automorphism, then `B ∘ (e × id)` and `B ∘ (id × e)` are nondegenerate.
-/

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {B : BilinForm R M}

/-- Precomposing a nondegenerate form with an automorphism on the left keeps it nondegenerate. -/
theorem Nondegenerate.compLeft (hB : B.Nondegenerate) (e : M ≃ₗ[R] M) :
    (B.compLeft e).Nondegenerate :=
  ⟨fun x hx ↦ e.injective <| (hB.1 _ hx).trans e.map_zero.symm,
    fun y hy ↦ hB.2 y fun x ↦ by simpa using hy (e.symm x)⟩

/-- Precomposing a nondegenerate form with an automorphism on the right keeps it nondegenerate. -/
theorem Nondegenerate.compRight (hB : B.Nondegenerate) (e : M ≃ₗ[R] M) :
    (B.compRight e).Nondegenerate :=
  ⟨fun x hx ↦ hB.1 x fun y ↦ by simpa using hx (e.symm y),
    fun y hy ↦ e.injective <| (hB.2 _ hy).trans e.map_zero.symm⟩

end LinearMap.BilinForm
