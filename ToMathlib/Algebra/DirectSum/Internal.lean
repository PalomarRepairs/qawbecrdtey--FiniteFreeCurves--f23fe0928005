module

public import Mathlib.Algebra.DirectSum.Internal

@[expose] public section

/-!
# The base ring, the degree-zero part and the graded ring form a tower

Destined for `Mathlib/Algebra/DirectSum/Internal.lean`, at the end of its
`SetLike.GradeZero` section; being an addition to that file the merge costs nothing.

That file gives `A 0` its ring structure, makes it an `S`-subalgebra of `R` and makes `R` an
`A 0`-algebra, but does not record that the three fit together — which is what a statement
about `Proj 𝒜` over `Spec (𝒜 0)` needs, `Algebra.FiniteType (𝒜 0) R` being deduced from
`Algebra.FiniteType S R` through the tower.
-/

namespace SetLike.GradeZero

variable {ι S R : Type*} [CommSemiring S] [CommSemiring R] [Algebra S R] [AddMonoid ι]
variable (A : ι → Submodule S R) [SetLike.GradedMonoid A]

instance isScalarTower : IsScalarTower S (A 0) R :=
  IsScalarTower.of_algebraMap_eq fun s ↦ (SetLike.GradeZero.coe_algebraMap A s).symm

end SetLike.GradeZero
