module

public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.Module.Projective

@[expose] public section

/-!
# Transitivity of projectivity

Destined for `Mathlib/Algebra/Module/Projective.lean`, which already reaches
`Mathlib/Algebra/DirectSum/Finsupp.lean` (through `Mathlib/LinearAlgebra/TensorProduct/Basis.lean`),
so the merge costs no import. Mathlib has `Module.Finite.trans` and `Module.Flat.trans` but no
`Module.Projective.trans`.

* `Module.Projective.trans`: a projective module over a projective algebra is projective over the
  base. A projective `A`-module is a direct summand of a free `A`-module `M →₀ A`, which is a
  direct sum of copies of the projective `R`-module `A`.
-/

/-- **A projective module over a projective algebra is projective over the base.** -/
theorem Module.Projective.trans (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Projective R A]
    [Module.Projective A M] : Module.Projective R M := by
  classical
  obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective A M›
  have : Module.Projective R (M →₀ A) := .of_equiv (finsuppLEquivDirectSum R A M).symm
  refine Module.Projective.of_split (s.restrictScalars R)
    ((Finsupp.linearCombination A id).restrictScalars R) (LinearMap.ext fun x ↦ ?_)
  exact LinearMap.congr_fun hs x
