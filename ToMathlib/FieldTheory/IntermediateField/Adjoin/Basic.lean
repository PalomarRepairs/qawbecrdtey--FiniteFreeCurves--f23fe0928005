module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

/-!
# Extending a ring homomorphism to a simple extension

Destined for `Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean`, next to
`IntermediateField.adjoinRootEquivAdjoin`, from which it is proved. No new import is needed.

Mathlib extends a field homomorphism along an algebraic extension when the target is
algebraically closed, or when it is a splitting field; what is missing is the elementary case
where a root of the image of one minimal polynomial is given by hand, which is what
`AdjoinRoot.lift` provides for `AdjoinRoot` itself.
-/

open Polynomial IntermediateField

/-- A ring homomorphism `g` out of `F` extends to a simple extension `F⟮α⟯ = L` once a root `y`
of the image of the minimal polynomial of `α` is given, and the extension sends `α` to `y`. -/
theorem exists_ringHom_of_isRoot {F L M : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Field M] {α : L} (hα : F⟮α⟯ = ⊤) (g : F →+* M) {y : M}
    (hy : ((minpoly F α).map g).IsRoot y) :
    ∃ ψ : L →+* M, (∀ z : F, ψ (algebraMap F L z) = g z) ∧ ψ α = y := by
  have hint : IsIntegral F α := IsIntegral.of_finite _ _
  have hy₂ : (minpoly F α).eval₂ g y = 0 := by rw [← Polynomial.eval_map]; exact hy
  set σ : L ≃ₐ[F] AdjoinRoot (minpoly F α) :=
    ((equivOfEq hα).trans topEquiv).symm.trans (adjoinRootEquivAdjoin F hint).symm with hσ
  refine ⟨(AdjoinRoot.lift g y hy₂).comp σ.toAlgHom.toRingHom, fun z ↦ ?_, ?_⟩
  · change AdjoinRoot.lift g y hy₂ (σ (algebraMap F L z)) = _
    rw [σ.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  · have hgen : σ α = AdjoinRoot.root (minpoly F α) := by
      rw [hσ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.symm_apply_eq,
        adjoinRootEquivAdjoin_apply_root]
      rfl
    change AdjoinRoot.lift g y hy₂ (σ α) = _
    rw [hgen, AdjoinRoot.lift_root]
