module

public import Mathlib.FieldTheory.Extension

@[expose] public section

/-!
# Embeddings into a field over which the minimal polynomials split

If every element of a finite extension `L | K` has a minimal polynomial that splits in `F`, then
`F` already contains the image of every `K`-embedding of `L` into a larger field `F'`
(`AlgHom.mem_range_of_splits`), so composing with `F → F'` is a bijection on embeddings
(`AlgHom.bijective_comp_of_splits`). Mathlib has the consequence for their number,
`AlgHom.card_of_splits`; what is missing is the bijection itself, which is what transports a
statement about embeddings into an algebraic closure — the trace as a sum over the embeddings,
say — back to `F`.

Destined for `Mathlib/FieldTheory/Extension.lean`, next to
`IntermediateField.exists_algHom_of_splits_of_aeval`. No new import is needed.
-/

open Polynomial

variable {K L F F' : Type*} [Field K] [Field L] [Field F] [Field F']
variable [Algebra K L] [Algebra K F] [Algebra F F'] [Algebra K F'] [IsScalarTower K F F']
variable [FiniteDimensional K L]

/-- If the minimal polynomial of every element of `L` splits in `F`, then a `K`-embedding of `L`
into a field `F'` over `F` takes its values in the image of `F`: the value at `y` is a root of
the minimal polynomial of `y`, and that polynomial already splits in `F`. -/
theorem AlgHom.mem_range_of_splits
    (hsplit : ∀ x : L, ((minpoly K x).map (algebraMap K F)).Splits) (τ : L →ₐ[K] F') (y : L) :
    τ y ∈ (IsScalarTower.toAlgHom K F F').range := by
  have hy : IsIntegral K y := IsIntegral.of_finite K y
  have hmap : (minpoly K y).map (algebraMap K F')
      = ((minpoly K y).map (algebraMap K F)).map (algebraMap F F') := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hne : (minpoly K y).map (algebraMap K F) ≠ 0 :=
    ((minpoly.monic hy).map (algebraMap K F)).ne_zero
  have h0 : ((minpoly K y).map (algebraMap K F')).IsRoot (τ y) := by
    rw [IsRoot, eval_map, ← aeval_def, aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [hmap] at h0
  have hmem : τ y ∈ (((minpoly K y).map (algebraMap K F)).map (algebraMap F F')).roots :=
    (mem_roots_iff_aeval_eq_zero (by simpa using hne)).2 (by simpa [aeval_def] using h0)
  rw [(hsplit y).roots_map_of_injective (algebraMap F F').injective] at hmem
  obtain ⟨w, _, hw⟩ := Multiset.mem_map.1 hmem
  exact ⟨w, hw⟩

/-- If the minimal polynomial of every element of `L` splits in `F`, then every `K`-embedding of
`L` into a field `F'` over `F` factors uniquely through `F`. -/
theorem AlgHom.bijective_comp_of_splits
    (hsplit : ∀ x : L, ((minpoly K x).map (algebraMap K F)).Splits) :
    Function.Bijective fun σ : L →ₐ[K] F ↦ (IsScalarTower.toAlgHom K F F').comp σ := by
  set ψ : F →ₐ[K] F' := IsScalarTower.toAlgHom K F F' with hψ
  have hψinj : Function.Injective ψ := (algebraMap F F').injective
  have hrange : ∀ (τ : L →ₐ[K] F') (y : L), τ y ∈ ψ.range :=
    AlgHom.mem_range_of_splits hsplit
  refine ⟨fun σ₁ σ₂ h ↦ AlgHom.ext fun y ↦ hψinj (AlgHom.congr_fun h y), fun τ ↦ ?_⟩
  refine ⟨(AlgEquiv.ofInjective ψ hψinj).symm.toAlgHom.comp
    (τ.codRestrict ψ.range (hrange τ)), AlgHom.ext fun y ↦ ?_⟩
  have hz : ∀ z : ψ.range, ψ ((AlgEquiv.ofInjective ψ hψinj).symm z) = (z : F') := by
    intro z
    conv_rhs => rw [← (AlgEquiv.ofInjective ψ hψinj).apply_symm_apply z]
    rfl
  exact hz ⟨τ y, hrange τ y⟩
