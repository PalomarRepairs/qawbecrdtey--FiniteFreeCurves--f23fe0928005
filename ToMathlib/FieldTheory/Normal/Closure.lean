module

public import Mathlib.FieldTheory.Normal.Closure

@[expose] public section

/-!
# Splitting of every minimal polynomial from that of a primitive element

A field `F` over which the minimal polynomial of a primitive element of `L | K` splits contains a
splitting field of that polynomial, hence the normal closure of `L | K`, hence a copy of `L`; so
the minimal polynomial of *every* element of `L` splits in `F`
(`splits_map_minpoly_of_adjoin_simple_eq_top`). This is what turns the hypothesis a user has —
one polynomial splits — into the hypothesis the embedding lemmas want.

Destined for `Mathlib/FieldTheory/Normal/Closure.lean`. No new import is needed.
-/

open Polynomial IntermediateField

/-- If `L = K(θ)` and the minimal polynomial of `θ` splits in `F`, then the minimal polynomial of
every element of `L` splits in `F`. -/
theorem splits_map_minpoly_of_adjoin_simple_eq_top {K L F : Type*} [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra K F] {θ : L} (hθi : IsIntegral K θ) (hθ : K⟮θ⟯ = ⊤)
    (hsplit : ((minpoly K θ).map (algebraMap K F)).Splits) (x : L) :
    ((minpoly K x).map (algebraMap K F)).Splits := by
  set E : IntermediateField K F := adjoin K ((minpoly K θ).rootSet F) with hE
  have hsf : Polynomial.IsSplittingField K E (minpoly K θ) := adjoin_rootSet_isSplittingField hsplit
  have hnormal : Normal K E := Normal.of_isSplittingField (minpoly K θ)
  have hsplitE : ((minpoly K θ).map (algebraMap K E)).Splits :=
    Polynomial.IsSplittingField.splits _ _
  obtain ⟨σ⟩ : Nonempty (L →ₐ[K] E) :=
    nonempty_algHom_of_adjoin_splits (S := {θ}) (fun s hs ↦ by
      rw [Set.mem_singleton_iff] at hs; subst hs; exact ⟨hθi, hsplitE⟩) (by simpa using hθ)
  have hsplitx := hnormal.splits (σ x)
  rw [minpoly.algHom_eq σ σ.injective x] at hsplitx
  have := hsplitx.map (algebraMap E F)
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
