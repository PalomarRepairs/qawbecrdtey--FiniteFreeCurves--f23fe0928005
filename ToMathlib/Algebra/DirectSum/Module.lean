module

public import Mathlib.Algebra.DirectSum.Module

@[expose] public section

/-!
# The internal grading cut out by an independent family of submodules

Destined for `Mathlib/Algebra/DirectSum/Module.lean`, beside
`DirectSum.isInternal_biSup_submodule_of_iSupIndep`, whose proof this one follows; being an
addition to that file the merge costs nothing.

Mathlib's lemma indexes the family by a *subset* `s` of the index type and produces a
decomposition of `⨆ i ∈ s, A i` indexed by `↥s`. A `GradedRing` wants the index type itself, so
what is needed is the case `s = Set.univ`, with the supremum replaced by any submodule equal to
it — the ring whose grading is being exhibited is rarely presented as a literal `⨆`. That is
`DirectSum.isInternal_comap_subtype_of_iSupIndep`.
-/

namespace DirectSum

variable {ι R M : Type*} [DecidableEq ι] [Ring R] [AddCommGroup M] [Module R M]

/-- **An independent family of submodules decomposes the submodule it spans.** -/
theorem isInternal_comap_subtype_of_iSupIndep {A : ι → Submodule R M} (h : iSupIndep A)
    {p : Submodule R M} (hp : ⨆ i, A i = p) :
    IsInternal fun i ↦ (A i).comap p.subtype := by
  subst hp
  have hle : ∀ i, A i ≤ ⨆ j, A j := le_iSup A
  refine (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨fun i ↦ ?_, ?_⟩
  · refine Submodule.disjoint_def.2 fun x hxi hxsup ↦ ?_
    have hsub : (⨆ (j) (_ : j ≠ i), (A j).comap (⨆ n, A n).subtype)
        ≤ (⨆ (j) (_ : j ≠ i), A j).comap (⨆ n, A n).subtype :=
      iSup₂_le fun j hj ↦ Submodule.comap_mono (le_iSup₂ (f := fun j (_ : j ≠ i) ↦ A j) j hj)
    exact Subtype.ext (Submodule.disjoint_def.1 (h i) _ hxi (hsub hxsup))
  · refine Submodule.map_injective_of_injective (Submodule.subtype_injective _) ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    exact iSup_congr fun i ↦ by rw [Submodule.map_comap_subtype, inf_of_le_right (hle i)]

end DirectSum
