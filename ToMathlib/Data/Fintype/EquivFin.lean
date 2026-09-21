module

public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# A non-constant family forces two indices

Destined for `Mathlib/Data/Fintype/EquivFin.lean`, the home of
`Fintype.card_le_one_iff_subsingleton`, which is what the proof uses; the merge would cost no new
import.

A family `v : ι → M` indexed by a fintype with at most one element is constant, provided `M` is
nonempty (for an empty `ι` the constant has to come from somewhere). Contrapositively, a family
that is *not* constant forces `2 ≤ Fintype.card ι`. In `FiniteFreeCurves/Contraction/` this is
what makes the hypothesis "`β` is not a point mass" of paper Theorem 5.1 already imply `2 ≤ n`,
so that no statement of that chapter needs a hypothesis on the degree.
-/

/-- A family indexed by a fintype with at most one element is constant when the target is
nonempty; contrapositively, a non-constant family forces `2 ≤ Fintype.card ι`. -/
theorem Fintype.two_le_card_of_not_const {ι M : Type*} [Fintype ι] [Nonempty M] {v : ι → M}
    (h : ¬ ∃ b : M, v = fun _ ↦ b) : 2 ≤ Fintype.card ι := by
  by_contra hcard
  have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 (by lia)
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact h ⟨Classical.arbitrary M, funext fun i ↦ (hι.false i).elim⟩
  · exact h ⟨v i, funext fun k ↦ by rw [Subsingleton.elim k i]⟩
