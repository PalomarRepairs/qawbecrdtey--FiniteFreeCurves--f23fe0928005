module

public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Inserting an element into an initial segment of `Fin k`

Destined for `Mathlib/Logic/Equiv/Fin/Basic.lean`, next to `finSumFinEquiv`. No new import is
needed.
-/

namespace Equiv

variable {k : ℕ} {J : Type*}

/-- Inserting an element into an initial segment: the first `r` elements of `Fin k` keep their
place, `j₀ : J` is moved to position `r`, and the remaining `k - r` elements of `Fin k` join the
complement `{j // j ≠ j₀}`. This is the reindexing of one step of Djoković's reduction
(`LinearMap.BilinForm.exists_basis_isDominant_or_apply_self_eq_zero`). -/
def finSumInsert [DecidableEq J] (r : ℕ) (hr : r ≤ k) (j₀ : J) :
    Fin (r + 1) ⊕ ({i : Fin k // r ≤ i.val} ⊕ {j : J // j ≠ j₀}) ≃ Fin k ⊕ J where
  toFun := Sum.elim (Fin.lastCases (Sum.inr j₀) fun i ↦ Sum.inl (Fin.castLE hr i))
    (Sum.elim (fun i ↦ Sum.inl i.1) fun j ↦ Sum.inr j.1)
  invFun := Sum.elim
    (fun i ↦ if h : i.val < r then Sum.inl (Fin.castSucc ⟨i, h⟩) else Sum.inr (Sum.inl ⟨i, by lia⟩))
    fun j ↦ if h : j = j₀ then Sum.inl (Fin.last r) else Sum.inr (Sum.inr ⟨j, h⟩)
  left_inv := by
    rintro (i | ⟨i, hi⟩ | ⟨j, hj⟩)
    · induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [Fin.ext_iff]
    · simp [not_lt.2 hi]
    · simp [hj]
  right_inv := by
    rintro (i | j)
    · by_cases h : i.val < r
      · simp only [Sum.elim_inl, dite_eq_left h, Fin.lastCases_castSucc]
        rfl
      · simp [h]
    · by_cases h : j = j₀
      · subst h
        simp
      · simp [h]

/-- `finSumInsert` sends the last element of `Fin (r + 1)` to `j₀`. -/
@[simp]
theorem finSumInsert_inl_last [DecidableEq J] (r : ℕ) (hr : r ≤ k) (j₀ : J) :
    finSumInsert r hr j₀ (Sum.inl (Fin.last r)) = Sum.inr j₀ := by
  simp [finSumInsert]

/-- `finSumInsert` keeps the first `r` elements of `Fin k` in place. -/
@[simp]
theorem finSumInsert_inl_castSucc [DecidableEq J] (r : ℕ) (hr : r ≤ k) (j₀ : J) (i : Fin r) :
    finSumInsert r hr j₀ (Sum.inl (Fin.castSucc i)) = Sum.inl (Fin.castLE hr i) := by
  simp [finSumInsert]

end Equiv
