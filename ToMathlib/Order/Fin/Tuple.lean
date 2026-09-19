module

public import Mathlib.Order.Fin.Tuple

@[expose] public section

/-!
# Monotonicity of `Fin.snoc`

Destined for `Mathlib/Order/Fin/Tuple.lean`, next to the order lemmas on `Fin.cons` and
`Fin.snoc` there. No new import is needed.
-/

/-- Appending to a monotone tuple an element above all of its entries gives a monotone tuple. -/
theorem Fin.monotone_snoc {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α} {a : α}
    (hf : Monotone f) (ha : ∀ i, f i ≤ a) : Monotone (Fin.snoc f a : Fin (n + 1) → α) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.last_le_iff.1 hij]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa using ha i
    | cast j => simpa using hf (Fin.castSucc_le_castSucc_iff.1 hij)

