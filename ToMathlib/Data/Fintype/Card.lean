module

public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Two finsets in a fintype, counted through their intersection

Destined for `Mathlib/Data/Fintype/Card.lean`, which is where `Finset.card_le_univ` lives and
which already imports `Mathlib/Data/Finset/Card.lean` for `Finset.card_union_add_card_inter`, so
the merge needs no new import.

Mathlib has the exact count `#(s ∪ t) + #(s ∩ t) = #s + #t` and the bound `#s ≤ Fintype.card α`
separately. Their combination is the form an incidence count wants: two sets that overlap
little cannot both be large. It is used in `FiniteFreeCurves/Curve/Collision.lean` with
`#(s ∩ t) ≤ 1`.

The name spells `Fintype.card α` out as `fintypeCard`, Mathlib's atom for it when another
`card` occurs in the same name (`Set.fintypeCard_eq_ncard`): three of the four cardinalities
here are `Finset.card`. The neighbour `Finset.card_le_univ` can afford to write `univ` for the
same quantity because it names only one other.
-/

open Finset in
/-- Two finsets of a fintype are large only if they overlap: `#s + #t` exceeds the size of the
ambient type by at most `#(s ∩ t)`. -/
theorem Finset.card_add_card_le_fintypeCard_add_card_inter {α : Type*} [Fintype α] [DecidableEq α]
    (s t : Finset α) : #s + #t ≤ Fintype.card α + #(s ∩ t) := by
  rw [← Finset.card_union_add_card_inter]
  exact Nat.add_le_add_right (Finset.card_le_univ _) _
