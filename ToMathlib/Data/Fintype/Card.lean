module

public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Counting the indices of a fintype

Destined for `Mathlib/Data/Fintype/Card.lean`, which is where `Finset.card_le_univ` lives and
which already imports `Mathlib/Data/Finset/Card.lean` for `Finset.card_union_add_card_inter`
and `Finset.card_filter_add_card_filter_not`, so neither merge needs a new import.

Mathlib has the exact count `#(s ∪ t) + #(s ∩ t) = #s + #t` and the bound `#s ≤ Fintype.card α`
separately. Their combination is the form an incidence count wants: two sets that overlap
little cannot both be large. It is used in `FiniteFreeCurves/Curve/Collision.lean` with
`#(s ∩ t) ≤ 1`.

The name spells `Fintype.card α` out as `fintypeCard`, Mathlib's atom for it when another
`card` occurs in the same name (`Set.fintypeCard_eq_ncard`): three of the four cardinalities
here are `Finset.card`. The neighbour `Finset.card_le_univ` can afford to write `univ` for the
same quantity because it names only one other.

`Fintype.card_filter_eq_add_card_filter_ne` is `Finset.card_filter_add_card_filter_not` over
the whole fintype, in the `≠` shape a support count wants: the indices where a family takes a
given value and the indices where it does not exhaust the index type. It is what splits the
support of a velocity of the split locus in
`FiniteFreeCurves/Geometry/Arrangement.lean`.
-/

open Finset in
/-- Two finsets of a fintype are large only if they overlap: `#s + #t` exceeds the size of the
ambient type by at most `#(s ∩ t)`. -/
theorem Finset.card_add_card_le_fintypeCard_add_card_inter {α : Type*} [Fintype α] [DecidableEq α]
    (s t : Finset α) : #s + #t ≤ Fintype.card α + #(s ∩ t) := by
  rw [← Finset.card_union_add_card_inter]
  exact Nat.add_le_add_right (Finset.card_le_univ _) _

open Finset in
/-- The indices at which a family takes a given value and those at which it does not exhaust
the index type. -/
theorem Fintype.card_filter_eq_add_card_filter_ne {ι α : Type*} [Fintype ι] [DecidableEq α]
    (f : ι → α) (d : α) : #{i | f i = d} + #{i | f i ≠ d} = Fintype.card ι := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι)) (p := fun i ↦ f i = d)
  rwa [Finset.card_univ] at h
