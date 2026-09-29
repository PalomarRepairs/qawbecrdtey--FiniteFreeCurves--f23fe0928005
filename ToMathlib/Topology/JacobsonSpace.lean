module

public import Mathlib.Topology.JacobsonSpace

@[expose] public section

/-!
# A set of closed points cut out on an open cover by closed sets

Destined for `Mathlib/Topology/JacobsonSpace.lean`, where `closedPoints` is defined; the proof uses
only the closure operator, so the merge costs no import.

* `closure_inter_closedPoints_eq_self`: if a set `W` of closed points is, on each member of an
  open family reaching every closed point, the set of closed points of a closed set, then the
  closed points of the closure of `W` are exactly `W`. This is how a locus described chart by chart
  — closed on each chart of an affine cover, in terms of the closed points there — is shown to be
  the set of closed points of a closed subset of the whole space.
-/

variable {X : Type*} [TopologicalSpace X]

/-- **A set of closed points cut out on an open cover by closed sets is the set of closed points
of its closure.** The open family need only reach the closed points. -/
theorem closure_inter_closedPoints_eq_self {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcov : closedPoints X ⊆ ⋃ i, U i) {W : Set X} (hW : W ⊆ closedPoints X)
    (hZ : ∀ i, ∃ Z : Set X, IsClosed Z ∧ Z ∩ U i ∩ closedPoints X = W ∩ U i) :
    closure W ∩ closedPoints X = W := by
  refine subset_antisymm (fun x ⟨hx, hxc⟩ ↦ ?_) fun x hx ↦ ⟨subset_closure hx, hW hx⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov hxc)
  obtain ⟨Z, hZc, hZW⟩ := hZ i
  have hsub : U i ∩ W ⊆ Z := fun y ⟨hyU, hyW⟩ ↦ ((Set.ext_iff.1 hZW y).2 ⟨hyW, hyU⟩).1.1
  have hxZ : x ∈ Z := closure_minimal hsub hZc ((hU i).inter_closure ⟨hi, hx⟩)
  exact ((Set.ext_iff.1 hZW x).1 ⟨⟨hxZ, hi⟩, hxc⟩).1
