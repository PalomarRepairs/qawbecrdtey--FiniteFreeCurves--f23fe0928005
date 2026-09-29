module

public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-!
# Transport of algebraic closedness

Destined for `Mathlib/FieldTheory/IsAlgClosed/Basic.lean`; the merge costs no import.

* `IsAlgClosed.of_ringEquiv'`: Mathlib's `IsAlgClosed.of_ringEquiv` with its universe restriction
  removed — that lemma takes `k' : Type u` in the universe of `k`, and the merge is to generalize
  it in place. A polynomial over `k'` splits because its image over `k` does and a splitting
  transports back along the isomorphism.
* `IntermediateField.isAlgClosed_bot`: the copy `⊥` of an algebraically closed `k` inside an
  extension is algebraically closed. It is what lets a statement proved for a field and an
  extension of one universe be applied to a base field of another universe: the copy of `k`
  inside `F` lives in the universe of `F`.
-/

/-- Algebraic closedness transports along a ring isomorphism, in any universes: Mathlib's
`IsAlgClosed.of_ringEquiv` without its universe restriction. -/
theorem IsAlgClosed.of_ringEquiv' {k k' : Type*} [Field k] [Field k'] [IsAlgClosed k]
    (e : k ≃+* k') : IsAlgClosed k' :=
  ⟨fun p ↦ by
    have h := (IsAlgClosed.splits (p.map (e.symm : k' →+* k))).map (e : k →+* k')
    rwa [Polynomial.map_map, RingEquiv.comp_symm, Polynomial.map_id] at h⟩

/-- The copy of an algebraically closed field inside an extension is algebraically closed. -/
instance IntermediateField.isAlgClosed_bot {k F : Type*} [Field k] [Field F] [Algebra k F]
    [IsAlgClosed k] : IsAlgClosed ↥(⊥ : IntermediateField k F) :=
  IsAlgClosed.of_ringEquiv' (IntermediateField.botEquiv k F).symm.toRingEquiv
