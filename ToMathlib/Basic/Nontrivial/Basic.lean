module

public import Mathlib.Basic.Nontrivial.Basic

@[expose] public section

/-!
# The elements other than a given one form a nonempty subtype

Destined for `Mathlib/Basic/Nontrivial/Basic.lean`, the home of the other `Subtype`-and-
`Nontrivial` statement, `Subtype.nontrivial_iff_exists_ne`. The whole proof is `exists_ne`,
which lives one file lower, in `Mathlib/Basic/Nontrivial/Defs.lean`; `Basic.lean` imports it
directly, so the merge costs no new import either way, and the `Subtype` company is what
settles the file.

Mathlib records that a nontrivial type has, for every `y`, an element different from `y`
(`exists_ne`), but not the instance that says so. The instance is what lets a supremum be taken
over `{x : α // x ≠ y}`: `ciSup_le` and `exists_lt_of_lt_ciSup` both need `Nonempty` on the
index type. `FiniteFreeCurves/Geometry/EntropyCriterion.lean` takes such a supremum over the
nonzero parameters `{p : ℝ × ℝ // p ≠ 0}` of the real projective line.
-/

/-- In a nontrivial type the elements different from a given one form a nonempty subtype. -/
instance Subtype.instNonemptyNe {α : Type*} [Nontrivial α] (y : α) : Nonempty {x : α // x ≠ y} :=
  let ⟨x, hx⟩ := exists_ne y
  ⟨⟨x, hx⟩⟩
