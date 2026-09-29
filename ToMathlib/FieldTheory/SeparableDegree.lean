module

public import Mathlib.FieldTheory.SeparableDegree

@[expose] public section

/-!
# Separability over the top intermediate field

Destined for `Mathlib/FieldTheory/SeparableDegree.lean`, next to
`IntermediateField.isSeparable_top`, which is the statement with `⊤` on the other side. The
merge costs nothing.

`E` is separable over `(⊤ : IntermediateField F E)`, because the two are isomorphic. Without
this instance a statement about an extension `E / ↥L` has to be rewritten along `L = ⊤` by hand
before instance search can see that the extension is trivial.
-/

namespace IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- A field is separable over the top intermediate field, the two being isomorphic. -/
instance isSeparable_top_left : Algebra.IsSeparable (↥(⊤ : IntermediateField F E)) E :=
  Algebra.IsSeparable.of_equiv_equiv (topEquiv (F := F) (E := E)).symm.toRingEquiv
    (RingEquiv.refl E) (by ext x; rfl)

end IntermediateField
