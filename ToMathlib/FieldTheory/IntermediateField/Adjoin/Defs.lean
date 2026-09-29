module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

@[expose] public section

/-!
# A simple extension is unchanged by inverting its generator

Destined for `Mathlib/FieldTheory/IntermediateField/Adjoin/Defs.lean`, next to
`IntermediateField.adjoin_simple_le_iff`, from which it is immediate. The merge costs nothing.
-/

namespace IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Adjoining an element and adjoining its inverse give the same intermediate field. This holds
for `x = 0` as well, both sides being `F⟮0⟯`. -/
@[simp]
theorem adjoin_simple_inv (x : E) : F⟮x⁻¹⟯ = F⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self F x)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self F x⁻¹)))

end IntermediateField
