module

public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

@[expose] public section

/-!
# A proper quotient of a domain has smaller Krull dimension

Destined for `Mathlib/RingTheory/KrullDimension/NonZeroDivisors.lean`, just after
`ringKrullDim_quotient_succ_le_of_nonZeroDivisor`, from which it is immediate. The merge costs
nothing: `Ideal.Quotient.factor` and `Ideal.span_singleton_le_iff_mem` are already reached
transitively by that file.

`ringKrullDim_quotient_succ_le_of_ne_bot`: over a domain, `dim (R ⧸ I) + 1 ≤ dim R` for every
nonzero ideal `I`. Mathlib has the case `I = (r)` with `r` a non-zero-divisor; a general nonzero
`I` contains such an `r`, and `R ⧸ I` is a quotient of `R ⧸ (r)`. Geometrically: a proper closed
subscheme of an integral scheme has strictly smaller dimension.
-/

open scoped nonZeroDivisors

/-- Over a domain, passing to the quotient by a nonzero ideal drops the Krull dimension by at
least one. -/
theorem ringKrullDim_quotient_succ_le_of_ne_bot {R : Type*} [CommRing R] [IsDomain R]
    {I : Ideal R} (hI : I ≠ ⊥) : ringKrullDim (R ⧸ I) + 1 ≤ ringKrullDim R := by
  obtain ⟨r, hrI, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hle : Ideal.span {r} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 hrI
  have hsurj : Function.Surjective (Ideal.Quotient.factor hle) := fun x ↦ by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ y, rfl⟩
  refine le_trans (add_le_add_left
    (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle) hsurj) 1) ?_
  exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hr0)
