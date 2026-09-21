module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-!
# A sum of squares is positive unless every term vanishes

Destined for `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`, which already imports
`Mathlib/Algebra/Order/BigOperators/Group/Finset.lean`, the home of `Finset.sum_pos'`; the
merge would cost no new import.

`Finset.sum_pos'` says that a sum of nonnegative terms is positive as soon as one of them is,
and over an ordered ring the squares supply the nonnegativity: `∑ᵢ f i ^ 2` is positive exactly
when `f ≠ 0`. This is the shape in which the positivity of a squared Euclidean norm is used
throughout `FiniteFreeCurves/` — for the score (`sum_sq_score_pos`, `Score/Def.lean`) and for
the centered root vector (`sum_sq_balance_pos`, `Polynomial/Statistics.lean`), which had the
same two-line proof until it was extracted here.
-/

open Finset

/-- A sum of squares over a `Fintype` is positive unless the summand vanishes identically. -/
theorem Fintype.sum_sq_pos_of_ne_zero {ι R : Type*} [Fintype ι] [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {f : ι → R} (hf : f ≠ 0) : 0 < ∑ i, f i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
  exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, mem_univ i, sq_pos_iff.2 hi⟩
