module

public import Mathlib.RingTheory.HahnSeries.Lex

@[expose] public section

/-!
# Positivity of a Hahn series, read off its coefficients

Destined for `Mathlib/RingTheory/HahnSeries/Lex.lean`, next to `HahnSeries.lt_iff`, of which it
is the case `a = 0`. No new import is needed.

Mathlib states positivity for the lexicographic order through the leading coefficient
(`HahnSeries.leadingCoeff_pos_iff`); `HahnSeries.zero_lt_toLex_iff` is the form to use when a
witness for the exponent is already at hand.
-/

namespace HahnSeries

variable {Γ R : Type*} [LinearOrder Γ] [Zero R] [PartialOrder R]

/-- A Hahn series is positive for the lexicographic order exactly when one of its coefficients is
positive and all the coefficients below that one vanish. -/
theorem zero_lt_toLex_iff {x : HahnSeries Γ R} :
    0 < toLex x ↔ ∃ i, (∀ j < i, x.coeff j = 0) ∧ 0 < x.coeff i := by
  rw [lt_iff]
  simp [eq_comm]

end HahnSeries
