module

public import Mathlib.RingTheory.LaurentSeries
public import ToMathlib.Analysis.Polynomial.Order
public import ToMathlib.RingTheory.HahnSeries.Lex

@[expose] public section

/-!
# Nonnegative real Laurent series

The field `ℝ⸨X⸩` is ordered by the lexicographic order of `Mathlib/RingTheory/HahnSeries/Lex.lean`
— a series is positive when its lowest nonzero coefficient is — which is the ordering in which
`x` is a positive infinitesimal.

* `LaurentSeries.nonneg_toLex_ofPowerSeries` is the transfer of positivity from the real points
  to that ordering: a power series that is approximated to every order by real polynomials
  nonnegative at every real point is nonnegative in `ℝ⸨X⸩`. Only finitely many coefficients are
  visible below any given exponent, so a single approximation decides the sign.
* `LaurentSeries.nonneg_coeff_zero_of_nonneg_toLex` reads the sign back off at `x = 0`: a
  nonnegative power series has a nonnegative constant coefficient, because that coefficient is
  either zero or the lowest one. It needs no order structure beyond a partial order on the
  coefficients.

Destined for a new file `Mathlib/RingTheory/LaurentSeries/Positivity.lean`. Beside the Laurent
series it needs `Mathlib/RingTheory/HahnSeries/Lex.lean`, for the ordering, and
`Mathlib/Analysis/Polynomial/Order.lean`, for the sign of a real polynomial near `0`; neither
imports the other, so there is no cycle.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace LaurentSeries

/-- A power series that is approximated to every order by real polynomials that are nonnegative
at every real point is nonnegative for the lexicographic order on `ℝ⸨X⸩`. -/
theorem nonneg_toLex_ofPowerSeries {q : ℝ⟦X⟧}
    (h : ∀ M : ℕ, ∃ p : ℝ[X], (∀ a : ℝ, 0 ≤ p.eval a) ∧ PowerSeries.X ^ M ∣ q - (p : ℝ⟦X⟧)) :
    0 ≤ toLex (HahnSeries.ofPowerSeries ℤ ℝ q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  classical
  -- The lowest exponent at which `q` is nonzero.
  have hex : ∃ n, PowerSeries.coeff n q ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hq (PowerSeries.ext fun n ↦ by rw [hc n, map_zero])
  set k := Nat.find hex with hkdef
  have hk : PowerSeries.coeff k q ≠ 0 := Nat.find_spec hex
  have hlt : ∀ j < k, PowerSeries.coeff j q = 0 := fun j hj ↦ not_not.1 (Nat.find_min hex hj)
  -- An approximation to order `k + 1` has the same coefficients up to `k`.
  obtain ⟨p, hp, hdvd⟩ := h (k + 1)
  have hcoeff : ∀ j ≤ k, p.coeff j = PowerSeries.coeff j q := by
    intro j hj
    have hj' := PowerSeries.X_pow_dvd_iff.1 hdvd j (by lia)
    rw [map_sub, sub_eq_zero, Polynomial.coeff_coe] at hj'
    exact hj'.symm
  have hpk : 0 < PowerSeries.coeff k q := by
    refine lt_of_le_of_ne ?_ (Ne.symm hk)
    rw [← hcoeff k le_rfl]
    exact p.coeff_nonneg_of_forall_eval_nonneg hp fun j hj ↦ by rw [hcoeff j hj.le, hlt j hj]
  refine le_of_lt (HahnSeries.zero_lt_toLex_iff.2 ⟨(k : ℤ), fun n hn ↦ ?_, ?_⟩)
  · rw [PowerSeries.coeff_coe]
    split_ifs with h0
    · rfl
    · refine hlt n.natAbs ?_
      have : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (not_lt.1 h0)
      exact_mod_cast this ▸ hn
  · rw [PowerSeries.coeff_coe, ite_eq_right (by lia : ¬ ((k : ℤ) < 0))]
    simpa using hpk

/-- A power series nonnegative in `R⸨X⸩` for the lexicographic order has a nonnegative constant
coefficient: that coefficient either vanishes or is the lowest one, which is the one whose sign
the order reads. -/
theorem nonneg_coeff_zero_of_nonneg_toLex {R : Type*} [Semiring R] [PartialOrder R] {q : R⟦X⟧}
    (hq : 0 ≤ toLex (HahnSeries.ofPowerSeries ℤ R q)) : 0 ≤ PowerSeries.coeff 0 q := by
  have hcoe : (HahnSeries.ofPowerSeries ℤ R q).coeff 0 = PowerSeries.coeff 0 q := by
    rw [PowerSeries.coeff_coe, ite_eq_right (lt_irrefl 0)]
    norm_num
  rcases hq.lt_or_eq with hlt | heq
  · obtain ⟨i, hbelow, hpos⟩ := HahnSeries.zero_lt_toLex_iff.1 hlt
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · rw [PowerSeries.coeff_coe, ite_eq_left hi] at hpos
      exact absurd hpos (lt_irrefl 0)
    · exact hcoe ▸ hpos.le
    · exact hcoe ▸ (hbelow 0 hi).ge
  · rw [← toLex_zero, toLex_inj] at heq
    rw [← hcoe, ← heq]
    simp

end LaurentSeries
