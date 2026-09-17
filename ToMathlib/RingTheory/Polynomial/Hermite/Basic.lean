module

public import Mathlib.RingTheory.Polynomial.Hermite.Basic

@[expose] public section

/-!
# The Appell property and the differential equation of the Hermite polynomials

Two facts about Mathlib's probabilists' Hermite polynomials `Polynomial.hermite n : ℤ[X]`,
defined by the recursion `Heₙ₊₁ = X Heₙ - Heₙ'`, that are not in Mathlib at the pinned
version and belong in `Mathlib/RingTheory/Polynomial/Hermite/Basic.lean`, next to
`hermite_succ` (no new import would be needed):

* the Appell property `Heₙ₊₁' = (n + 1) Heₙ` (`derivative_hermite_succ`), by induction from
  the recursion;
* the Hermite differential equation `Heₙ'' - X Heₙ' + n Heₙ = 0` (`hermite_ode`), which is the
  recursion for `Heₙ₊₁` with `Heₙ₊₁' = (n + 1) Heₙ` substituted.

The project uses both through `FiniteFreeCurves/Score/Hermite.lean`, where the second one
identifies `Heₙ` with the heat polynomial `H_{n,1}`.
-/

namespace Polynomial

/-- The Appell property of the Hermite polynomials: `Heₙ₊₁' = (n + 1) Heₙ`. -/
theorem derivative_hermite_succ (n : ℕ) : derivative (hermite (n + 1)) = (n + 1) • hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih, map_nsmul,
      hermite_succ n]
    simp only [nsmul_eq_mul]
    push_cast
    ring

/-- The Hermite differential equation `Heₙ'' - X Heₙ' + n Heₙ = 0`. -/
theorem hermite_ode (n : ℕ) :
    derivative (derivative (hermite n)) - X * derivative (hermite n) + n • hermite n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_hermite_succ, map_nsmul, hermite_succ]
    simp only [nsmul_eq_mul]
    push_cast
    ring

end Polynomial
