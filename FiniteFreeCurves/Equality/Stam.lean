module

public import FiniteFreeCurves.Curve.Stam
public import FiniteFreeCurves.Equality.WeightedScore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Theorem 1.5, Stam part: equality in the finite free Stam inequality

Paper Theorem 1.5 (book, ch. 13). The Stam inequality `1/Φ(α) + 1/Φ(β) ≤ 1/Φ(Ω(α,β))` (`stam`,
`Curve/Stam.lean`) was obtained from the weighted score contraction (paper eq. (38)) by
optimising the weights, `a = ‖s(α)‖⁻²` and `b = ‖s(β)‖⁻²`. At those weights the inequality
*is* the contraction — `a² ‖s(α)‖² = a` and `b² ‖s(β)‖² = b`, so eq. (38) reads
`(a+b)² ‖s(γ)‖² ≤ a + b`, which after cancelling the positive factor `a + b` is
`(a+b) ≤ ‖s(γ)‖⁻²` — and the two equalities are therefore equivalent
(`inv_add_inv_eq_iff`, stated in `Curve/Stam.lean` next to the `≤` form that the inequality
itself uses). Proposition 4.1 then identifies the equality case.

The proportionality constraint `τ_α/a = τ_β/b` of Proposition 4.1 imposes nothing at these
particular weights: a Hermite root vector of parameter `τ` has `‖s‖² = n(n-1)/(4τ)`
(`IsHermiteRoots.sum_sq_score_eq`), so `a = 4τ_α/(n(n-1))` and `τ_α/a = n(n-1)/4`, the same
number on both sides. That is why the Stam equality allows the two Hermite scales to be chosen
independently, while the weighted Fisher equality of Corollary 4.2 forces them to agree.
-/

open Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ}

/-- Paper Theorem 1.5, Stam part: equality in the finite free Stam inequality holds exactly
when both inputs are translated Hermite polynomials, of arbitrary positive scales. -/
theorem stam_eq_iff (hn : 2 ≤ n) (hα : Function.Injective α) (hβ : Function.Injective β) :
    invFisher (rootMap α β) = invFisher α + invFisher β ↔
      ∃ τa τb : ℝ, 0 < τa ∧ 0 < τb ∧ IsHermiteRoots α τa ∧ IsHermiteRoots β τb := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hγ : Function.Injective (rootMap α β) := injective_rootMap_of_injective_left hα β
  have hIα := sum_sq_score_pos hα hn
  have hIβ := sum_sq_score_pos hβ hn
  have hIγ := sum_sq_score_pos hγ hn
  have hK : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) ^ 2 / 4 := by
    have : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 := by positivity
    positivity
  have hstam : (invFisher (rootMap α β) = invFisher α + invFisher β) ↔
      (∑ i, score (rootMap α β) i ^ 2)⁻¹
        = (∑ i, score α i ^ 2)⁻¹ + (∑ i, score β i ^ 2)⁻¹ := by
    rw [invFisher_of_injective_eq_mul_inv hγ, invFisher_of_injective_eq_mul_inv hα,
      invFisher_of_injective_eq_mul_inv hβ, ← mul_add]
    exact mul_right_inj' hK.ne'
  rw [hstam, ← inv_add_inv_eq_iff hIα hIβ hIγ,
    weighted_score_eq_iff hn hα hβ (inv_pos.2 hIα) (inv_pos.2 hIβ)]
  constructor
  · rintro ⟨τa, τb, h1, h2, h3, h4, -⟩
    exact ⟨τa, τb, h1, h2, h3, h4⟩
  · rintro ⟨τa, τb, h1, h2, h3, h4⟩
    have e1 := h1.ne'
    have e2 := h2.ne'
    refine ⟨τa, τb, h1, h2, h3, h4, ?_⟩
    rw [h3.sum_sq_score_eq hα, h4.sum_sq_score_eq hβ]
    field_simp

end FiniteFree
