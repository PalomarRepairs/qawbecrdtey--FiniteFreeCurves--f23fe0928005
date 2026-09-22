module

public import FiniteFreeCurves.Curve.Stam
public import FiniteFreeCurves.Equality.WeightedScore
public import ToMathlib.Algebra.Module.Torsion.Free

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The weighted Fisher inequality and Corollary 4.2

Book §8.2.1, paper eq. (53) and Corollary 4.2. Applying the weighted score contraction
(paper eq. (38)) to the *scaled* inputs `√a α` and `√b β` with the weights `a`, `b` themselves,
and using that the score is homogeneous of degree `-1`, turns the contraction into the
convexity of the Fisher information along a dilation,

  `Φ(Ω(√a α, √b β)) ≤ a Φ(α) + b Φ(β)`   for `a, b > 0` with `a + b = 1`,

which is the paper's eq. (53). The paper writes the weights as `λ` and `1 - λ`; `λ` is not a
legal Lean identifier (it is `fun`), and the symmetric pair `a + b = 1` is Mathlib's idiom for a
convex combination, so that is what is used here and in `Equality/EntropyConcavity.lean`.

Equality is Proposition 4.1 for the scaled inputs, with the scaling undone by
`isHermiteRoots_smul_iff`: the parameters of `√a α` and `√b β` are `a τ_α` and `b τ_β`, so the
proportionality constraint `(a τ_α)/a = (b τ_β)/b` of Proposition 4.1 reads `τ_α = τ_β`. The two
inputs must therefore be Hermite of the *same* parameter — equivalently, by
`IsHermiteRoots.variance_eq`, of the same variance, which is how the paper states it.

The inequality goes through `sum_sq_jacobian_le` (`Curve/Stam.lean`) and the equality case
additionally through Proposition 4.1; both rest on a determinantal pencil, and since
`records/20260921_131407` (H6) that pencil is the **Hermitian** one, which is proved. So
`#print axioms` reports no `sorryAx` for any of the four, nor for `sum_sq_score_sqrt_smul`.
-/

open Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ} {a b : ℝ}

/-- The squared score norm of a dilated root vector, in the form the weighted inequality needs:
the score is homogeneous of degree `-1`, so `‖s(√a α)‖² = ‖s(α)‖²/a`. -/
theorem sum_sq_score_sqrt_smul (ha : 0 < a) (α : Fin n → ℝ) :
    ∑ i, score (Real.sqrt a • α) i ^ 2 = (∑ i, score α i ^ 2) / a := by
  rw [score_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  rw [inv_pow, Real.sq_sqrt ha.le, inv_mul_eq_div]

/-- The weighted score contraction at the scaled inputs, with the scaling undone: this is
paper eq. (53) before the normalisation by `4/(n(n-1)²)`. -/
theorem sum_sq_score_rootMap_sqrt_smul_le (hα : Function.Injective α)
    (hβ : Function.Injective β) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∑ i, score (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) i ^ 2 ≤
      a * ∑ i, score α i ^ 2 + b * ∑ i, score β i ^ 2 := by
  have h := weighted_score_contraction (hα.const_smul (Real.sqrt_pos.2 ha).ne')
    (hβ.const_smul (Real.sqrt_pos.2 hb).ne') a b
  rw [sum_sq_score_sqrt_smul ha, sum_sq_score_sqrt_smul hb, hab, one_pow, one_mul] at h
  calc ∑ i, score (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) i ^ 2
      ≤ a ^ 2 * ((∑ i, score α i ^ 2) / a) + b ^ 2 * ((∑ i, score β i ^ 2) / b) := h
    _ = a * ∑ i, score α i ^ 2 + b * ∑ i, score β i ^ 2 := by
        field_simp

/-- The same contraction written with `Φ`, which is paper eq. (53): the finite free Fisher
information is convex along a dilation. -/
theorem fisherInfo_rootMap_sqrt_smul_le (hα : Function.Injective α)
    (hβ : Function.Injective β) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    fisherInfo (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) ≤
      a * fisherInfo α + b * fisherInfo β := by
  rw [fisherInfo, mul_fisherInfo_add_mul_fisherInfo]
  exact mul_le_mul_of_nonneg_left (sum_sq_score_rootMap_sqrt_smul_le hα hβ ha hb hab)
    (by positivity)

/-- Paper Corollary 4.2, at the level of squared score norms: equality in the weighted
contraction holds exactly when both inputs are Hermite of the *same* parameter. -/
theorem sum_sq_score_rootMap_sqrt_smul_eq_iff (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∑ i, score (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) i ^ 2 =
        a * ∑ i, score α i ^ 2 + b * ∑ i, score β i ^ 2 ↔
      ∃ τ : ℝ, 0 < τ ∧ IsHermiteRoots α τ ∧ IsHermiteRoots β τ := by
  have hsa : (0 : ℝ) < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.2 hb
  have hiff := weighted_score_eq_iff hn (hα.const_smul hsa.ne') (hβ.const_smul hsb.ne') ha hb
  rw [sum_sq_score_sqrt_smul ha, sum_sq_score_sqrt_smul hb, hab, one_pow, one_mul] at hiff
  rw [show a * ∑ i, score α i ^ 2 + b * ∑ i, score β i ^ 2
      = a ^ 2 * ((∑ i, score α i ^ 2) / a) + b ^ 2 * ((∑ i, score β i ^ 2) / b) by
    field_simp, hiff]
  constructor
  · rintro ⟨τa, τb, hτa, hτb, hHa, hHb, hprop⟩
    rw [isHermiteRoots_smul_iff hsa hτa.le, Real.sq_sqrt ha.le] at hHa
    rw [isHermiteRoots_smul_iff hsb hτb.le, Real.sq_sqrt hb.le] at hHb
    refine ⟨τa / a, by positivity, hHa, ?_⟩
    rwa [show τa / a = τb / b from hprop]
  · rintro ⟨τ, hτ, hHa, hHb⟩
    refine ⟨a * τ, b * τ, by positivity, by positivity, ?_, ?_, ?_⟩
    · rw [isHermiteRoots_smul_iff hsa (by positivity), Real.sq_sqrt ha.le,
        mul_div_cancel_left₀ _ ha.ne']
      exact hHa
    · rw [isHermiteRoots_smul_iff hsb (by positivity), Real.sq_sqrt hb.le,
        mul_div_cancel_left₀ _ hb.ne']
      exact hHb
    · rw [mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne']

/-- Paper Corollary 4.2: equality in the weighted Fisher inequality (53) holds exactly when the
two inputs are translated Hermite polynomials of the same parameter — equivalently, of the same
variance (`IsHermiteRoots.variance_eq`). -/
theorem fisherInfo_rootMap_sqrt_smul_eq_iff (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    fisherInfo (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) =
        a * fisherInfo α + b * fisherInfo β ↔
      ∃ τ : ℝ, 0 < τ ∧ IsHermiteRoots α τ ∧ IsHermiteRoots β τ := by
  rw [← sum_sq_score_rootMap_sqrt_smul_eq_iff hn hα hβ ha hb hab, fisherInfo,
    mul_fisherInfo_add_mul_fisherInfo]
  exact mul_right_inj' (fisherInfo_const_pos hn).ne'

end FiniteFree
