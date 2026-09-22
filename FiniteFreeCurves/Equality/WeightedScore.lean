module

public import FiniteFreeCurves.Curve.SingularDirection
public import FiniteFreeCurves.Equality.Hermite

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Proposition 4.1: equality in the weighted score contraction

Book §8.1.1, paper Proposition 4.1 and equations (50)–(52). The weighted score contraction
(paper eq. (38), `weighted_score_contraction` in `Curve/Stam.lean`) is the Jacobian contraction
applied to the separately centered velocity `w = a s(α) ⊕ b s(β)`, so equality in it is norm
preservation by `J` — and Corollary 1.3 (`sum_sq_jacobian_eq_iff`,
`Curve/SingularDirection.lean`) says exactly when that happens: when `w` is a multiple of the
radial direction `α° ⊕ β°`. The content of this file is the translation of that geometric
answer into the analytic one:

  `a s(α) = ρ α°` and `b s(β) = ρ β°`  ⟺  `α`, `β` are Hermite root vectors with
  `τ_α / a = τ_β / b`.

Both directions go through `Equality/Hermite.lean`. Forwards, pairing the first equation with
`α°` and using the radial pairing `⟨α°, s(α)⟩ = C(n,2)` of paper eq. (51) gives
`a C(n,2) = ρ ‖α°‖²`, so `ρ > 0`; then `s(α) = (ρ/a) α°` is a radial score, and
`isHermiteRoots_of_score_eq_smul` — the Hermite differential equation — makes `α` a Hermite
root vector of parameter `a/(2ρ)`. Backwards, `IsHermiteRoots.score_eq_smul` produces the two
radial scores and the constraint `τ_α/a = τ_β/b` says that the two constants `a/(2τ_α)` and
`b/(2τ_β)` agree, which is what makes `w` radial.

The determinantal representation enters the *equality* statements of chapter 8 only here, and
only through the forward direction of `sum_sq_jacobian_eq_iff`; it enters the chapter's
*inequalities* separately, through `sum_sq_jacobian_le` (`Curve/Stam.lean`, used in
`Equality/WeightedFisher.lean`). Both now go through the **Hermitian** pencil, which is proved,
so since `records/20260921_131407` (H6) `#print axioms` reports no `sorryAx` for
`weighted_score_eq_iff`, for anything derived from it, or for
`pos_of_smul_score_eq_smul_balance`.
-/

open Polynomial Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ}

/-- The two coordinates of the radial condition of paper eq. (50), pushed through the radial
pairing of paper eq. (51): if `a s(α) = ρ α°` with `a > 0` and `α` simple of degree at least
two, then `ρ > 0`. -/
theorem pos_of_smul_score_eq_smul_balance {a ρ : ℝ} (ha : 0 < a) (hn : 2 ≤ n)
    (hα : Function.Injective α) (h : a • score α = ρ • Fintype.balance α) : 0 < ρ := by
  have hC : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hS : 0 < ∑ i, Fintype.balance α i ^ 2 := sum_sq_balance_pos hα hn
  have key : a * (n.choose 2 : ℝ) = ρ * ∑ i, Fintype.balance α i ^ 2 := by
    calc a * (n.choose 2 : ℝ)
        = ∑ i, Fintype.balance α i * (a • score α) i := by
          rw [← inner_balance_score hα, mul_sum]
          exact sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = ∑ i, Fintype.balance α i * (ρ • Fintype.balance α) i := by rw [h]
      _ = ρ * ∑ i, Fintype.balance α i ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  nlinarith

/-- Paper Proposition 4.1: equality in the weighted score contraction (paper eq. (38)) holds
exactly when both inputs are translated Hermite polynomials whose heat parameters are
proportional to the weights. -/
theorem weighted_score_eq_iff (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) ^ 2 * ∑ i, score (rootMap α β) i ^ 2 =
        a ^ 2 * ∑ i, score α i ^ 2 + b ^ 2 * ∑ i, score β i ^ 2 ↔
      ∃ τa τb : ℝ, 0 < τa ∧ 0 < τb ∧ IsHermiteRoots α τa ∧ IsHermiteRoots β τb ∧
        τa / a = τb / b := by
  have hiff := sum_sq_jacobian_eq_iff hα hβ (score_mem_separatelyCentered a b α β)
  rw [jacobian_score hα hβ a b] at hiff
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum] at hiff
  rw [hiff]
  constructor
  · rintro ⟨ρ, hρ⟩
    have hu : a • score α = ρ • Fintype.balance α := congrArg Prod.fst hρ
    have hv : b • score β = ρ • Fintype.balance β := congrArg Prod.snd hρ
    have hρpos : 0 < ρ := pos_of_smul_score_eq_smul_balance ha hn hα hu
    have hsa : score α = (ρ / a) • Fintype.balance α := by
      funext i
      have h0 := congrFun hu i
      simp only [Pi.smul_apply, smul_eq_mul] at h0 ⊢
      field_simp
      linarith
    have hsb : score β = (ρ / b) • Fintype.balance β := by
      funext i
      have h0 := congrFun hv i
      simp only [Pi.smul_apply, smul_eq_mul] at h0 ⊢
      field_simp
      linarith
    have hea : (2 * (ρ / a))⁻¹ = a / (2 * ρ) := by field_simp
    have heb : (2 * (ρ / b))⁻¹ = b / (2 * ρ) := by field_simp
    refine ⟨a / (2 * ρ), b / (2 * ρ), by positivity, by positivity, ?_, ?_, ?_⟩
    · rw [← hea]
      exact isHermiteRoots_of_score_eq_smul hα (by positivity) hsa
    · rw [← heb]
      exact isHermiteRoots_of_score_eq_smul hβ (by positivity) hsb
    · field_simp
  · rintro ⟨τa, τb, hτa, hτb, hHa, hHb, hab⟩
    have hcommon : a / (2 * τa) = b / (2 * τb) := by
      field_simp at hab ⊢
      linarith
    have h1 : a • score α = (a / (2 * τa)) • Fintype.balance α := by
      rw [hHa.score_eq_smul hα, smul_smul, ← div_eq_mul_inv]
    have h2 : b • score β = (a / (2 * τa)) • Fintype.balance β := by
      rw [hHb.score_eq_smul hβ, smul_smul, ← div_eq_mul_inv, hcommon]
    exact ⟨a / (2 * τa), by rw [h1, h2]; simp⟩

end FiniteFree
