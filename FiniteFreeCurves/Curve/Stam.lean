module

public import FiniteFreeCurves.Curve.Defect
public import FiniteFreeCurves.Score.Information
public import FiniteFreeCurves.Score.Transport

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Corollary 3.2: a matrix proof of the finite free Stam inequality

Book chapter 6 §2, paper Corollary 3.2. The matrix defect identity of `Curve/Defect.lean` is an
*equality* whose right-hand side is a sum of squares, so as soon as the correction `2n ū v̄`
vanishes it says that the Jacobian of the root map is a contraction (`sum_sq_jacobian_le`). Fed
with score vectors, which have coordinate sum `0`, and combined with score transport
`J (a s(α) ⊕ b s(β)) = (a + b) s(γ)` (`Score/Transport.lean`), this is the weighted inequality
(38) (`weighted_score_contraction`), and optimising the weights gives the finite free Stam
inequality (`stam`, paper eq. (3)).

The paper reaches the boundary cases — one input with repeated roots — by approximating it with
simple root vectors and passing to the limit. Here no limit is needed: the one-sided transport
`D₁Ω s(α) = s(γ)` of `jacobian_score_left` holds for an arbitrary second input, so
`invFisher_le_invFisher_rootMap` is the same contraction argument with the second velocity set
to `0`.

**Everything in this file is unconditional.** The contraction goes through `defect_nonneg`,
which used to need the *real symmetric* pencil of the Helton–Vinnikov theorem to exist, at a
time when that theorem was still the package's assumption;
since `records/20260921_131407` (H6) it goes through the **Hermitian** pencil, which is proved
(`FiniteFree.heltonVinnikovHermitian`), so `#print axioms` reports no `sorryAx` for
`sum_sq_jacobian_le`, `weighted_score_contraction`, `invFisher_le_invFisher_rootMap` or `stam`,
nor for the two arithmetic lemmas `inv_add_inv_le_iff` and `inv_add_inv_eq_iff`.

Two shapes are weaker than the paper's. The contraction is stated with `∑ᵢ uᵢ = 0` rather than
with `w = u ⊕ v ∈ 𝒱` (paper eq. (24), `separatelyCentered`): the second half `∑ᵢ vᵢ = 0` of
that membership is not used, since one vanishing mean already kills `2n ū v̄`. And nothing is
stated with a hypothesis on `n`: in degree `n ≤ 1` there is no pair of roots, the score
vanishes and all three terms of the Stam inequality are `0` (`invFisher_of_le_one`), so the
paper's `n ≥ 2` is an artifact of the normalisation `Φₙ = 4 ‖s‖² / (n(n-1)²)`.
-/

open Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β u v : Fin n → ℝ}

/-! ### The Jacobian is a contraction -/

/-- Paper Corollary 3.2 (1): the Jacobian of the root map is a contraction, `‖Jw‖ ≤ ‖w‖`, in
every direction whose first half is centered. This is the defect identity with the correction
`2n ū v̄` killed and a nonnegative right-hand side; a consumer with a separately centered
`w = u ⊕ v ∈ 𝒱`, which is the paper's hypothesis, supplies
`(mem_separatelyCentered.1 hw).1`. -/
theorem sum_sq_jacobian_le (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β))
    (hu : ∑ i, u i = 0) :
    ∑ i, jacobian α β (u, v) i ^ 2 ≤ ∑ i, u i ^ 2 + ∑ i, v i ^ 2 := by
  have hu' : (𝔼 i, u i) = 0 := by rw [Fintype.expect_eq_sum_div_card, hu, zero_div]
  have h := defect_nonneg (u := u) (v := v) hout
  rw [defect, hu'] at h
  simp only [mul_zero, zero_mul] at h
  linarith

/-- Paper eq. (38): the weighted score contraction, the form of Corollary 3.2 (1) that the
Stam inequality uses. -/
theorem weighted_score_contraction (hα : Function.Injective α) (hβ : Function.Injective β)
    (a b : ℝ) :
    (a + b) ^ 2 * ∑ i, score (rootMap α β) i ^ 2 ≤
      a ^ 2 * ∑ i, score α i ^ 2 + b ^ 2 * ∑ i, score β i ^ 2 := by
  have h := sum_sq_jacobian_le (u := a • score α) (v := b • score β)
    (simpleRooted_conv_of_injective_left hα β) (by simp [← mul_sum, sum_score])
  rw [jacobian_score hα hβ a b] at h
  simpa only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum] using h

/-! ### The optimal weights -/

/-- The optimal weights of the Stam inequality. At `a = A⁻¹` and `b = B⁻¹` the weighted
contraction (38) *is* the Stam statement: `a² A = a` and `b² B = b`, so (38) reads
`(a+b)² C ≤ a + b`, and the positive factor `a + b` cancels. Stated for three abstract positive
reals — the squared score norms of the two inputs and of the output — and used twice, here for
the inequality and in `Equality/Stam.lean` for the equality case. Together with its `=` form it
is all of this file that did not rest on the Helton–Vinnikov theorem while it was assumed.

No vocabulary of this project occurs in the statement, but it is not a general fact about
reciprocals either: the shape `(A⁻¹ + B⁻¹)² C ≤ (A⁻¹)² A + (B⁻¹)² B` is paper eq. (38) at the
optimal weights and nothing else, so it stays here with its consumer rather than going to
`ToMathlib/` (the same judgement as `card_add_card_le_of_mul_ne_mul` in
`Curve/Collision.lean`). What *is* general in it — cancelling a positive factor — is Mathlib's
`mul_le_mul_of_nonneg_right` and `le_of_mul_le_mul_left`. -/
theorem inv_add_inv_le_iff {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (A⁻¹ + B⁻¹) ^ 2 * C ≤ (A⁻¹) ^ 2 * A + (B⁻¹) ^ 2 * B ↔ A⁻¹ + B⁻¹ ≤ C⁻¹ := by
  have hS : 0 < A⁻¹ + B⁻¹ := by positivity
  rw [show (A⁻¹) ^ 2 * A = A⁻¹ by field_simp, show (B⁻¹) ^ 2 * B = B⁻¹ by field_simp]
  constructor
  · intro h
    have h1 : (A⁻¹ + B⁻¹) * ((A⁻¹ + B⁻¹) * C) ≤ (A⁻¹ + B⁻¹) * 1 := by
      rw [mul_one]
      nlinarith [h]
    have h2 := le_of_mul_le_mul_left h1 hS
    calc A⁻¹ + B⁻¹ = (A⁻¹ + B⁻¹) * C * C⁻¹ := by field_simp
      _ ≤ 1 * C⁻¹ := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = C⁻¹ := one_mul _
  · intro h
    have h2 : (A⁻¹ + B⁻¹) * C ≤ 1 := by
      calc (A⁻¹ + B⁻¹) * C ≤ C⁻¹ * C := mul_le_mul_of_nonneg_right h hC.le
        _ = 1 := inv_mul_cancel₀ hC.ne'
    nlinarith [h2, hS]

/-- The equality form of `inv_add_inv_le_iff`, used by `Equality/Stam.lean`. -/
theorem inv_add_inv_eq_iff {A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (A⁻¹ + B⁻¹) ^ 2 * C = (A⁻¹) ^ 2 * A + (B⁻¹) ^ 2 * B ↔ C⁻¹ = A⁻¹ + B⁻¹ := by
  have hS : 0 < A⁻¹ + B⁻¹ := by positivity
  rw [show (A⁻¹) ^ 2 * A = A⁻¹ by field_simp, show (B⁻¹) ^ 2 * B = B⁻¹ by field_simp]
  constructor
  · intro h
    have h4 : (A⁻¹ + B⁻¹) * C = 1 :=
      mul_left_cancel₀ hS.ne' (by rw [mul_one]; linear_combination h)
    field_simp at h4 ⊢
    linarith
  · intro h
    rw [← h]
    field_simp

/-! ### The Stam inequality -/

/-- Paper Corollary 3.2, the mixed boundary case: convolving a simple root vector with an
arbitrary one does not increase its Fisher information. Needs no approximation argument,
because one-sided score transport holds for an arbitrary second input. -/
theorem invFisher_le_invFisher_rootMap (hα : Function.Injective α) (β : Fin n → ℝ) :
    invFisher α ≤ invFisher (rootMap α β) := by
  rcases le_or_gt n 1 with hn | hn
  · simp [invFisher_of_le_one hn]
  have hn2 : 2 ≤ n := hn
  have hout := simpleRooted_conv_of_injective_left hα β
  have hγ : Function.Injective (rootMap α β) := injective_rootMap_of_injective_left hα β
  have h := sum_sq_jacobian_le (u := score α) (v := 0) hout (sum_score α)
  rw [jacobian_score_left hα hout] at h
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero, add_zero] at h
  rw [invFisher_of_injective_eq_mul_inv hα, invFisher_of_injective_eq_mul_inv hγ]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (sum_sq_score_pos hγ hn2) h) (by positivity)

/-- Paper Corollary 3.2 (3), paper eq. (3), Milestone `ms:stam`: the finite free Stam
inequality, for all monic real-rooted inputs of degree `n`, with the reciprocal Fisher
information defined to be `0` at repeated-root polynomials. -/
theorem stam (α β : Fin n → ℝ) : invFisher α + invFisher β ≤ invFisher (rootMap α β) := by
  rcases le_or_gt n 1 with hn | hn
  · simp [invFisher_of_le_one hn]
  have hn2 : 2 ≤ n := hn
  by_cases hα : Function.Injective α
  · by_cases hβ : Function.Injective β
    · -- Both inputs simple: optimise the weights of eq. (38), `a = ‖s(α)‖⁻²`, `b = ‖s(β)‖⁻²`.
      have hγ : Function.Injective (rootMap α β) := injective_rootMap_of_injective_left hα β
      have key := (inv_add_inv_le_iff (sum_sq_score_pos hα hn2) (sum_sq_score_pos hβ hn2)
        (sum_sq_score_pos hγ hn2)).1 (weighted_score_contraction hα hβ _ _)
      rw [invFisher_of_injective_eq_mul_inv hα, invFisher_of_injective_eq_mul_inv hβ,
        invFisher_of_injective_eq_mul_inv hγ, ← mul_add]
      exact mul_le_mul_of_nonneg_left key (by positivity)
    · rw [invFisher_of_not_injective hβ, add_zero]
      exact invFisher_le_invFisher_rootMap hα β
  · by_cases hβ : Function.Injective β
    · rw [invFisher_of_not_injective hα, zero_add, rootMap_comm]
      exact invFisher_le_invFisher_rootMap hβ α
    · rw [invFisher_of_not_injective hα, invFisher_of_not_injective hβ, add_zero]
      exact invFisher_nonneg _

end FiniteFree
