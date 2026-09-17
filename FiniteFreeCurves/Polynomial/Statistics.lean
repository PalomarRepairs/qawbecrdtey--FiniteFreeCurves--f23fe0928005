module

public import Mathlib.Algebra.BigOperators.Balance
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Real.Basic

import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Variance of a root vector

For a root vector `ρ : Fin n → ℝ` the paper writes `ρ̄ = n⁻¹ ∑ᵢ ρᵢ` for the mean and
`ρ° = ρ - ρ̄ 1` for the centered vector (book, §2.2.3). Both are already in Mathlib:

* the mean is `Finset.expect`, written `𝔼 i, ρ i`, with `Fintype.expect_eq_sum_div_card`
  identifying it with `(∑ i, ρ i) / n` and `Fintype.card_mul_expect` giving `n ρ̄ = ∑ᵢ ρᵢ`;
* the centered vector is `Fintype.balance ρ`, defined as `ρ - const (𝔼 y, ρ y)`, with
  `Fintype.sum_balance` giving `∑ᵢ ρ°ᵢ = 0`.

This file adds only what Mathlib does not have: the root variance (paper eq. (21))
`Var(P_ρ) = n⁻¹ ∑ᵢ (ρᵢ - ρ̄)²`, the Pythagorean decomposition `‖ρ‖² = ‖ρ°‖² + n ρ̄²`, and the
fact that the variance vanishes exactly when all coordinates of `ρ` agree — the step where the
field being `ℝ` (a sum of squares vanishes only if every term does) enters the split
classification.

The last section is the behaviour of the centered vector and the variance under the two affine
changes of a root vector, `ρ ↦ c ρ` and `ρ ↦ ρ + a 1`: `Var(cρ) = c² Var(ρ)` and
`Var(ρ + a 1) = Var(ρ)`. These are statements about vectors, not about polynomials, so they live
here and not in `Polynomial/Affine.lean`, which is what keeps that file — and with it every
module of `Convolution/` that is an identity of polynomials over an arbitrary field — free of
the real-valued statistics.

Every statement below holds for `n = 0` as well, so none of them carries a `[NeZero n]`.
-/

open Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ}

/-- The root variance, paper eq. (21): the mean square deviation of `ρ` from its own mean. -/
noncomputable def variance (ρ : Fin n → ℝ) : ℝ := 𝔼 i, Fintype.balance ρ i ^ 2

/-- The variance written out as in the paper: `Var(P_ρ) = n⁻¹ ∑ᵢ (ρᵢ - ρ̄)²`. -/
theorem variance_eq_sum_div_card (ρ : Fin n → ℝ) :
    variance ρ = (∑ i, (ρ i - 𝔼 j, ρ j) ^ 2) / n := by
  rw [variance, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp_rw [Fintype.balance_apply]

/-- Pythagoras: `‖ρ‖² = ‖ρ°‖² + n ρ̄²`. -/
theorem sum_sq_eq_sum_sq_balance_add (ρ : Fin n → ℝ) :
    ∑ i, ρ i ^ 2 = ∑ i, Fintype.balance ρ i ^ 2 + n * (𝔼 i, ρ i) ^ 2 := by
  rw [sum_congr rfl fun i _ ↦ show Fintype.balance ρ i ^ 2
    = ρ i ^ 2 - 2 * (𝔼 j, ρ j) * ρ i + (𝔼 j, ρ j) ^ 2 by rw [Fintype.balance_apply]; ring,
    sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, show ∑ i, ρ i = n * 𝔼 i, ρ i by simpa using (Fintype.card_mul_expect ρ).symm]
  ring

/-- The variance as `n⁻¹ ∑ᵢ ρᵢ² - ρ̄²`. Holds for `n = 0` too, where everything is `0`. -/
theorem variance_eq_sum_sq_div_sub_sq (ρ : Fin n → ℝ) :
    variance ρ = (∑ i, ρ i ^ 2) / n - (𝔼 i, ρ i) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [variance]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [variance, Fintype.expect_eq_sum_div_card, Fintype.card_fin, eq_sub_iff_add_eq,
      div_add' _ _ _ hn', sum_sq_eq_sum_sq_balance_add ρ]
    ring

/-- The variance is nonnegative. -/
theorem variance_nonneg (ρ : Fin n → ℝ) : 0 ≤ variance ρ :=
  expect_nonneg fun _ _ ↦ sq_nonneg _

/-- The variance vanishes iff all coordinates agree. -/
theorem variance_eq_zero_iff (ρ : Fin n → ℝ) : variance ρ = 0 ↔ ∀ i j, ρ i = ρ j := by
  rw [variance, expect_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [mem_univ, true_implies, pow_eq_zero_iff two_ne_zero, Fintype.balance_apply,
    sub_eq_zero]
  constructor <;> intro h i
  · intro j
    rw [h i, h j]
  · have : Nonempty (Fin n) := ⟨i⟩
    rw [expect_congr rfl fun j _ ↦ h j i, expect_const univ_nonempty]

/-- The variance does not depend on the order of the coordinates. -/
theorem variance_comp_perm (ρ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    variance (ρ ∘ σ) = variance ρ := by
  have hm : 𝔼 i, (ρ ∘ σ) i = 𝔼 i, ρ i := Fintype.expect_equiv σ _ _ fun _ ↦ rfl
  refine Fintype.expect_equiv σ _ _ fun _ ↦ ?_
  rw [Fintype.balance_apply, Fintype.balance_apply, hm]
  rfl

/-! ### Scaling and translation -/

/-- Centering commutes with scaling: `(c ρ)° = c ρ°`. -/
theorem balance_smul (c : ℝ) (ρ : Fin n → ℝ) :
    Fintype.balance (c • ρ) = c • Fintype.balance ρ := by
  funext i
  simp only [Fintype.balance_apply, Pi.smul_apply, smul_eq_mul, ← mul_expect]
  ring

/-- Centering kills a constant: `(ρ + a 1)° = ρ°`. No hypothesis on `n`: for `n = 0` the two
sides are functions out of an empty type. -/
theorem balance_add_const (a : ℝ) (ρ : Fin n → ℝ) :
    Fintype.balance (ρ · + a) = Fintype.balance ρ := by
  funext i
  have : Nonempty (Fin n) := ⟨i⟩
  simp only [Fintype.balance_apply, expect_add_distrib, expect_const univ_nonempty]
  ring

/-- The variance of a scaled root vector. -/
theorem variance_smul (c : ℝ) (ρ : Fin n → ℝ) : variance (c • ρ) = c ^ 2 * variance ρ := by
  simp only [variance, balance_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_expect]

/-- The variance is invariant under translation. -/
theorem variance_add_const (a : ℝ) (ρ : Fin n → ℝ) :
    variance (ρ · + a) = variance ρ := by
  rw [variance, variance, balance_add_const]

end FiniteFree
