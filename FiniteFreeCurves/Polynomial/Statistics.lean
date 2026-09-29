module

public import Mathlib.Algebra.BigOperators.Balance
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Real.Basic
public import ToMathlib.Algebra.Order.BigOperators.Ring.Finset
public import ToMathlib.Analysis.Real.Sqrt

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

The last two sections are the behaviour of the centered vector and the variance under the two
affine
changes of a root vector, `ρ ↦ c ρ` and `ρ ↦ ρ + a 1`: `Var(cρ) = c² Var(ρ)` and
`Var(ρ + a 1) = Var(ρ)`. These are statements about vectors, not about polynomials, so they live
here and not in `Polynomial/Affine.lean`, which is what keeps that file — and with it every
module of `Convolution/` that is an identity of polynomials over an arbitrary field — free of
the real-valued statistics.

changes of a root vector, and the Euclidean length `‖ρ‖₂ = √(∑ᵢ ρᵢ²)`. The length is written
out because a root vector is a bare `Fin n → ℝ`, which carries the *sup* norm: `‖ρ‖` in Mathlib
is `maxᵢ |ρᵢ|`, not the length the paper measures with. The two comparisons
`norm_le_euclidNorm` and `euclidNorm_le_sqrt_card_mul_norm` are what lets an analytic estimate
that Mathlib proves in its own norm be read as one in this one, with a constant that the
estimate does not care about (`Outlook/Convergence.lean`).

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

/-- `∑ᵢ (ρᵢ - ρ̄)² = n Var(ρ)`: the centered squared norm and the variance differ by the
degree. Both sides are `0` for `n = 0`. -/
theorem sum_sq_balance (ρ : Fin n → ℝ) : ∑ i, Fintype.balance ρ i ^ 2 = n * variance ρ := by
  rw [variance]
  simpa using (Fintype.card_mul_expect fun i ↦ Fintype.balance ρ i ^ 2).symm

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

/-- A vector has zero variance exactly when it is a multiple of `1`. This is the form in
which the split classification reads off the translation part `a` of a velocity
(`Curve/Split.lean`); for `n = 0` the multiple is vacuous and `a = 0` will do. -/
theorem variance_eq_zero_iff_exists_smul_one (ρ : Fin n → ℝ) :
    variance ρ = 0 ↔ ∃ a : ℝ, ρ = a • 1 := by
  rw [variance_eq_zero_iff]
  constructor
  · intro h
    rcases isEmpty_or_nonempty (Fin n) with _ | ⟨⟨i₀⟩⟩
    · exact ⟨0, funext fun i ↦ (IsEmpty.false i).elim⟩
    · exact ⟨ρ i₀, funext fun i ↦ by simp [h i i₀]⟩
  · rintro ⟨a, rfl⟩ i j
    simp

/-- A simple root vector of degree at least two is not constant, so its centering is nonzero.
This is what makes the third generator of the split locus independent of the other two
(`Curve/Split.lean`). -/
theorem balance_ne_zero_of_injective {ρ : Fin n → ℝ} (hρ : Function.Injective ρ) (hn : 2 ≤ n) :
    Fintype.balance ρ ≠ 0 := by
  intro h
  have hv : variance ρ = 0 := by simp [variance, h]
  have h01 := congrArg Fin.val (hρ ((variance_eq_zero_iff ρ).1 hv ⟨0, by lia⟩ ⟨1, by lia⟩))
  simp at h01

/-- The centered squared norm of a simple root vector of degree at least two is positive: it
is `n` times the variance, and a sum of squares vanishes only if every term does. This is the
form in which positivity of the variance is used, in `Equality/WeightedScore.lean` and in
`Equality/Hermite.lean`. -/
theorem sum_sq_balance_pos {ρ : Fin n → ℝ} (hρ : Function.Injective ρ) (hn : 2 ≤ n) :
    0 < ∑ i, Fintype.balance ρ i ^ 2 :=
  Fintype.sum_sq_pos_of_ne_zero (balance_ne_zero_of_injective hρ hn)

/-- The variance does not depend on the order of the coordinates. -/
theorem variance_comp_perm (ρ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    variance (ρ ∘ σ) = variance ρ := by
  have hm : 𝔼 i, (ρ ∘ σ) i = 𝔼 i, ρ i := Fintype.expect_equiv σ _ _ fun _ ↦ rfl
  refine Fintype.expect_equiv σ _ _ fun _ ↦ ?_
  rw [Fintype.balance_apply, Fintype.balance_apply, hm]
  rfl

/-- The second difference of the quadratic `t ↦ Var(ρ + tω)`, taken at `t = 0, ±1`: it is
twice `Var(ω)`, the `t²`-coefficient. Extracting a coefficient as a second difference is what
lets the split classification avoid seeing either side as a polynomial in `t`
(`Curve/Rigidity.lean`). `Curve/Defect.lean` uses the same device for the squared norm
`∑ᵢ ρᵢ²` instead of the variance, where it is the parallelogram law
`Finset.sum_add_sq_add_sum_sub_sq`
(`ToMathlib/Algebra/BigOperators/Ring/Finset.lean`) — a statement about Mathlib's objects
alone, so it lives there and not here. -/
theorem variance_add_add_variance_sub (ρ ω : Fin n → ℝ) :
    variance (ρ + ω) + variance (ρ - ω) = 2 * variance ρ + 2 * variance ω := by
  simp only [variance, Fintype.balance_add, Fintype.balance_sub, Pi.add_apply, Pi.sub_apply]
  rw [← expect_add_distrib, mul_expect, mul_expect, ← expect_add_distrib]
  exact expect_congr rfl fun i _ ↦ by ring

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

/-- Moving along a vector with vanishing coordinate sum does not move the mean. This is what
makes a separately centered velocity keep the means of both inputs — and hence, by
`expect_rootMap`, the mean of the output — fixed along the whole line. -/
theorem expect_add_smul {u : Fin n → ℝ} (hu : ∑ i, u i = 0) (ρ : Fin n → ℝ) (t : ℝ) :
    (𝔼 i, (ρ + t • u) i) = 𝔼 i, ρ i := by
  simp only [Fintype.expect_eq_sum_div_card, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sum_add_distrib, ← mul_sum, hu, mul_zero, add_zero]

/-- The coordinate sum of `a 1 + c ρ°`: the centered part contributes nothing, so the sum
sees only the translation speed. This is what makes a velocity of the split locus separately
centered exactly when its two translation speeds vanish (`Curve/SingularDirection.lean`), and
what makes the three generators of the split locus independent (`Curve/Split.lean`). -/
theorem sum_smul_one_add_smul_balance (a c : ℝ) (ρ : Fin n → ℝ) :
    ∑ i, (a • (1 : Fin n → ℝ) + c • Fintype.balance ρ) i = n * a := by
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    Fintype.sum_balance, mul_zero, add_zero]

/-- The variance of a scaled root vector. -/
theorem variance_smul (c : ℝ) (ρ : Fin n → ℝ) : variance (c • ρ) = c ^ 2 * variance ρ := by
  simp only [variance, balance_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_expect]

/-- The variance is invariant under translation. -/
theorem variance_add_const (a : ℝ) (ρ : Fin n → ℝ) :
    variance (ρ · + a) = variance ρ := by
  rw [variance, variance, balance_add_const]

/-! ### The Euclidean length -/

/-- The Euclidean length `‖ρ‖₂ = √(∑ᵢ ρᵢ²)` of a vector, written out because `Fin n → ℝ` carries
the sup norm. -/
noncomputable def euclidNorm (ρ : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, ρ i ^ 2)

theorem euclidNorm_nonneg (ρ : Fin n → ℝ) : 0 ≤ euclidNorm ρ := Real.sqrt_nonneg _

/-- The defining property: the square of the length is the sum of the squares. -/
theorem sq_euclidNorm (ρ : Fin n → ℝ) : euclidNorm ρ ^ 2 = ∑ i, ρ i ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp]
theorem euclidNorm_zero : euclidNorm (0 : Fin n → ℝ) = 0 := by simp [euclidNorm]

theorem euclidNorm_eq_zero_iff {ρ : Fin n → ℝ} : euclidNorm ρ = 0 ↔ ρ = 0 := by
  rw [euclidNorm, Real.sqrt_eq_zero (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h i (mem_univ i))
  · rintro rfl
    simp

/-- The length of a difference, with the subtraction pushed onto the coordinates. -/
theorem euclidNorm_sub (ρ ω : Fin n → ℝ) :
    euclidNorm (ρ - ω) = Real.sqrt (∑ i, (ρ i - ω i) ^ 2) := by
  rw [euclidNorm]
  exact congrArg _ (sum_congr rfl fun i _ ↦ by rw [Pi.sub_apply])

theorem euclidNorm_le_euclidNorm_of_sum_sq_le {ρ ω : Fin n → ℝ}
    (h : ∑ i, ρ i ^ 2 ≤ ∑ i, ω i ^ 2) : euclidNorm ρ ≤ euclidNorm ω := Real.sqrt_le_sqrt h

theorem euclidNorm_pos {ρ : Fin n → ℝ} (hρ : ρ ≠ 0) : 0 < euclidNorm ρ :=
  (euclidNorm_nonneg ρ).lt_of_ne fun h ↦ hρ (euclidNorm_eq_zero_iff.1 h.symm)

@[simp]
theorem euclidNorm_neg (ρ : Fin n → ℝ) : euclidNorm (-ρ) = euclidNorm ρ := by
  simp [euclidNorm]

theorem euclidNorm_sub_comm (ρ ω : Fin n → ℝ) : euclidNorm (ρ - ω) = euclidNorm (ω - ρ) := by
  rw [← euclidNorm_neg, neg_sub]

/-- Minkowski's inequality, `ToMathlib/Analysis/Real/Sqrt.lean`. -/
theorem euclidNorm_add_le (ρ ω : Fin n → ℝ) :
    euclidNorm (ρ + ω) ≤ euclidNorm ρ + euclidNorm ω :=
  Real.sqrt_sum_add_sq_le univ ρ ω

theorem euclidNorm_smul (c : ℝ) (ρ : Fin n → ℝ) : euclidNorm (c • ρ) = |c| * euclidNorm ρ := by
  rw [euclidNorm, euclidNorm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), mul_sum]
  exact congrArg _ (sum_congr rfl fun i _ ↦ by simp [mul_pow])

/-- Every coordinate is bounded by the length. -/
theorem abs_le_euclidNorm (ρ : Fin n → ℝ) (i : Fin n) : |ρ i| ≤ euclidNorm ρ := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun j ↦ ρ j ^ 2)
    (fun j _ ↦ sq_nonneg _) (mem_univ i))

/-- Mathlib's norm on `Fin n → ℝ` is the sup norm, which the Euclidean length dominates. -/
theorem norm_le_euclidNorm (ρ : Fin n → ℝ) : ‖ρ‖ ≤ euclidNorm ρ :=
  (pi_norm_le_iff_of_nonneg (euclidNorm_nonneg ρ)).2 fun i ↦
    (Real.norm_eq_abs _).trans_le (abs_le_euclidNorm ρ i)

/-- The comparison in the other direction, with the dimensional constant `√n`. -/
theorem euclidNorm_le_sqrt_card_mul_norm (ρ : Fin n → ℝ) :
    euclidNorm ρ ≤ Real.sqrt n * ‖ρ‖ := by
  have hb : ∀ i ∈ univ, ρ i ^ 2 ≤ ‖ρ‖ ^ 2 := fun i _ ↦ by
    have h := norm_le_pi_norm ρ i
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_nonneg (ρ i), sq_abs (ρ i)]
  calc euclidNorm ρ ≤ Real.sqrt ((n : ℝ) * ‖ρ‖ ^ 2) :=
        Real.sqrt_le_sqrt (by simpa using sum_le_card_nsmul univ _ _ hb)
    _ = Real.sqrt n * ‖ρ‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

end FiniteFree
