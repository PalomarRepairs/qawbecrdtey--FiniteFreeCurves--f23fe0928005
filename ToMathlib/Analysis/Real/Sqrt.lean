module

public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Minkowski's inequality for the Euclidean length of a finite family

Destined for `Mathlib/Analysis/Real/Sqrt.lean`, next to `Real.sum_mul_le_sqrt_mul_sqrt`, the
Cauchy–Schwarz inequality in the same square-root form, from which the proof below is three
lines. The merge would cost that file no new import.

Mathlib has the triangle inequality for a Euclidean length only through the normed-space
structure of `EuclideanSpace 𝕜 ι` (equivalently `PiLp 2`), and `Real.Lp_add_le` states it for a
general exponent in terms of `rpow`. Neither form applies to a bare `√(∑ i ∈ s, f i ^ 2)`, which
is how a Euclidean length has to be written for a family whose type carries a different norm:
in `FiniteFreeCurves` a root vector is a bare `Fin n → ℝ`, which carries the sup norm.
-/

namespace Real

open Finset

variable {ι : Type*}

/-- **Minkowski's inequality** for the Euclidean length of a finite family, in the square-root
form of `Real.sum_mul_le_sqrt_mul_sqrt`. -/
theorem sqrt_sum_add_sq_le (s : Finset ι) (f g : ι → ℝ) :
    sqrt (∑ i ∈ s, (f i + g i) ^ 2) ≤ sqrt (∑ i ∈ s, f i ^ 2) + sqrt (∑ i ∈ s, g i ^ 2) := by
  have hf : (0 : ℝ) ≤ ∑ i ∈ s, f i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have hg : (0 : ℝ) ≤ ∑ i ∈ s, g i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, (f i + g i) ^ 2 =
      ∑ i ∈ s, f i ^ 2 + 2 * ∑ i ∈ s, f i * g i + ∑ i ∈ s, g i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hbound : ∑ i ∈ s, (f i + g i) ^ 2 ≤
      (sqrt (∑ i ∈ s, f i ^ 2) + sqrt (∑ i ∈ s, g i ^ 2)) ^ 2 := by
    have hcs := sum_mul_le_sqrt_mul_sqrt s f g
    rw [hexp, add_sq, sq_sqrt hf, sq_sqrt hg]
    linarith
  calc sqrt (∑ i ∈ s, (f i + g i) ^ 2)
      ≤ sqrt ((sqrt (∑ i ∈ s, f i ^ 2) + sqrt (∑ i ∈ s, g i ^ 2)) ^ 2) := sqrt_le_sqrt hbound
    _ = sqrt (∑ i ∈ s, f i ^ 2) + sqrt (∑ i ∈ s, g i ^ 2) := sqrt_sq (by positivity)

end Real
