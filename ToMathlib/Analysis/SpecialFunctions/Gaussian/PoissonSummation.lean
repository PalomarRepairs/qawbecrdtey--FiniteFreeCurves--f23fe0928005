module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

@[expose] public section

/-!
# A polynomial times a Gaussian tends to zero

Destined for `Mathlib/Analysis/SpecialFunctions/Gaussian/PoissonSummation.lean`, next to
`tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact`, of which it is the polynomial corollary:
`p(x) e^{-a x²} → 0` as `|x| → ∞` for every real polynomial `p` and `a > 0`.

Used in `FiniteFreeCurves/Score/HermiteRoots.lean`: the function `H_{n,τ}(x) e^{-x²/(2τ)}`
vanishes at `±∞`, which is what makes Rolle's theorem produce a root of `H_{n+1,τ}` beyond each
extreme root of `H_{n,τ}`.
-/

open Filter Topology

namespace Polynomial

/-- A polynomial times a Gaussian tends to `0` at `±∞`. -/
theorem tendsto_eval_mul_exp_neg_mul_sq_cocompact (p : ℝ[X]) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ p.eval x * Real.exp (-a * x ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have h : ∀ k : ℕ, Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-a * x ^ 2)) (cocompact ℝ) (𝓝 0) := by
    intro k
    have := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha k
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine this.congr fun x ↦ ?_
    simp only [Function.comp_apply, Real.rpow_natCast, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)]
  simp_rw [eval_eq_sum_range, Finset.sum_mul]
  have := tendsto_finsetSum (Finset.range (p.natDegree + 1)) fun k _ ↦ (h k).const_mul (p.coeff k)
  simpa [mul_assoc] using this

end Polynomial
