module

public import Mathlib.Analysis.Polynomial.Order

@[expose] public section

/-!
# The lowest coefficient of a nonnegative real polynomial

Destined for `Mathlib/Analysis/Polynomial/Order.lean`, the file on the sign of a real polynomial,
whose own imports already provide the continuity of `Polynomial.eval` that the proof uses. No new
import is needed.

A polynomial that is nonnegative at every real point has a nonnegative lowest coefficient: near
`0` the polynomial has the sign of its lowest term. This is the one-sided statement
`Polynomial.coeff_nonneg_of_forall_eval_nonneg`, whose hypothesis names the lowest coefficient by
assuming that the ones below it vanish.
-/

open Filter Topology

namespace Polynomial

/-- If a real polynomial is nonnegative at every real point and its coefficients below `k`
vanish, then its `k`-th coefficient is nonnegative: dividing by `X ^ k`, the value at a small
positive point has the sign of that coefficient. -/
theorem coeff_nonneg_of_forall_eval_nonneg {p : ℝ[X]} (hp : ∀ a : ℝ, 0 ≤ p.eval a) {k : ℕ}
    (hk : ∀ j < k, p.coeff j = 0) : 0 ≤ p.coeff k := by
  obtain ⟨q, rfl⟩ := X_pow_dvd_iff.2 hk
  have hq : (X ^ k * q).coeff k = q.eval 0 := by
    simpa [coeff_zero_eq_eval_zero] using coeff_X_pow_mul q k 0
  rw [hq]
  by_contra hneg
  push Not at hneg
  have hev0 : ∀ᶠ a in 𝓝 (0 : ℝ), q.eval a < 0 := q.continuousAt (a := 0) (gt_mem_nhds hneg)
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), q.eval a < 0 := hev0.filter_mono nhdsWithin_le_nhds
  obtain ⟨a, ha, hapos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact absurd (hp a) (by simpa using mul_neg_of_pos_of_neg (pow_pos hapos k) ha)

end Polynomial
