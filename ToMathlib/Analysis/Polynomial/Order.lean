module

public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section

/-!
# The lowest coefficients of a real polynomial, read off near the origin

Destined for `Mathlib/Analysis/Polynomial/Order.lean`, the file on the sign of a real polynomial,
whose own imports already provide the continuity of `Polynomial.eval` that both proofs use. No
new import is needed: that file imports `Mathlib/Topology/Algebra/Polynomial.lean` privately,
which is enough for a proof inside it, and this mirror imports it publicly only because a
private import does not reach a downstream file.

A polynomial that is nonnegative at every real point has a nonnegative lowest coefficient: near
`0` the polynomial has the sign of its lowest term. This is the one-sided statement
`Polynomial.coeff_nonneg_of_forall_eval_nonneg`, whose hypothesis names the lowest coefficient by
assuming that the ones below it vanish.

`Polynomial.coeff_eq_of_tendsto_div_pow` reads the same information off a limit instead of a
sign: if `p(y)/yʳ` converges as `y → 0`, then the coefficients of `p` below `r` vanish and the
`r`-th one is the limit. It is the algebraic content of "the order of vanishing at `0` is at
least `r`, with leading coefficient `L`" in a form that a purely analytic hypothesis supplies.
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

/-- If `p(y)/yʳ` converges as `y → 0`, then the coefficients of `p` below `r` vanish and the
`r`-th one is the limit. Induction on `r`: the case `r = 0` is the continuity of `eval`, and
the step divides by one more factor of `y`, which sends the limit to `0`. -/
theorem coeff_eq_of_tendsto_div_pow {p : ℝ[X]} {r : ℕ} {L : ℝ}
    (h : Tendsto (fun y ↦ p.eval y / y ^ r) (𝓝[≠] (0 : ℝ)) (𝓝 L)) :
    (∀ d < r, p.coeff d = 0) ∧ p.coeff r = L := by
  induction r generalizing p L with
  | zero =>
    refine ⟨fun d hd ↦ absurd hd (Nat.not_lt_zero d), ?_⟩
    have hc : Tendsto (fun y ↦ p.eval y / y ^ 0) (𝓝[≠] (0 : ℝ)) (𝓝 (p.eval 0)) := by
      simpa using (p.continuousAt (a := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa [coeff_zero_eq_eval_zero] using tendsto_nhds_unique hc h
  | succ r ih =>
    have hstep : Tendsto (fun y ↦ p.eval y / y ^ r) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hmul : Tendsto (fun y : ℝ ↦ y * (p.eval y / y ^ (r + 1))) (𝓝[≠] (0 : ℝ))
          (𝓝 (0 * L)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).mul h
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : y ≠ 0 := hy
      field_simp
      ring
    obtain ⟨hlow, hr⟩ := ih hstep
    have hall : ∀ d < r + 1, p.coeff d = 0 := fun d hd ↦ by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hd) with h' | h'
      · exact hlow d h'
      · exact h' ▸ hr
    obtain ⟨q, rfl⟩ := X_pow_dvd_iff.2 hall
    refine ⟨hall, ?_⟩
    have hq : (X ^ (r + 1) * q).coeff (r + 1) = q.eval 0 := by
      simpa [coeff_zero_eq_eval_zero] using coeff_X_pow_mul q (r + 1) 0
    have hc : Tendsto (fun y ↦ (X ^ (r + 1) * q).eval y / y ^ (r + 1)) (𝓝[≠] (0 : ℝ))
        (𝓝 (q.eval 0)) := by
      refine ((q.continuousAt (a := 0)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : y ≠ 0 := hy
      rw [eq_div_iff (pow_ne_zero _ hy0), eval_mul, eval_pow, eval_X]
      ring
    rw [hq]
    exact tendsto_nhds_unique hc h

end Polynomial
