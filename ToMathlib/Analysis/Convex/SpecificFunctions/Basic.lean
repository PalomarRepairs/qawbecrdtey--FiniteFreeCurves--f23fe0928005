module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# Strict convexity of `x ↦ |x| ^ p` on the whole line

Destined for `Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean`, the home of
`strictConvexOn_rpow`, which says the same for `x ↦ x ^ p` on `[0, ∞)`; the merge would cost no
new import.

For `p > 1` the function `x ↦ |x| ^ p` is strictly convex on all of `ℝ`, not merely on a
half-line. The proof splits on whether the two points have the same absolute value. If they do
not, `|a x + b y| ≤ a |x| + b |y|` and `strictConvexOn_rpow` finishes. If they do, the two
points are `x` and `-x` with `x ≠ 0`, and `|a x - b x| = |a - b| |x| < |x|`, because `a + b = 1`
with `a` and `b` both positive; that is the case `strictConvexOn_rpow` cannot see, and the
reason `|·| ^ p` is strictly convex across the origin although `|·|` is not.

In `FiniteFreeCurves/Contraction/Score.lean` this is the convexity behind paper Theorem 5.2,
strict monotonicity of the score in every `ℓᵖ` norm with `p > 1`.
-/

open Set

/-- For `p > 1` the function `x ↦ |x| ^ p` is strictly convex on `ℝ`. -/
theorem strictConvexOn_abs_rpow {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ univ fun x : ℝ ↦ |x| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases eq_or_ne |x| |y| with heq | hne
  · -- the two points are `x` and `-x`, with `x ≠ 0`
    have hy : y = -x := by
      rcases abs_eq_abs.1 heq with h | h
      · exact absurd h hxy
      · rw [h, neg_neg]
    have hx0 : x ≠ 0 := fun h ↦ hxy (by rw [h, hy, h, neg_zero])
    have hab1 : |a - b| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hlt : |a * x + b * y| < |x| := by
      rw [hy, mul_neg, ← sub_eq_add_neg, ← sub_mul, abs_mul]
      exact (mul_lt_mul_of_pos_right hab1 (abs_pos.2 hx0)).trans_le (by rw [one_mul])
    calc |a * x + b * y| ^ p < |x| ^ p := Real.rpow_lt_rpow (abs_nonneg _) hlt hp0
      _ = a * |x| ^ p + b * |y| ^ p := by rw [← heq, ← add_mul, hab, one_mul]
  · -- the triangle inequality reduces to `strictConvexOn_rpow` on `[0, ∞)`
    have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    calc |a * x + b * y| ^ p ≤ (a * |x| + b * |y|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) htri hp0.le
      _ < a * |x| ^ p + b * |y| ^ p := by
          simpa only [smul_eq_mul] using
            (strictConvexOn_rpow hp).2 (mem_Ici.2 (abs_nonneg x)) (mem_Ici.2 (abs_nonneg y))
              hne ha hb hab
