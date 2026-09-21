module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# The quadratic Taylor bound of a `C²` function

Destined for `Mathlib/Analysis/Calculus/ContDiff/RCLike.lean`, whose
`ContDiffAt.exists_lipschitzOnWith` ("a `C¹` function is Lipschitz near a point", applied here
to the derivative) is one half of the proof; the other is
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`, the mean value inequality against a
fixed linear map, which that file already reaches through
`Mathlib/Analysis/Calculus/MeanValue.lean`. The merge would cost it one import,
`Mathlib/Analysis/Calculus/ContDiff/Comp.lean`, for `ContDiffAt.fderiv_right`; that direction is
acyclic, since nothing in the `ContDiff` chain imports `RCLike.lean`.

Mathlib has the first-order statement in every form (`HasFDerivAt`, `HasStrictFDerivAt`,
`ContDiffAt.hasStrictFDerivAt`), all of which give a remainder that is `o(‖y - x‖)`, but nothing
that turns `C²` into a remainder that is `O(‖y - x‖²)`. That is what a local contraction
estimate at a fixed point needs, because there the linear term is bounded by a factor `q < 1`
and the remainder has to be absorbed into `ε ‖y - x‖` by shrinking the neighbourhood.
-/

open Metric

/-- A `C²` function has a quadratic Taylor remainder at the point: there are `C` and `R > 0`
with `‖f y - f x - Df(x)(y - x)‖ ≤ C ‖y - x‖²` for `y` in the ball of radius `R` about `x`. -/
theorem ContDiffAt.exists_forall_norm_sub_sub_fderiv_le_sq {𝕂 E F : Type*} [RCLike 𝕂]
    [NormedAddCommGroup E] [NormedSpace 𝕂 E] [NormedAddCommGroup F] [NormedSpace 𝕂 F]
    {f : E → F} {x : E} (hf : ContDiffAt 𝕂 2 f x) :
    ∃ C : ℝ, ∃ R > 0, ∀ y ∈ ball x R, ‖f y - f x - fderiv 𝕂 f x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  -- the mean value inequality below runs along real segments
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕂 E
  -- the derivative is `C¹`, hence Lipschitz on a neighbourhood `t` of `x`
  obtain ⟨K, t, ht, hK⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨R₁, hR₁, hsub⟩ := Metric.mem_nhds_iff.1 ht
  -- and `f` is differentiable on a neighbourhood of `x`
  obtain ⟨R₂, hR₂, hdiff⟩ := Metric.mem_nhds_iff.1
    ((hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))
  refine ⟨K, min R₁ R₂, lt_min hR₁ hR₂, fun y hy ↦ ?_⟩
  have hyx : ‖y - x‖ < min R₁ R₂ := by rwa [mem_ball_iff_norm] at hy
  -- the segment from `x` to `y` stays inside both neighbourhoods
  have hball : closedBall x ‖y - x‖ ⊆ ball x R₁ ∩ ball x R₂ := fun z hz ↦
    ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) (lt_of_lt_of_le hyx (min_le_left _ _))),
      mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) (lt_of_lt_of_le hyx (min_le_right _ _)))⟩
  have hxmem : x ∈ closedBall x ‖y - x‖ := mem_closedBall_self (norm_nonneg _)
  have hymem : y ∈ closedBall x ‖y - x‖ := by rw [mem_closedBall, dist_eq_norm]
  have hbound : ∀ z ∈ closedBall x ‖y - x‖, ‖fderiv 𝕂 f z - fderiv 𝕂 f x‖ ≤ K * ‖y - x‖ := by
    intro z hz
    have hzx : ‖z - x‖ ≤ ‖y - x‖ := by rwa [mem_closedBall, dist_eq_norm] at hz
    have hd := hK.dist_le_mul z (hsub (hball hz).1) x (hsub (hball hxmem).1)
    rw [dist_eq_norm, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left hzx K.coe_nonneg)
  have hmvt := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := fun z ↦ fderiv 𝕂 f z) (φ := fderiv 𝕂 f x)
    (fun z hz ↦ ((hdiff (hball hz).2).hasFDerivAt).hasFDerivWithinAt) hbound hxmem hymem
  calc ‖f y - f x - fderiv 𝕂 f x (y - x)‖ ≤ K * ‖y - x‖ * ‖y - x‖ := hmvt
    _ = K * ‖y - x‖ ^ 2 := by ring
