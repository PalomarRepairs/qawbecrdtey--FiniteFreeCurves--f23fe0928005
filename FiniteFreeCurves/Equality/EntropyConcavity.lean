module

public import FiniteFreeCurves.Equality.DeBruijn
public import FiniteFreeCurves.Equality.WeightedFisher
public import ToMathlib.Algebra.Module.Torsion.Free
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Theorem 4.3: entropy concavity and its equality case

Book §8.2.3, paper eq. (56) and Theorem 4.3. The paper interpolates between a common Hermite
polynomial at `t = 0` and the prescribed inputs at `t = 1` along
`p_t = √t ∗ p ⊞ √(1-t) ∗ Ȟₙ`, and differentiates the entropy defect `F(t)`. Here the same
interpolation is run in *heat time*: substituting `t = 1/(1+σ)` and factoring the dilation `√t`
out of `p_t` — which the paper does too, in its eq. (60) — the three `log √t` terms cancel,
because `a + b = 1`, and `F` becomes

  `G(σ) = χ[heatFlow ρ σ] - a χ[heatFlow α σ] - b χ[heatFlow β σ]`,  `ρ = Ω(√a α, √b β)`,

on `σ ∈ [0, ∞)`. Nothing in `G` involves a square root of the variable, so there is no
differentiability problem at either end: `G` is differentiable on `(0, ∞)` by the de Bruijn
identity (`Equality/DeBruijn.lean`), continuous at `0` by the smooth-roots theorem
(`continuousAt_entropy_heatFlow`), and

  `G'(σ) = ((n-1)/2) (Φ(heatFlow ρ σ) - a Φ(heatFlow α σ) - b Φ(heatFlow β σ)) ≤ 0`

by the weighted Fisher inequality (`Equality/WeightedFisher.lean`), because the heat flow
commutes with the weighted convolution (`heatFlow_rootMap_sqrt_smul`). So `G` is antitone on
`[0, ∞)`; and `G(σ) → 0` as `σ → ∞`, because dilating the flow back to unit heat parameter
turns `G(σ)` into `g(σ^{-1/2})` for a function `g` continuous at `0` with `g(0) = 0` — the point
being that `Ω(0, ȟ) = ȟ` is simple, so the smooth-roots theorem applies at the degenerate end
too. Hence `0 = lim G ≤ G(0)`, which is eq. (56).

**The equality case needs no limit `t ↑ 1`.** If `G(0) = 0` then `G ≡ 0` on `[0, ∞)`, so
`G'(σ) = 0` at *every* positive `σ`; taking `σ = 1` and using Corollary 4.2 makes
`heatFlow α 1` and `heatFlow β 1` Hermite with a common parameter `τ`, and the heat step is
then *cancelled* — `heatOp n (-1)` is the inverse of `heatOp n 1` — by
`IsHermiteRoots.of_heatFlow`, which leaves `α` and `β` Hermite with the common parameter
`τ - 1`. Positivity of `τ - 1` is `IsHermiteRoots.pos`. The converse direction does not use the
flow at all: two Hermite root vectors of the same parameter convolve, after the two dilations,
to a Hermite root vector of that same parameter (`isHermiteRoots_rootMap`), and all three
entropies are then equal by `IsHermiteRoots.entropy_eq`.

The determinantal pencil enters only through the *sign* of `G'`, that is through the weighted
Fisher inequality, and since `records/20260921_131407` (H6) that pencil is the **Hermitian**
one, which is proved. So `#print axioms` reports no `sorryAx` for `deriv_entropyDefect_nonpos`,
`antitoneOn_entropyDefect`, `entropy_concave` or `entropy_concave_eq_iff`, nor for anything
else in the file — the flow identity, the derivative, the continuity at `0` and the limit at
infinity never needed a pencil at all.
-/

open Polynomial Finset Filter Topology
open scoped BigOperators ContDiff

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ} {a b : ℝ}

/-! ### The heat flow commutes with the weighted convolution -/

/-- `P` of a dilated heat flow: `P_{√c · L_σ ρ} = P_{√c ρ} ⊞ H_{n,cσ}`. Dilating by `√c`
multiplies the heat parameter by `c`. -/
theorem rootPoly_sqrt_smul_heatFlow {c σ : ℝ} (hc : 0 ≤ c) (hσ : 0 ≤ σ) (ρ : Fin n → ℝ) :
    rootPoly (Real.sqrt c • heatFlow ρ σ)
      = rootPoly (Real.sqrt c • ρ) ⊞[n] heatPoly n (c * σ) := by
  rw [← scaleRoots_rootPoly, rootPoly_heatFlow (realRooted_heatOp_rootPoly ρ hσ),
    ← conv_heatPoly (natDegree_rootPoly ρ).le,
    ← scaleRoots_conv (natDegree_rootPoly ρ) (natDegree_heatPoly n σ), scaleRoots_rootPoly,
    scaleRoots_heatPoly, Real.sq_sqrt hc]

/-- The heat flow commutes with the weighted convolution: flowing `Ω(√a α, √b β)` for time `σ`
is the same as flowing the two inputs and recombining. The two heat parameters `aσ` and `bσ`
picked up by the dilations add up to `σ` because `a + b = 1`. -/
theorem heatFlow_rootMap_sqrt_smul (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {σ : ℝ}
    (hσ : 0 ≤ σ) (α β : Fin n → ℝ) :
    heatFlow (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) σ =
      rootMap (Real.sqrt a • heatFlow α σ) (Real.sqrt b • heatFlow β σ) := by
  have hshuffle : ∀ A B P Q : ℝ[X],
      (A ⊞[n] P) ⊞[n] (B ⊞[n] Q) = (A ⊞[n] B) ⊞[n] (P ⊞[n] Q) := fun A B P Q ↦ by
    rw [conv_assoc, ← conv_assoc P B Q, conv_comm P B, conv_assoc, ← conv_assoc]
  have hsum : a * σ + b * σ = σ := by linear_combination σ * hab
  have hpoly : rootPoly (Real.sqrt a • heatFlow α σ) ⊞[n] rootPoly (Real.sqrt b • heatFlow β σ)
      = heatOp n σ (rootPoly (rootMap (Real.sqrt a • α) (Real.sqrt b • β))) := by
    rw [rootPoly_sqrt_smul_heatFlow ha hσ, rootPoly_sqrt_smul_heatFlow hb hσ, hshuffle,
      heatPoly_conv_heatPoly, hsum, rootPoly_rootMap,
      ← conv_heatPoly (natDegree_conv_le _ _)]
  have hL : heatFlow (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) σ
      = sortedRoots n (heatOp n σ (rootPoly (rootMap (Real.sqrt a • α) (Real.sqrt b • β)))) := rfl
  have hR : rootMap (Real.sqrt a • heatFlow α σ) (Real.sqrt b • heatFlow β σ)
      = sortedRoots n (rootPoly (Real.sqrt a • heatFlow α σ) ⊞[n]
        rootPoly (Real.sqrt b • heatFlow β σ)) := rfl
  rw [hL, hR, hpoly]

/-! ### The entropy defect along the heat flow -/

/-- Paper eq. (59) in heat time: the gap in the concavity inequality for the three vectors
flowed for time `σ`. -/
noncomputable def entropyDefect (a b : ℝ) (α β : Fin n → ℝ) (σ : ℝ) : ℝ :=
  entropy (heatFlow (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) σ)
    - a * entropy (heatFlow α σ) - b * entropy (heatFlow β σ)

/-- At time `0` the entropy defect is the gap in the concavity inequality itself: the heat flow
only sorts the coordinates there, and the entropy does not see the order. -/
theorem entropyDefect_zero (a b : ℝ) (α β : Fin n → ℝ) :
    entropyDefect a b α β 0 =
      entropy (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) - a * entropy α - b * entropy β := by
  have h : ∀ x : Fin n → ℝ, entropy (heatFlow x 0) = entropy x := fun x ↦ by
    rw [heatFlow_zero_eq_comp_sort, entropy_comp_perm]
  rw [entropyDefect, h, h, h]

/-- The derivative of the entropy defect at a positive time: three applications of the de Bruijn
identity. -/
theorem hasDerivAt_entropyDefect {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) (α β : Fin n → ℝ) :
    HasDerivAt (entropyDefect a b α β)
      (((n : ℝ) - 1) *
          fisherInfo (heatFlow (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) σ) / 2
        - a * (((n : ℝ) - 1) * fisherInfo (heatFlow α σ) / 2)
        - b * (((n : ℝ) - 1) * fisherInfo (heatFlow β σ) / 2)) σ :=
  ((hasDerivAt_entropy_heatFlow (simpleRooted_heatOp_rootPoly _ hσ)).sub
    ((hasDerivAt_entropy_heatFlow (simpleRooted_heatOp_rootPoly α hσ)).const_mul a)).sub
    ((hasDerivAt_entropy_heatFlow (simpleRooted_heatOp_rootPoly β hσ)).const_mul b)

/-- The entropy defect is continuous at time `0` when the two inputs are simple. -/
theorem continuousAt_entropyDefect (hα : Function.Injective α) (hβ : Function.Injective β)
    (ha : 0 < a) : ContinuousAt (entropyDefect a b α β) 0 := by
  have hρ : Function.Injective (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) :=
    injective_rootMap_of_injective_left (hα.const_smul (Real.sqrt_pos.2 ha).ne') _
  exact ((continuousAt_entropy_heatFlow hρ).sub
    ((continuousAt_entropy_heatFlow hα).const_smul a)).sub
    ((continuousAt_entropy_heatFlow hβ).const_smul b)

/-- The derivative of the entropy defect is nonpositive: that is the weighted Fisher inequality
(paper eq. (53)) applied to the two flowed inputs. -/
theorem deriv_entropyDefect_nonpos (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {σ : ℝ} (hσ : 0 < σ) (α β : Fin n → ℝ) : deriv (entropyDefect a b α β) σ ≤ 0 := by
  rw [(hasDerivAt_entropyDefect hσ a b α β).deriv]
  rcases le_or_gt n 1 with hn | hn
  · simp [fisherInfo_of_le_one hn]
  have hn' : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hle := fisherInfo_rootMap_sqrt_smul_le (injective_heatFlow α hσ)
    (injective_heatFlow β hσ) ha hb hab
  rw [← heatFlow_rootMap_sqrt_smul ha.le hb.le hab hσ.le] at hle
  nlinarith [hle]

/-! ### The limit at infinity -/

/-- Dilating the flow back to unit heat parameter: for `σ > 0`, `Ω(σ^{-1/2} x, ȟ)` is
`σ^{-1/2}` times the heat flow of `x` at time `σ`, where `ȟ` is the root vector of `H_{n,1}`.
This is what turns the tail of the flow into the value at `0` of a function continuous there. -/
theorem rootMap_inv_sqrt_smul_sortedRoots_heatPoly {σ : ℝ} (hσ : 0 < σ) (x : Fin n → ℝ) :
    rootMap ((Real.sqrt σ)⁻¹ • x) (sortedRoots n (heatPoly n 1))
      = (Real.sqrt σ)⁻¹ • heatFlow x σ := by
  have hc : (0 : ℝ) ≤ (Real.sqrt σ)⁻¹ := by positivity
  have hpoly : rootPoly ((Real.sqrt σ)⁻¹ • x) ⊞[n] rootPoly (sortedRoots n (heatPoly n 1))
      = rootPoly ((Real.sqrt σ)⁻¹ • heatFlow x σ) := by
    rw [← Real.sqrt_inv, rootPoly_sqrt_smul_heatFlow (inv_nonneg.2 hσ.le) hσ.le,
      rootPoly_sortedRoots_heatPoly zero_le_one, inv_mul_cancel₀ hσ.ne']
  rw [rootMap, hpoly, sortedRoots_rootPoly]
  exact fun i j hij ↦ by
    simpa using mul_le_mul_of_nonneg_left
      (monotone_heatFlow (realRooted_heatOp_rootPoly x hσ.le) hij) hc

/-- At `c = 0` the convolution `Ω(c x, ȟ)` is `ȟ` itself: `P_0 = Xⁿ` is the unit of `⊞[n]`. -/
theorem rootMap_zero_smul_sortedRoots_heatPoly_one (x : Fin n → ℝ) :
    rootMap ((0 : ℝ) • x) (sortedRoots n (heatPoly n 1)) = sortedRoots n (heatPoly n 1) := by
  rw [rootMap, zero_smul, rootPoly_sortedRoots_heatPoly zero_le_one,
    rootPoly_zero_conv (natDegree_heatPoly n 1).le]

/-- The entropy of `Ω(c x, ȟ)` is continuous at `c = 0`: there the output is `ȟ` itself, which
is simple, so the smooth-roots theorem applies. -/
theorem continuousAt_entropy_rootMap_smul (x : Fin n → ℝ) :
    ContinuousAt (fun c : ℝ ↦ entropy (rootMap (c • x) (sortedRoots n (heatPoly n 1)))) 0 := by
  have hrp : rootPoly (sortedRoots n (heatPoly n 1)) = heatPoly n 1 :=
    rootPoly_sortedRoots_heatPoly zero_le_one
  have h0 : rootPoly ((0 : ℝ) • x) ⊞[n] rootPoly (sortedRoots n (heatPoly n 1))
      = heatPoly n 1 := by
    rw [zero_smul, hrp, rootPoly_zero_conv (natDegree_heatPoly n 1).le]
  have hsmooth : ContDiffAt ℝ ω
      (fun c : ℝ ↦ rootMap (c • x) (sortedRoots n (heatPoly n 1))) 0 :=
    contDiffAt_sortedRoots
      (P := fun c : ℝ ↦ rootPoly (c • x) ⊞[n] rootPoly (sortedRoots n (heatPoly n 1)))
      (by simp)
      (fun m ↦ ((contDiff_coeff_rootPoly_conv m).comp
        ((contDiff_id.smul contDiff_const).prodMk contDiff_const)).contDiffAt)
      (fun c ↦ natDegree_rootPoly_conv _ _) (by rw [h0]; exact simpleRooted_heatPoly one_pos)
  have hinj : Function.Injective (rootMap ((0 : ℝ) • x) (sortedRoots n (heatPoly n 1))) := by
    rw [rootMap_zero_smul_sortedRoots_heatPoly_one]
    exact injective_sortedRoots_heatPoly_one n
  have hfun : (fun c : ℝ ↦ entropy (rootMap (c • x) (sortedRoots n (heatPoly n 1))))
      = entropy ∘ fun c : ℝ ↦ rootMap (c • x) (sortedRoots n (heatPoly n 1)) := rfl
  rw [hfun]
  refine ContinuousAt.comp ?_ hsmooth.continuousAt
  exact continuousAt_entropy hinj

/-- The entropy defect vanishes at infinite heat time: all three flows become the same
Hermite configuration, up to a dilation whose contributions cancel because `a + b = 1`. -/
theorem tendsto_entropyDefect_atTop (hn : 2 ≤ n) (hab : a + b = 1) (α β : Fin n → ℝ) :
    Tendsto (entropyDefect a b α β) atTop (𝓝 0) := by
  have hE : ∀ x : Fin n → ℝ, ∀ σ : ℝ, 0 < σ → Function.Injective (heatFlow x σ) →
      entropy (rootMap ((Real.sqrt σ)⁻¹ • x) (sortedRoots n (heatPoly n 1)))
        = entropy (heatFlow x σ) + Real.log (Real.sqrt σ)⁻¹ := fun x σ hσ hinj ↦ by
    rw [rootMap_inv_sqrt_smul_sortedRoots_heatPoly hσ, entropy_smul (by positivity) hinj hn]
  have hg : ContinuousAt (fun c : ℝ ↦
      entropy (rootMap (c • rootMap (Real.sqrt a • α) (Real.sqrt b • β))
          (sortedRoots n (heatPoly n 1)))
        - a * entropy (rootMap (c • α) (sortedRoots n (heatPoly n 1)))
        - b * entropy (rootMap (c • β) (sortedRoots n (heatPoly n 1)))) 0 :=
    ((continuousAt_entropy_rootMap_smul _).sub
      ((continuousAt_entropy_rootMap_smul α).const_smul a)).sub
      ((continuousAt_entropy_rootMap_smul β).const_smul b)
  have hval : entropy (rootMap ((0 : ℝ) • rootMap (Real.sqrt a • α) (Real.sqrt b • β))
          (sortedRoots n (heatPoly n 1)))
        - a * entropy (rootMap ((0 : ℝ) • α) (sortedRoots n (heatPoly n 1)))
        - b * entropy (rootMap ((0 : ℝ) • β) (sortedRoots n (heatPoly n 1))) = 0 := by
    simp only [rootMap_zero_smul_sortedRoots_heatPoly_one]
    linear_combination (-entropy (sortedRoots n (heatPoly n 1))) * hab
  have hinv : Tendsto (fun σ : ℝ ↦ (Real.sqrt σ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hcomp := hg.tendsto.comp hinv
  rw [hval] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  have hρs : Function.Injective
      (heatFlow (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) σ) := injective_heatFlow _ hσ
  simp only [Function.comp_apply, entropyDefect, hE _ σ hσ (injective_heatFlow α hσ),
    hE _ σ hσ (injective_heatFlow β hσ), hE _ σ hσ hρs]
  linear_combination (-Real.log (Real.sqrt σ)⁻¹) * hab

/-! ### Concavity and its equality case -/

/-- The entropy defect is antitone in the heat time. -/
theorem antitoneOn_entropyDefect (hα : Function.Injective α) (hβ : Function.Injective β)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    AntitoneOn (entropyDefect a b α β) (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
    (fun σ hσ ↦ deriv_entropyDefect_nonpos ha hb hab (by
      rwa [interior_Ici, Set.mem_Ioi] at hσ) α β)
  · rcases eq_or_lt_of_le (Set.mem_Ici.1 hσ) with h | h
    · rw [← h]
      exact (continuousAt_entropyDefect hα hβ ha).continuousWithinAt
    · exact (hasDerivAt_entropyDefect h a b α β).continuousAt.continuousWithinAt
  · rw [interior_Ici, Set.mem_Ioi] at hσ
    exact (hasDerivAt_entropyDefect hσ a b α β).differentiableAt.differentiableWithinAt

/-- Paper eq. (56): the finite free entropy is concave along a dilation. No hypothesis on `n`:
below degree two all three terms vanish. -/
theorem entropy_concave (hα : Function.Injective α) (hβ : Function.Injective β)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * entropy α + b * entropy β ≤ entropy (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) := by
  rcases le_or_gt n 1 with hn | hn
  · simp [entropy_of_le_one hn]
  have h0 : 0 ≤ entropyDefect a b α β 0 := by
    refine le_of_tendsto (tendsto_entropyDefect_atTop hn hab α β) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with σ hσ
    exact antitoneOn_entropyDefect hα hβ ha hb hab (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 hσ) hσ
  rw [entropyDefect_zero] at h0
  linarith

/-- Paper Theorem 4.3: equality in the entropy concavity inequality holds exactly when the two
inputs are translated Hermite polynomials of the same parameter. -/
theorem entropy_concave_eq_iff (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * entropy α + b * entropy β = entropy (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) ↔
      ∃ τ : ℝ, 0 < τ ∧ IsHermiteRoots α τ ∧ IsHermiteRoots β τ := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro h
    -- the defect starts at `0`, is antitone, and tends to `0`: it vanishes identically
    have hG0 : entropyDefect a b α β 0 = 0 := by rw [entropyDefect_zero]; linarith
    have hanti := antitoneOn_entropyDefect hα hβ ha hb hab
    have hlim := tendsto_entropyDefect_atTop hn hab α β
    have hzero : ∀ σ : ℝ, 0 < σ → entropyDefect a b α β σ = 0 := fun σ hσ ↦ by
      refine le_antisymm ?_ ?_
      · rw [← hG0]
        exact hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hσ.le) hσ.le
      · refine le_of_tendsto hlim ?_
        filter_upwards [eventually_ge_atTop σ] with σ' hσ'
        exact hanti (Set.mem_Ici.2 hσ.le) (Set.mem_Ici.2 (hσ.le.trans hσ')) hσ'
    -- hence its derivative vanishes at every positive time; take `σ = 1`
    have hev : entropyDefect a b α β =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with σ hσ
      exact hzero σ hσ
    have hd := (hasDerivAt_entropyDefect one_pos a b α β).unique
      ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
    have hαs : Function.Injective (heatFlow α 1) := injective_heatFlow α one_pos
    have hβs : Function.Injective (heatFlow β 1) := injective_heatFlow β one_pos
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have h2 : ((n : ℝ) - 1) / 2 *
        (fisherInfo (heatFlow (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) 1)
          - a * fisherInfo (heatFlow α 1) - b * fisherInfo (heatFlow β 1)) = 0 := by
      linear_combination hd
    have h3 := (mul_eq_zero.1 h2).resolve_left (div_pos hn1 two_pos).ne'
    have heq : fisherInfo (rootMap (Real.sqrt a • heatFlow α 1) (Real.sqrt b • heatFlow β 1))
        = a * fisherInfo (heatFlow α 1) + b * fisherInfo (heatFlow β 1) := by
      rw [← heatFlow_rootMap_sqrt_smul ha.le hb.le hab zero_le_one]
      linarith
    obtain ⟨τ, hτ, hHa, hHb⟩ :=
      (fisherInfo_rootMap_sqrt_smul_eq_iff hn hαs hβs ha hb hab).1 heq
    have hHa' := hHa.of_heatFlow zero_le_one
    have hHb' := hHb.of_heatFlow zero_le_one
    exact ⟨τ - 1, hHa'.pos hα hn, hHa', hHb'⟩
  · rintro ⟨τ, hτ, hHa, hHb⟩
    have hsa : (0 : ℝ) < Real.sqrt a := Real.sqrt_pos.2 ha
    have hsb : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.2 hb
    have hHρ : IsHermiteRoots (rootMap (Real.sqrt a • α) (Real.sqrt b • β)) τ := by
      have h1 : IsHermiteRoots (Real.sqrt a • α) (a * τ) := by
        rw [isHermiteRoots_smul_iff hsa (by positivity), Real.sq_sqrt ha.le,
          mul_div_cancel_left₀ _ ha.ne']
        exact hHa
      have h2 : IsHermiteRoots (Real.sqrt b • β) (b * τ) := by
        rw [isHermiteRoots_smul_iff hsb (by positivity), Real.sq_sqrt hb.le,
          mul_div_cancel_left₀ _ hb.ne']
        exact hHb
      have h3 := isHermiteRoots_rootMap h1 h2
      rwa [show a * τ + b * τ = τ from by linear_combination τ * hab] at h3
    rw [hHa.entropy_eq hτ hn, hHb.entropy_eq hτ hn, hHρ.entropy_eq hτ hn]
    linear_combination (entropy (sortedRoots n (heatPoly n 1)) + Real.log τ / 2) * hab

end FiniteFree
