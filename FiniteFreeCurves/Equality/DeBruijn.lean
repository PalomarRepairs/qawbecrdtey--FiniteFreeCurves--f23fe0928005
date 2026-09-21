module

public import FiniteFreeCurves.Score.Transport
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The finite free de Bruijn identity

Book §8.2.2, paper eq. (55). Along the heat flow the entropy grows at half the Fisher
information. The paper writes the flow as `p ⊞ √t ∗ Ȟₙ` with `Ȟₙ = H_{n,1/(n-1)}` the
unit-variance Hermite polynomial, so that `d/dt χ = ½ Φ`; here the flow is parametrised by the
*heat time* `σ`, with `p ⊞ H_{n,σ} = exp(-(σ/2)∂²) p` (`heatFlow`, `Score/Transport.lean`). The
two parametrisations differ by `t = (n-1)σ`, which is why the constant below is `(n-1)/2` and
not `1/2`; the paper's form is a chain-rule corollary that nothing downstream uses, so it is not
formalized.

The proof is the chain rule applied to the definition of the entropy. Each summand
`log |rᵢ - rⱼ|` of `χ` differentiates to `(r'ᵢ - r'ⱼ)/(rᵢ - rⱼ)`, and the velocity `r'` is the
score (`hasDerivAt_heatFlow_of_simpleRooted`), so

  `d/dσ χ[r(σ)] = (n(n-1))⁻¹ ∑_{i ≠ j} (sᵢ - sⱼ)/(rᵢ - rⱼ) = 2‖s‖²/(n(n-1))`,

the last step being `sum_score_sub_div_sub`: splitting the numerator and swapping `(i,j)` in the
second half turns both halves into `‖s‖²`, because `∑_{j ≠ i} (rᵢ - rⱼ)⁻¹` *is* `s(r)ᵢ`. That is
`(n-1)/2` times `Φ = 4‖s‖²/(n(n-1)²)`.

The hypothesis is that the flowed polynomial is simple, which holds at *every* positive time and
for every initial vector (`simpleRooted_heatOp_rootPoly`, the smoothing property of the heat
flow), and at `σ = 0` when the initial vector is simple. The flow itself uses Walsh and its
smoothing property uses Fujie, both proved, and nothing here uses Helton–Vinnikov: `#print
axioms` reports no `sorryAx` for any of the three declarations.
-/

open Polynomial Finset
open scoped BigOperators ContDiff

namespace FiniteFree

variable {n : ℕ}

/-- The sum behind the de Bruijn identity: `∑_{i ≠ j} (sᵢ - sⱼ)/(rᵢ - rⱼ) = 2‖s‖²`. Both
halves of the split numerator give `‖s‖²`, the second after the swap `(i, j) ↦ (j, i)`, because
`∑_{j ≠ i} (rᵢ - rⱼ)⁻¹` *is* `s(r)ᵢ`. Like `sum_score` this needs no hypothesis on `r`: both
sides are the same sum, and a collision contributes `0` to each. -/
theorem sum_score_sub_div_sub (r : Fin n → ℝ) :
    ∑ i, ∑ j ∈ univ.erase i, (score r i - score r j) / (r i - r j) = 2 * ∑ i, score r i ^ 2 := by
  have h1 : ∑ i, ∑ j ∈ univ.erase i, score r i * (r i - r j)⁻¹ = ∑ i, score r i ^ 2 :=
    sum_congr rfl fun i _ ↦ by rw [← mul_sum, ← score_apply, sq]
  have h2 : ∑ i, ∑ j ∈ univ.erase i, score r j * (r i - r j)⁻¹ = -∑ i, score r i ^ 2 := by
    calc ∑ i, ∑ j ∈ univ.erase i, score r j * (r i - r j)⁻¹
        = ∑ j, ∑ i ∈ univ.erase j, score r j * (r i - r j)⁻¹ :=
          Finset.sum_comm' (by simp [eq_comm])
      _ = ∑ j, -(score r j ^ 2) := by
          refine sum_congr rfl fun j _ ↦ ?_
          have hj : ∑ i ∈ univ.erase j, (r i - r j)⁻¹ = -score r j := by
            rw [score_apply, ← sum_neg_distrib]
            exact sum_congr rfl fun i _ ↦ by rw [neg_inv, neg_sub]
          rw [← mul_sum, hj, sq]
          ring
      _ = -∑ i, score r i ^ 2 := by rw [sum_neg_distrib]
  calc ∑ i, ∑ j ∈ univ.erase i, (score r i - score r j) / (r i - r j)
      = ∑ i, ∑ j ∈ univ.erase i, score r i * (r i - r j)⁻¹
        - ∑ i, ∑ j ∈ univ.erase i, score r j * (r i - r j)⁻¹ := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun j _ ↦ by rw [sub_div, div_eq_mul_inv, div_eq_mul_inv]
    _ = 2 * ∑ i, score r i ^ 2 := by rw [h1, h2]; ring

/-- The entropy along the heat flow is continuous at time `0` when the initial vector is
simple: the ordered roots are analytic there by the smooth-roots theorem, and the entropy is
continuous at a simple vector. This is the one place where the flow has to be controlled *at*
the degenerate end, which is why it is proved separately from the derivative above. -/
theorem continuousAt_entropy_heatFlow {r : Fin n → ℝ} (hr : Function.Injective r) :
    ContinuousAt (fun s ↦ entropy (heatFlow r s)) 0 := by
  have h0 : Function.Injective (heatFlow r 0) := by
    rw [heatFlow_zero_eq_comp_sort]
    exact hr.comp (Tuple.sort r).injective
  have hsmooth : ContDiffAt ℝ ω (heatFlow r) 0 :=
    contDiffAt_sortedRoots (P := fun s ↦ heatOp n s (rootPoly r)) (by simp)
      (fun m ↦ (contDiff_coeff_heatOp _ m).contDiffAt) (natDegree_heatOp_rootPoly r)
      (by simpa [heatOp_zero, simpleRooted_rootPoly_iff] using hr)
  exact (continuousAt_entropy h0).comp hsmooth.continuousAt

/-- Paper eq. (55), in heat time: along the heat flow the entropy grows at rate
`(n-1)/2` times the Fisher information. In the paper's time `t = (n-1)σ` the rate is `Φ/2`. -/
theorem hasDerivAt_entropy_heatFlow {r : Fin n → ℝ} {σ : ℝ}
    (hσ : SimpleRooted (heatOp n σ (rootPoly r))) :
    HasDerivAt (fun s ↦ entropy (heatFlow r s))
      (((n : ℝ) - 1) * fisherInfo (heatFlow r σ) / 2) σ := by
  have hinj : Function.Injective (heatFlow r σ) := (strictMono_heatFlow hσ).injective
  have hflow : HasDerivAt (heatFlow r) (score (heatFlow r σ)) σ :=
    hasDerivAt_heatFlow_of_simpleRooted hσ
  have hcomp : ∀ i, HasDerivAt (fun s ↦ heatFlow r s i) (score (heatFlow r σ) i) σ :=
    fun i ↦ hasDerivAt_pi.1 hflow i
  have hinner : ∀ i : Fin n, HasDerivAt
      (fun s ↦ ∑ j ∈ univ.erase i, Real.log (heatFlow r s i - heatFlow r s j))
      (∑ j ∈ univ.erase i, (score (heatFlow r σ) i - score (heatFlow r σ) j) /
        (heatFlow r σ i - heatFlow r σ j)) σ := by
    intro i
    have h := HasDerivAt.sum (u := univ.erase i) fun j hj ↦
      ((hcomp i).sub (hcomp j)).log (sub_ne_zero.2 (hinj.ne (ne_of_mem_erase hj).symm))
    rwa [Finset.sum_fn] at h
  have houter : HasDerivAt
      (fun s ↦ ∑ i, ∑ j ∈ univ.erase i, Real.log (heatFlow r s i - heatFlow r s j))
      (∑ i, ∑ j ∈ univ.erase i, (score (heatFlow r σ) i - score (heatFlow r σ) j) /
        (heatFlow r σ i - heatFlow r σ j)) σ := by
    have h := HasDerivAt.sum (u := (univ : Finset (Fin n))) fun i _ ↦ hinner i
    rwa [Finset.sum_fn] at h
  have hentropy : (fun s ↦ entropy (heatFlow r s)) = fun s ↦ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
      ∑ i, ∑ j ∈ univ.erase i, Real.log (heatFlow r s i - heatFlow r s j) := by
    funext s
    rw [entropy]
    simp only [Real.log_abs]
  have harith : ∀ S : ℝ, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * (2 * S)
      = ((n : ℝ) - 1) * (4 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) * S) / 2 := by
    intro S
    rcases eq_or_ne ((n : ℝ) * ((n : ℝ) - 1)) 0 with h0 | h0
    · rw [h0, inv_zero, zero_mul]
      rcases mul_eq_zero.1 h0 with h1 | h1 <;> rw [h1] <;> simp
    · have hn0 : (n : ℝ) ≠ 0 := fun h ↦ h0 (by rw [h]; ring)
      have hn1 : (n : ℝ) - 1 ≠ 0 := fun h ↦ h0 (by rw [h]; ring)
      field_simp
      ring
  rw [hentropy]
  refine (houter.const_mul (((n : ℝ) * ((n : ℝ) - 1))⁻¹)).congr_deriv ?_
  rw [sum_score_sub_div_sub, fisherInfo, harith]

end FiniteFree
