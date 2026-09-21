module

public import FiniteFreeCurves.Contraction.Jacobian
public import ToMathlib.Algebra.BigOperators.Group.Finset.Basic
public import ToMathlib.Analysis.Convex.DoublyStochasticMatrix

@[expose] public section

/-!
# Strict centered root transport

Paper Theorem 5.3, book §9.2.2: convolution by a fixed monic real-rooted `q` of degree `n`
strictly contracts the centered root distance

  `d₂(r, r̃) = ‖r° - r̃°‖₂`   (`centeredDist`)

between increasing simple root vectors that differ modulo translation, if and only if `q` is not
a point mass.

The route is the paper's, with two simplifications. Both endpoints are first centered, which is
free because `d₂` only sees the centerings (`centeredDist_rootMap_eq`, from the translation
covariance `rootMap_add_const`); the segment `αₜ = (1-t) α° + t α̃°` then stays in the ordered
simple chamber, and `E_t = D₁Ω(αₜ, β)` is positive doubly stochastic by paper Theorem 5.1, so
`‖E_t v‖₂ < ‖v‖₂` for `v = α̃° - α°` by strict Jensen for `x ↦ x²`.

The book's `leannote` planned Mathlib's mean value inequality
`Convex.norm_image_sub_le_of_norm_fderiv_le` together with a compactness argument for the
constant `κ < 1`. Neither is used: `Fin n → ℝ` carries the **sup** norm in Mathlib, not the
Euclidean one, and the compactness step would also need the continuity of `t ↦ E_t`. Instead the
path is paired with the *fixed* vector `e = Ω(α̃°, β) - Ω(α°, β)`, so that

  `ψ t = ⟨Ω(αₜ, β), e⟩`

is a real function of a real variable with `ψ' t = ⟨E_t v, e⟩ ≤ ‖E_t v‖₂ ‖e‖₂ < ‖v‖₂ ‖e‖₂ =: M`
(Cauchy–Schwarz, `Real.sum_mul_le_sqrt_mul_sqrt`, and strict Jensen). Then `t ↦ M t - ψ t` has
positive derivative on `(0, 1)` and is continuous on `[0, 1]`, hence strictly increasing
(`strictMonoOn_of_deriv_pos`), so `‖e‖₂² = ψ 1 - ψ 0 < M` and `‖e‖₂ < ‖v‖₂`. No integral, no
compactness, no continuity of the Jacobian.

The point-mass half is `centeredDist_rootMap_const`: convolution with `(x - b)ⁿ` is translation
by `b`, which preserves every centered distance. As in `Contraction/Score.lean` no hypothesis
`2 ≤ n` is needed.
-/

open Polynomial Finset Matrix Set
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ}

/-! ### The centered root distance -/

/-- The centered root distance `d₂(r, r̃) = ‖r° - r̃°‖₂` of paper Section 5. It removes
translations, and is `√n` times the quadratic Wasserstein distance between the centered
empirical measures — a remark of the paper that plays no role here and is not formalized. -/
noncomputable def centeredDist (r r' : Fin n → ℝ) : ℝ :=
  euclidNorm (Fintype.balance r - Fintype.balance r')

/-- Only the centerings of the two arguments matter. -/
theorem centeredDist_congr {r r' s s' : Fin n → ℝ} (h : Fintype.balance r = Fintype.balance s)
    (h' : Fintype.balance r' = Fintype.balance s') : centeredDist r r' = centeredDist s s' := by
  unfold centeredDist
  rw [h, h']

/-- When the two vectors have the same mean the centerings cancel. -/
theorem centeredDist_eq_of_expect_eq {r r' : Fin n → ℝ} (h : (𝔼 i, r i) = 𝔼 i, r' i) :
    centeredDist r r' = Real.sqrt (∑ i, (r i - r' i) ^ 2) := by
  rw [centeredDist, euclidNorm_sub]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    simp only [Fintype.balance_apply, h]
    ring)

/-- The centered output distance is the plain Euclidean distance between the outputs of the
*centered* inputs: those two outputs have the same mean `β̄`. -/
theorem centeredDist_rootMap_eq (α α' β : Fin n → ℝ) :
    centeredDist (rootMap α β) (rootMap α' β) = Real.sqrt
      (∑ i, (rootMap (Fintype.balance α) β i - rootMap (Fintype.balance α') β i) ^ 2) := by
  rw [centeredDist_congr (balance_rootMap_balance α β).symm (balance_rootMap_balance α' β).symm,
    centeredDist_eq_of_expect_eq]
  rw [expect_rootMap, expect_rootMap, Fintype.expect_balance, Fintype.expect_balance]

/-! ### Paper Theorem 5.3 -/

variable {α α' β : Fin n → ℝ}

/-- Paper Theorem 5.3, the strict half: convolution with a factor that is not a point mass
strictly contracts the centered root distance between increasing simple configurations that
differ modulo translation. -/
theorem centeredDist_rootMap_lt (hα : StrictMono α) (hα' : StrictMono α')
    (hne : Fintype.balance α ≠ Fintype.balance α') (hβ : ¬ ∃ b : ℝ, β = fun _ ↦ b) :
    centeredDist (rootMap α β) (rootMap α' β) < centeredDist α α' := by
  set a := Fintype.balance α with ha_def
  set a' := Fintype.balance α' with ha'_def
  set v : Fin n → ℝ := fun i ↦ a' i - a i with hv_def
  -- the centered endpoints are still increasing, and `v` is nonzero with zero coordinate sum
  have ha : StrictMono a := fun i j hij ↦ by
    simpa [ha_def, Fintype.balance_apply] using hα hij
  have ha' : StrictMono a' := fun i j hij ↦ by
    simpa [ha'_def, Fintype.balance_apply] using hα' hij
  have hv0 : v ≠ 0 := fun h ↦ hne (funext fun i ↦ by
    have := congrFun h i
    simp only [hv_def, Pi.zero_apply] at this
    linarith)
  have hvsum : ∑ i, v i = 0 := by
    simp only [hv_def, ha_def, ha'_def, Finset.sum_sub_distrib, Fintype.sum_balance, sub_zero]
  have hvne : ∃ i j, v i ≠ v j := Fintype.exists_ne_of_sum_eq_zero hvsum hv0
  have hvpos : 0 < ∑ i, v i ^ 2 := Fintype.sum_sq_pos_of_ne_zero hv0
  -- the segment and its output path
  set path : ℝ → Fin n → ℝ := fun t i ↦ a i + t * v i with hpath_def
  have hpath0 : path 0 = a := funext fun i ↦ by simp [hpath_def]
  have hpath1 : path 1 = a' := funext fun i ↦ by simp [hpath_def, hv_def]
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1, StrictMono (path t) := by
    intro t ht i j hij
    have h1 : 0 < a j - a i := sub_pos.2 (ha hij)
    have h2 : 0 < a' j - a' i := sub_pos.2 (ha' hij)
    simp only [hpath_def, hv_def]
    rcases eq_or_lt_of_le ht.2 with rfl | htlt
    · linarith
    · nlinarith [ht.1, mul_nonneg ht.1 h2.le, mul_pos (show (0:ℝ) < 1 - t by linarith) h1]
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, SimpleRooted (rootPoly (path t) ⊞[n] rootPoly β) :=
    fun t ht ↦ simpleRooted_conv_of_injective_left (hmono t ht).injective β
  set g : ℝ → Fin n → ℝ := fun t ↦ rootMap (path t) β with hg_def
  -- the velocity of the output path is `E_t v`
  have hgd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (jacobianLeft (path t) β *ᵥ v) t := by
    intro t ht
    have hline := hasDerivAt_rootMap_line (hout t ht) v (0 : Fin n → ℝ)
    have h := hline.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (by simp)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp only [hg_def, Function.comp_apply, smul_zero, add_zero]
      congr 1
      funext i
      simp only [hpath_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq]
      ring
    · rw [jacobianLeft_mulVec]
      simp
  -- pair the path with the fixed vector `e`
  set e : Fin n → ℝ := fun i ↦ g 1 i - g 0 i with he_def
  have hcd : centeredDist (rootMap α β) (rootMap α' β) = Real.sqrt (∑ i, e i ^ 2) := by
    rw [centeredDist_rootMap_eq, ← ha_def, ← ha'_def]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
      simp only [he_def, hg_def, hpath0, hpath1]
      ring)
  have hcd' : centeredDist α α' = Real.sqrt (∑ i, v i ^ 2) := by
    rw [centeredDist, euclidNorm_sub, ← ha_def, ← ha'_def]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by simp only [hv_def]; ring)
  rw [hcd, hcd']
  rcases eq_or_ne e 0 with he | he
  · rw [he]
    simpa using Real.sqrt_lt_sqrt le_rfl hvpos
  -- the strict bound on the derivative of the pairing
  have hepos : 0 < Real.sqrt (∑ i, e i ^ 2) :=
    Real.sqrt_pos.2 (Fintype.sum_sq_pos_of_ne_zero he)
  set M : ℝ := Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, e i ^ 2) with hM_def
  set ψ : ℝ → ℝ := fun t ↦ ∑ i, g t i * e i with hψ_def
  have hψd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (∑ i, (jacobianLeft (path t) β *ᵥ v) i * e i) t := by
    intro t ht
    have h := HasDerivAt.sum (u := (univ : Finset (Fin n)))
      fun i _ ↦ (hasDerivAt_pi.1 (hgd t ht) i).mul_const (e i)
    rwa [Finset.sum_fn] at h
  have hlt : ∀ t ∈ Icc (0 : ℝ) 1, ∑ i, (jacobianLeft (path t) β *ᵥ v) i * e i < M := by
    intro t ht
    have hjac : ∑ i, ((jacobianLeft (path t) β *ᵥ v) i) ^ 2 < ∑ i, v i ^ 2 := by
      have := sum_lt_sum_of_mem_doublyStochastic
        (jacobianLeft_mem_doublyStochastic (hmono t ht).injective hβ)
        (jacobianLeft_pos (hmono t ht).injective hβ)
        ((Even.strictConvexOn_pow (n := 2) (by decide) two_ne_zero)) (fun _ ↦ Set.mem_univ _) hvne
      simpa using this
    calc ∑ i, (jacobianLeft (path t) β *ᵥ v) i * e i
        ≤ Real.sqrt (∑ i, ((jacobianLeft (path t) β *ᵥ v) i) ^ 2) *
            Real.sqrt (∑ i, e i ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ < M := by
          rw [hM_def]
          exact mul_lt_mul_of_pos_right
            (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hjac) hepos
  -- `t ↦ M t - ψ t` is strictly increasing on `[0, 1]`
  have hstrict : StrictMonoOn (fun t ↦ M * t - ψ t) (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · exact (((continuous_const.mul continuous_id).continuousAt).sub
        (hψd t ht).continuousAt).continuousWithinAt
    · rw [interior_Icc] at ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      have h1 : HasDerivAt (fun s : ℝ ↦ M * s) M t := by
        simpa using (hasDerivAt_id t).const_mul M
      have hd : HasDerivAt (fun s : ℝ ↦ M * s - ψ s)
          (M - ∑ i, (jacobianLeft (path t) β *ᵥ v) i * e i) t := h1.sub (hψd t ht')
      rw [hd.deriv]
      have := hlt t ht'
      linarith
  have hkey := hstrict (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
  have hψ10 : ψ 1 - ψ 0 = ∑ i, e i ^ 2 := by
    simp only [hψ_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [he_def]; ring
  have hfinal : ∑ i, e i ^ 2 < M := by simp only at hkey; linarith
  have hmul : Real.sqrt (∑ i, e i ^ 2) * Real.sqrt (∑ i, e i ^ 2) = ∑ i, e i ^ 2 :=
    Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine lt_of_mul_lt_mul_right ?_ (Real.sqrt_nonneg (∑ i, e i ^ 2))
  rw [hM_def] at hfinal
  rwa [hmul]

/-- Paper Theorem 5.3, the point-mass case: convolution with `(x - b)ⁿ` is translation by `b`,
so every centered root distance is preserved. -/
theorem centeredDist_rootMap_const (hα : Monotone α) (hα' : Monotone α') (b : ℝ) :
    centeredDist (rootMap α fun _ ↦ b) (rootMap α' fun _ ↦ b) = centeredDist α α' := by
  have key : ∀ ρ : Fin n → ℝ, Monotone ρ →
      Fintype.balance (rootMap ρ fun _ ↦ b) = Fintype.balance ρ := fun ρ hρ ↦ by
    rw [rootMap_const hρ]
    exact balance_add_const b ρ
  exact centeredDist_congr (key α hα) (key α' hα')

/-- Paper Theorem 5.3 as the paper states it: convolution by `q` strictly contracts the centered
root distance between two increasing simple configurations that differ modulo translation **if
and only if** `q` is not a point mass. -/
theorem centeredDist_rootMap_lt_iff (hα : StrictMono α) (hα' : StrictMono α')
    (hne : Fintype.balance α ≠ Fintype.balance α') :
    centeredDist (rootMap α β) (rootMap α' β) < centeredDist α α' ↔ ¬ ∃ b : ℝ, β = fun _ ↦ b := by
  refine ⟨fun h hβ ↦ ?_, centeredDist_rootMap_lt hα hα' hne⟩
  obtain ⟨b, rfl⟩ := hβ
  exact absurd (centeredDist_rootMap_const hα.monotone hα'.monotone b) h.ne

end FiniteFree
