module

public import FiniteFreeCurves.Tangent.Discriminant

@[expose] public section

/-!
# Paper Corollary 6.4: localization of information at a collision

Book chapter 10 §2.2. With `M` and `D_*` as in Proposition 6.3 and `θ = M/(n(n-1))`, the three
information quantities of the fiber `h_ε` behave as follows when `ε → 0`:

* the entropy diverges at the rate `θ`, and `χ - θ log|ε|` converges to `log D_* / (n(n-1))`
  (`tendsto_entropy_sub`, paper eq. (77));
* the entropy power vanishes at the rate `2θ`, and `|ε|^{-2θ} 𝒩` converges to
  `D_*^{2/(n(n-1))}` (`tendsto_entropyPower_mul`, paper eq. (78)); this is the exponential of
  the previous statement;
* the Fisher information blows up like `ε^{-2}`, and `ε² Φ` converges to
  `K = 4/(n(n-1)²) ∑_ℓ ‖s(λ_ℓ)‖²` (`tendsto_fisherInfo_mul`, paper eq. (80)), which is positive
  as soon as some root of `h₀` is repeated (`collisionFisher_pos`).

The paper's two normalizations are visible in the two constants, and the contrast it insists on
is the shape of the definitions here: `collisionConst` runs over *all* pairs of roots, so a
cluster that does not collide still shifts the entropy through its distances to the others,
while `collisionScore` keeps only the pairs inside one cluster, so such a cluster contributes
nothing to `K`.

The paper's "extends real analytically through zero" is stated here as the limit, which is what
Proposition 6.3 supplies and what the statements need; and `|ε|^{-2θ}` is a real power, so no
evenness of `M` is used.

`K > 0` is the radial identity of paper eq. (51) restricted to one cluster: pairing `(i, j)`
with `(j, i)` inside a cluster gives `∑ᵢ λᵢ s_loc(λ)ᵢ = M/2` (`sum_mul_collisionScore`), so the
local score cannot vanish identically once two roots collide. The argument is the one of
`inner_score_self` (`Score/Def.lean`) with the off-cluster pairs discarded; it is not a
corollary of that lemma, because a cluster is a subset of `Fin n` and not a `Fin r`.
-/

open Polynomial Filter Finset Topology Real

namespace FiniteFree

variable {n : ℕ} {α β u v : Fin n → ℝ} {x : Fin n → ℝ → ℝ} {lam : Fin n → ℝ}

/-! ### The three constants of paper eq. (77)–(80) -/

/-- Paper Corollary 6.4: the divergence rate `θ = M/(n(n-1))` of the entropy at a collision. -/
noncomputable def collisionRate (γ : Fin n → ℝ) : ℝ :=
  (collisionPairs γ : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))

/-- Paper eq. (80): the score of the `i`-th branch velocity *inside its own cluster*; the
paper's `s(λ_ℓ)_a`. The branches of the other clusters are discarded, which is exactly the
localization the corollary asserts. -/
noncomputable def collisionScore (γ lam : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ univ.erase i, if γ i = γ j then (lam i - lam j)⁻¹ else 0

/-- Paper eq. (80): `K = 4/(n(n-1)²) ∑_ℓ ‖s(λ_ℓ)‖²`, the limit of `ε² Φₙ(h_ε)`. -/
noncomputable def collisionFisher (γ lam : Fin n → ℝ) : ℝ :=
  4 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) * ∑ i, collisionScore γ lam i ^ 2

/-! ### Entropy and entropy power -/

/-- Paper eq. (77): the entropy of the fiber diverges at the rate `θ = M/(n(n-1))`, and its
regular part converges to `log D_* / (n(n-1))`. -/
theorem tendsto_entropy_sub (hb : IsBranchData α β u v x lam) :
    Tendsto (fun ε ↦ entropy (sortedRoots n (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))) -
        collisionRate (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) * log |ε|)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (log (collisionConst (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) lam) /
        ((n : ℝ) * ((n : ℝ) - 1)))) := by
  set γ := sortedRoots n (rootPoly α ⊞[n] rootPoly β) with hγdef
  have hD := collisionConst_pos hb
  have hlog : Tendsto (fun ε ↦ log (gapDisc (sortedRoots n
      (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))) / |ε| ^ collisionPairs γ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (log (collisionConst γ lam))) :=
    ((Real.continuousAt_log hD.ne').tendsto).comp (tendsto_gapDisc_div hb)
  refine (hlog.div_const ((n : ℝ) * ((n : ℝ) - 1))).congr' ?_
  filter_upwards [hb.eventually_injective_sortedRoots, self_mem_nhdsWithin] with ε hinj' hε0
  have hε : ε ≠ 0 := hε0
  have hg0 : gapDisc (sortedRoots n (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))) ≠ 0 :=
    (gapDisc_pos hinj').ne'
  rw [entropy_eq_log_gapDisc hinj', collisionRate,
    Real.log_div hg0 (pow_ne_zero _ (abs_ne_zero.2 hε)), Real.log_pow]
  ring

/-- Paper eq. (78): the entropy power of the fiber vanishes at the rate `2θ`, with
`|ε|^{-2θ} 𝒩ₙ(h_ε) → D_*^{2/(n(n-1))}`. -/
theorem tendsto_entropyPower_mul (hb : IsBranchData α β u v x lam) :
    Tendsto (fun ε ↦ |ε| ^ (-(2 * collisionRate (sortedRoots n (rootPoly α ⊞[n] rootPoly β)))) *
        entropyPower (sortedRoots n (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (collisionConst (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) lam ^
        (2 / ((n : ℝ) * ((n : ℝ) - 1))))) := by
  set γ := sortedRoots n (rootPoly α ⊞[n] rootPoly β) with hγdef
  have hD := collisionConst_pos hb
  have hval : collisionConst γ lam ^ (2 / ((n : ℝ) * ((n : ℝ) - 1))) =
      exp (2 * (log (collisionConst γ lam) / ((n : ℝ) * ((n : ℝ) - 1)))) := by
    rw [Real.rpow_def_of_pos hD]
    congr 1
    ring
  rw [hval]
  refine ((Real.continuous_exp.tendsto _).comp
    ((tendsto_entropy_sub hb).const_mul 2)).congr' ?_
  filter_upwards [hb.eventually_injective_sortedRoots, self_mem_nhdsWithin] with ε hinj' hε0
  have hε : ε ≠ 0 := hε0
  rw [Function.comp_apply, entropyPower_eq_exp hinj', Real.rpow_def_of_pos (abs_pos.2 hε),
    ← Real.exp_add]
  congr 1
  ring

/-! ### Fisher information -/

/-- The scaled score of a branch converges to its score inside its own cluster: the gaps to the
other clusters are bounded, so they disappear after multiplication by `ε`. -/
theorem tendsto_mul_score (hb : IsBranchData α β u v x lam) (i : Fin n) :
    Tendsto (fun ε ↦ ε * score (fun k ↦ x k ε) i) (𝓝[≠] (0 : ℝ))
      (𝓝 (collisionScore (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) lam i)) := by
  set γ := sortedRoots n (rootPoly α ⊞[n] rootPoly β) with hγdef
  refine Tendsto.congr (fun ε ↦ by rw [score_apply, mul_sum])
    (tendsto_finsetSum _ fun j hj ↦ ?_)
  by_cases hg : γ i = γ j
  · have hne : lam i - lam j ≠ 0 := sub_ne_zero.2 (hb.slope_ne i j (ne_of_mem_erase hj).symm hg)
    rw [ite_eq_left hg]
    refine Tendsto.congr (fun ε ↦ ?_) ((hb.tendsto_sub_div i j hg).inv₀ hne)
    rw [inv_div, div_eq_mul_inv]
  · have hne : γ i - γ j ≠ 0 := sub_ne_zero.2 hg
    have h0 : Tendsto (fun ε : ℝ ↦ ε * (x i ε - x j ε)⁻¹) (𝓝[≠] (0 : ℝ))
        (𝓝 (0 * (γ i - γ j)⁻¹)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).mul ((hb.tendsto_sub i j).inv₀ hne)
    rw [ite_eq_right hg]
    simpa using h0

/-- Paper eq. (80): `ε² Φₙ(h_ε) → K`. -/
theorem tendsto_fisherInfo_mul (hb : IsBranchData α β u v x lam) :
    Tendsto (fun ε ↦ ε ^ 2 *
        fisherInfo (sortedRoots n (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (collisionFisher (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) lam)) := by
  set γ := sortedRoots n (rootPoly α ⊞[n] rootPoly β) with hγdef
  have hsum : Tendsto (fun ε ↦ 4 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) *
      ∑ i, (ε * score (fun k ↦ x k ε) i) ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (collisionFisher γ lam)) :=
    Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ ↦ (tendsto_mul_score hb i).pow 2)
  refine hsum.congr' ?_
  filter_upwards [hb.eventually_sortedRoots_eq] with ε hs
  have hperm : fisherInfo (sortedRoots n (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))) =
      fisherInfo (fun k ↦ x k ε) := by
    rw [hs, fisherInfo_comp_perm]
  rw [hperm, fisherInfo, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Positivity of the Fisher coefficient -/

/-- The radial identity of paper eq. (51) inside the clusters:
`∑ᵢ λᵢ s_loc(λ)ᵢ = M/2`, by pairing `(i, j)` with `(j, i)`. -/
theorem sum_mul_collisionScore (hb : IsBranchData α β u v x lam) :
    ∑ i, lam i * collisionScore (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) lam i =
      (collisionPairs (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) : ℝ) / 2 := by
  set γ := sortedRoots n (rootPoly α ⊞[n] rootPoly β) with hγdef
  have key : ∀ i j : Fin n, j ≠ i →
      (if γ i = γ j then lam i * (lam i - lam j)⁻¹ else 0) +
        (if γ j = γ i then lam j * (lam j - lam i)⁻¹ else 0) =
      if γ i = γ j then (1 : ℝ) else 0 := by
    intro i j hij
    by_cases hg : γ i = γ j
    · have h1 : lam i - lam j ≠ 0 := sub_ne_zero.2 (hb.slope_ne i j hij.symm hg)
      have h2 : lam j - lam i ≠ 0 := sub_ne_zero.2 (hb.slope_ne j i hij hg.symm)
      rw [ite_eq_left hg, ite_eq_left hg.symm, ite_eq_left hg]
      field_simp
      ring
    · rw [ite_eq_right hg, ite_eq_right fun h ↦ hg h.symm, ite_eq_right hg, add_zero]
  have h2 : 2 * ∑ i, lam i * collisionScore γ lam i =
      ∑ i : Fin n, ∑ j ∈ univ.erase i, if γ i = γ j then (1 : ℝ) else 0 := by
    calc 2 * ∑ i, lam i * collisionScore γ lam i
        = (∑ i, ∑ j ∈ univ.erase i, if γ i = γ j then lam i * (lam i - lam j)⁻¹ else 0) +
            ∑ i, ∑ j ∈ univ.erase i, if γ i = γ j then lam i * (lam i - lam j)⁻¹ else 0 := by
          rw [two_mul]
          simp only [collisionScore, mul_sum, mul_ite, mul_zero]
      _ = (∑ i, ∑ j ∈ univ.erase i, if γ i = γ j then lam i * (lam i - lam j)⁻¹ else 0) +
            ∑ i, ∑ j ∈ univ.erase i, if γ j = γ i then lam j * (lam j - lam i)⁻¹ else 0 := by
          congr 1
          exact Finset.sum_comm' (by simp [eq_comm])
      _ = ∑ i, ∑ j ∈ univ.erase i,
            ((if γ i = γ j then lam i * (lam i - lam j)⁻¹ else 0) +
              if γ j = γ i then lam j * (lam j - lam i)⁻¹ else 0) := by
          simp [sum_add_distrib]
      _ = ∑ i : Fin n, ∑ j ∈ univ.erase i, if γ i = γ j then (1 : ℝ) else 0 :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ key i j (ne_of_mem_erase hj)
  have h3 : (∑ i : Fin n, ∑ j ∈ univ.erase i, if γ i = γ j then (1 : ℝ) else 0) =
      (collisionPairs γ : ℝ) := by
    rw [collisionPairs]
    push_cast
    exact sum_congr rfl fun i _ ↦ by rw [card_filter]; push_cast; rfl
  rw [h3] at h2
  linarith

/-- The colliding pairs are counted by `M`: there is one exactly when two roots of `h₀`
agree. -/
theorem collisionPairs_pos_iff (γ : Fin n → ℝ) :
    0 < collisionPairs γ ↔ ¬ Function.Injective γ := by
  rw [collisionPairs, Nat.pos_iff_ne_zero, Ne, Finset.sum_eq_zero_iff, not_iff_not]
  constructor
  · intro h i j hij
    by_contra hne
    have hz := h i (mem_univ i)
    rw [card_eq_zero, eq_empty_iff_forall_notMem] at hz
    exact hz j (mem_filter.2 ⟨mem_erase.2 ⟨Ne.symm hne, mem_univ j⟩, hij⟩)
  · intro hinj i _
    refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun j hj ↦ ?_)
    simp only [mem_filter] at hj
    exact ne_of_mem_erase hj.1 (hinj hj.2.symm)

/-- Paper Corollary 6.4: `K > 0` as soon as some root of `h₀` is repeated. -/
theorem collisionFisher_pos (hb : IsBranchData α β u v x lam)
    (h : ¬ Function.Injective (sortedRoots n (rootPoly α ⊞[n] rootPoly β))) :
    0 < collisionFisher (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) lam := by
  set γ := sortedRoots n (rootPoly α ⊞[n] rootPoly β) with hγdef
  have hM : 0 < collisionPairs γ := (collisionPairs_pos_iff γ).2 h
  have hn : 2 ≤ n := by
    rw [Function.Injective] at h
    push Not at h
    obtain ⟨i, j, -, hne⟩ := h
    have hcard := Fintype.one_lt_card_iff_nontrivial.2 (⟨⟨i, j, hne⟩⟩ : Nontrivial (Fin n))
    rw [Fintype.card_fin] at hcard
    lia
  have hne : collisionScore γ lam ≠ 0 := by
    intro h0
    have := sum_mul_collisionScore hb
    rw [h0] at this
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
    have hpos : (0 : ℝ) < (collisionPairs γ : ℝ) / 2 :=
      div_pos (Nat.cast_pos.2 hM) two_pos
    linarith
  exact mul_pos (fisherInfo_const_pos hn) (Fintype.sum_sq_pos_of_ne_zero hne)

end FiniteFree
