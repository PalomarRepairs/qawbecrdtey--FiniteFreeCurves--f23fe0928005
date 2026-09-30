module

public import FiniteFreeCurves.Tangent.Branches
public import FiniteFreeCurves.Score.Information

@[expose] public section

/-!
# Paper Proposition 6.3: the discriminant at a collision

Book, ch. 15. Along the affine family `h_ε = P_{α+εu} ⊞[n] P_{β+εv}`, the product of
the squared root gaps vanishes to order exactly

  `M = ∑_ℓ r_ℓ (r_ℓ - 1)`

at `ε = 0`, with leading coefficient

  `D_* = ∏_ℓ Disc(Q_ℓ) · ∏_{ℓ < j} |c_ℓ - c_j|^{2 r_ℓ r_j} > 0`.

Both constants are written here as *single* products over the ordered pairs `(i, j)`, `i ≠ j`,
of output roots: `M` counts the pairs inside a cluster (`collisionPairs`), and `D_*` takes the
gap of the two branch velocities for such a pair and the gap of the two roots otherwise
(`collisionConst`). That is the same number: the pairs inside the cluster `ℓ` contribute
`Disc(Q_ℓ)` — the paper's discriminant of `Q_ℓ` is the product of its squared root gaps,
i.e. `gapDisc` of its root vector — and the `2 r_ℓ r_j` pairs across two clusters contribute
`|c_ℓ - c_j|^{2 r_ℓ r_j}`. Writing them this way needs neither an enumeration of the clusters
nor the uniqueness of the atom pair producing each of them.

Nothing here is asymptotic in the sense of `O(·)`: the statement is a limit (`tendsto_gapDisc_div`),
which is what "`ε^{-M} Disc(h_ε)` extends continuously to `0` with value `D_*`" says, and it is all
that the information asymptotics of `Tangent/Information.lean` consume. The paper's stronger
"`d_reg` is a polynomial" would need the discriminant as a polynomial in the coefficients, which is
Mathlib's `Polynomial.discr`; this library's discriminant is the gap product `gapDisc`, and the
identity between the two is not stated (book, ch. 7).

The limit is stated over `|ε| ^ M` rather than the paper's `ε ^ M`; the two agree because `M`
is even (`even_collisionPairs`), and `|ε|` is what the logarithm of Corollary 6.4 wants.

`M` sees only which coordinates agree, so it is unchanged by a permutation and by a nonzero dilation
of the configuration (`collisionPairs_comp_perm`, `collisionPairs_smul`), hence by a nonzero
dilation of the roots of a polynomial (`collisionPairs_sortedRoots_scaleRoots`). That is what makes
the collision proportion of `Geometry/EntropyCriterion.lean` a *projective* invariant of the
velocity.
-/

open Polynomial Filter Finset Topology

namespace FiniteFree

variable {n : ℕ} {α β u v : Fin n → ℝ} {x : Fin n → ℝ → ℝ} {lam : Fin n → ℝ}

/-! ### The two constants of paper eq. (75) -/

/-- Paper eq. (75): `M = ∑_ℓ r_ℓ(r_ℓ - 1)`, the number of ordered pairs of coordinates of `γ`
that agree, written as a sum over the coordinates rather than over the clusters. -/
noncomputable def collisionPairs (γ : Fin n → ℝ) : ℕ := ∑ i, #{j ∈ univ.erase i | γ i = γ j}

/-- Paper eq. (75): `D_*`, as one product over the ordered pairs `i ≠ j`. A pair inside a
cluster contributes the gap of the two branch velocities, a pair across two clusters the gap of
the two roots. -/
noncomputable def collisionConst (γ lam : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, |if γ i = γ j then lam i - lam j else γ i - γ j|

/-- Paper Proposition 6.3: `M` is even, since the ordered pairs it counts come in swapped
couples. -/
theorem even_collisionPairs (γ : Fin n → ℝ) : Even (collisionPairs γ) := by
  set A : ℕ := ∑ i, ∑ j ∈ univ.erase i, if γ i = γ j ∧ i < j then 1 else 0 with hA
  refine ⟨A, ?_⟩
  have hsplit : collisionPairs γ =
      (∑ i, ∑ j ∈ univ.erase i, if γ i = γ j ∧ i < j then 1 else 0) +
        ∑ i, ∑ j ∈ univ.erase i, if γ i = γ j ∧ j < i then 1 else 0 := by
    rw [collisionPairs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.2 h.le]
    · exact absurd h.symm (ne_of_mem_erase hj)
    · simp [h, not_lt.2 h.le]
  have hswap : (∑ i, ∑ j ∈ univ.erase i, if γ i = γ j ∧ j < i then 1 else 0) = A :=
    calc (∑ i, ∑ j ∈ univ.erase i, if γ i = γ j ∧ j < i then 1 else 0)
        = ∑ j, ∑ i ∈ univ.erase j, if γ i = γ j ∧ j < i then 1 else 0 :=
          Finset.sum_comm' (by simp [eq_comm])
      _ = A := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          simp only [@eq_comm ℝ (γ j) (γ i)]
  rw [hsplit, hswap]

/-- `M` depends only on the partition of the indices that the configuration induces. -/
theorem collisionPairs_congr {γ δ : Fin n → ℝ} (h : ∀ i j, γ i = γ j ↔ δ i = δ j) :
    collisionPairs γ = collisionPairs δ :=
  Finset.sum_congr rfl fun i _ ↦ congrArg _ (Finset.filter_congr fun j _ ↦ by rw [h i j])

/-- `M` is invariant under a permutation of the coordinates. -/
theorem collisionPairs_comp_perm (γ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    collisionPairs (γ ∘ σ) = collisionPairs γ := by
  refine Fintype.sum_equiv σ _ _ fun i ↦ Finset.card_equiv σ fun j ↦ ?_
  simp [σ.injective.eq_iff, and_comm]

/-- `M` is invariant under a nonzero dilation of the configuration. -/
theorem collisionPairs_smul {c : ℝ} (hc : c ≠ 0) (γ : Fin n → ℝ) :
    collisionPairs (c • γ) = collisionPairs γ :=
  collisionPairs_congr fun i j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_right_inj' hc

/-- `M` is invariant under a nonzero dilation of the roots of a monic real-rooted polynomial:
the sorted roots of `p.scaleRoots c` are those of `p`, scaled and permuted. This is what makes
the collision proportion of `Geometry/EntropyCriterion.lean` a projective invariant. -/
theorem collisionPairs_sortedRoots_scaleRoots {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = n)
    (hr : RealRooted p) {c : ℝ} (hc : c ≠ 0) :
    collisionPairs (sortedRoots n (p.scaleRoots c)) = collisionPairs (sortedRoots n p) := by
  have hscale : p.scaleRoots c = rootPoly (c • sortedRoots n p) := by
    conv_lhs => rw [← rootPoly_sortedRoots hm hd hr]
    rw [scaleRoots_rootPoly]
  rw [hscale, sortedRoots_rootPoly_comp_sort, collisionPairs_comp_perm, collisionPairs_smul hc]

/-- `D_*` is positive: inside a cluster the two branch velocities differ, across two clusters
the two roots do. -/
theorem collisionConst_pos (hb : IsBranchData α β u v x lam) :
    0 < collisionConst (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) lam := by
  refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ abs_pos.2 ?_
  have hij : j ≠ i := ne_of_mem_erase hj
  split_ifs with h
  · exact sub_ne_zero.2 (hb.slope_ne i j hij.symm h)
  · exact sub_ne_zero.2 h

/-! ### The limit -/

/-- Paper Proposition 6.3: the product of the root gaps of the fiber vanishes to order exactly
`M` at `ε = 0`, with leading coefficient `D_*`. -/
theorem tendsto_gapDisc_div (hb : IsBranchData α β u v x lam) :
    Tendsto (fun ε ↦ gapDisc (sortedRoots n (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))) /
        |ε| ^ collisionPairs (sortedRoots n (rootPoly α ⊞[n] rootPoly β)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (collisionConst (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) lam)) := by
  set γ := sortedRoots n (rootPoly α ⊞[n] rootPoly β) with hγdef
  have hx0 : ∀ k : Fin n, x k 0 = γ k := fun k ↦ hb.apply_zero k
  -- the quotient of a gap by `ε` inside a cluster, the gap itself across clusters
  obtain ⟨f, hf⟩ : ∃ f : Fin n → Fin n → ℝ → ℝ, ∀ i j ε,
      f i j ε = if γ i = γ j then (x i ε - x j ε) / ε else x i ε - x j ε :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hlim : ∀ i j : Fin n, Tendsto (fun ε ↦ |f i j ε|) (𝓝[≠] (0 : ℝ))
      (𝓝 |if γ i = γ j then lam i - lam j else γ i - γ j|) := by
    intro i j
    refine Filter.Tendsto.abs (Filter.Tendsto.congr (fun ε ↦ (hf i j ε).symm) ?_)
    by_cases hg : γ i = γ j
    · simpa only [ite_eq_left hg] using hb.tendsto_sub_div i j hg
    · simpa only [ite_eq_right hg] using hb.tendsto_sub i j
  have hprod : Tendsto (fun ε ↦ ∏ i, ∏ j ∈ univ.erase i, |f i j ε|) (𝓝[≠] (0 : ℝ))
      (𝓝 (collisionConst γ lam)) :=
    tendsto_finsetProd _ fun i _ ↦ tendsto_finsetProd _ fun j _ ↦ hlim i j
  refine hprod.congr' ?_
  filter_upwards [hb.eventually_sortedRoots_eq, self_mem_nhdsWithin] with ε hs hε0
  have hε : ε ≠ 0 := hε0
  have hgap : gapDisc (sortedRoots n (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))) =
      ∏ i, ∏ j ∈ univ.erase i, |x i ε - x j ε| := by
    rw [hs, gapDisc_comp_perm, gapDisc]
  have hfac : ∀ i j : Fin n,
      |x i ε - x j ε| = |if γ i = γ j then ε else 1| * |f i j ε| := fun i j ↦ by
    rw [← abs_mul, hf]
    split_ifs with h
    · rw [mul_div_cancel₀ _ hε]
    · rw [one_mul]
  have hpow : ∀ i : Fin n, ∏ j ∈ univ.erase i, |if γ i = γ j then ε else 1| =
      |ε| ^ #{j ∈ univ.erase i | γ i = γ j} := fun i ↦ by
    rw [Finset.prod_congr rfl (fun j _ ↦ show |if γ i = γ j then ε else 1| =
      if γ i = γ j then |ε| else 1 by split_ifs <;> simp), ← Finset.prod_filter,
      Finset.prod_const]
  have hstep : ∏ i, ∏ j ∈ univ.erase i, |x i ε - x j ε| =
      |ε| ^ collisionPairs γ * ∏ i, ∏ j ∈ univ.erase i, |f i j ε| := by
    rw [collisionPairs, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← hpow i, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ hfac i j
  rw [hgap, hstep, mul_comm (|ε| ^ collisionPairs γ), mul_div_assoc,
    div_self (pow_ne_zero _ (abs_ne_zero.2 hε)), mul_one]

/-- Paper eq. (76) in the paper's normalization: `M` is even, so the limit may equally be taken
over `ε ^ M`. -/
theorem tendsto_gapDisc_div_pow (hb : IsBranchData α β u v x lam) :
    Tendsto (fun ε ↦ gapDisc (sortedRoots n (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))) /
        ε ^ collisionPairs (sortedRoots n (rootPoly α ⊞[n] rootPoly β)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (collisionConst (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) lam)) := by
  refine (tendsto_gapDisc_div hb).congr fun ε ↦ ?_
  rw [(even_collisionPairs (sortedRoots n (rootPoly α ⊞[n] rootPoly β))).pow_abs]

end FiniteFree
