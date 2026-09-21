module

public import FiniteFreeCurves.Tangent.Convolution
public import FiniteFreeCurves.Tangent.Simplicity
public import FiniteFreeCurves.Polynomial.SmoothRoots

@[expose] public section

/-!
# Paper Theorem 6.1, eq. (73): the analytic branches at a collision

Book chapter 10 §1.3. When every tangent polynomial is simple-rooted — which by Lemma 6.2
(`Tangent/Simplicity.lean`) holds as soon as one fiber has simple roots — the `n` output roots
of the affine family `h_ε = P_{α+εu} ⊞[n] P_{β+εv}` are given, near `ε = 0`, by `n` analytic
branches `x i` through the roots of `h₀`, whose velocities `lam i` are distinct inside each
cluster. That is `IsBranchData`, and `exists_isBranchData` produces it.

## Two branch constructions, and why the degree drops

A root of `h₀` of multiplicity one is a simple root of a family of *constant* degree `n`, and
the implicit function theorem applies to `h_ε` itself.

A root `c` of multiplicity `ρ ≥ 2` is not simple, so nothing can be continued from `h_ε`
directly: the `ρ` roots that leave `c` do so at speed `1/ε`. The right family is the *rescaled*
one of `Tangent/Convolution.lean`, `rescaledPoly ε`, whose roots are `(x - c)/ε` and whose
value at `ε = 0` is `c_tan · Q`, simple of degree `ρ`. Its degree at `ε ≠ 0` is `n`, and at
`ε = 0` it is `ρ`: the degree *drops*, which is exactly why the smooth-roots theorem of
`Polynomial/SmoothRoots.lean` — which asks for a constant degree, so that `n` continued roots
can be seen to exhaust the roots — cannot be used, and the branches are continued one at a
time (`Polynomial.exists_contDiffAt_isRoot`, `ToMathlib/`). That they exhaust the roots is
recovered at the end, from the `n` branches together
(`rootPoly_eq_of_injective_isRoot`).

## Indexing

The `ρ` branches leaving a cluster must be matched with the `ρ` indices `i` with `γ i = c`,
injectively. The matching used is the *rank* of `i` inside its cluster,
`t i = #{j : j < i and γ j = γ i}`, which is `< ρ` and is injective on each cluster because
`γ` is sorted; the branch of `i` is the one leaving along the `t i`-th root of `Q`. The atom
pair `(a, b)` producing `c` is chosen as a function of `c`, not of `i`, so that two indices of
the same cluster get the *same* tangent polynomial; this is why the paper's uniqueness argument
for the atom pair (Proposition 6.3: two distinct pairs would need four blocks with
multiplicities summing to more than `2n`) is not needed anywhere here.

## What is *not* in the conclusion

No `z i` with `x i ε = γ i + ε · z i ε`. The consumers only ever need the limits of
`(x i ε - x j ε)/ε` inside a cluster, and that is the difference quotient of `x i - x j` at
`0`, which `hasDerivAt` already gives (`Tangent/Discriminant.lean`). Producing such a `z` for a
*singleton* cluster would need Hadamard's lemma, and it is not needed: a singleton cluster has
no pair of branches to compare.
-/

open Polynomial Filter Finset Topology
open scoped ContDiff

namespace FiniteFree

variable {n : ℕ} {α β u v : Fin n → ℝ}

/-- `n` functions that start at the points of `γ` and leave them at velocities that are
pairwise distinct wherever the starting points agree take pairwise distinct values at every
small nonzero parameter. This is the only place where the velocities are used to separate the
branches; through it the branch data determines all the roots of the nearby fibers. -/
theorem eventually_injective_of_hasDerivAt {x : Fin n → ℝ → ℝ} {lam γ : Fin n → ℝ}
    (hx0 : ∀ i, x i 0 = γ i) (hxd : ∀ i, HasDerivAt (x i) (lam i) 0)
    (hslope : ∀ i j, i ≠ j → γ i = γ j → lam i ≠ lam j) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Function.Injective fun i ↦ x i ε := by
  have hdist : ∀ i j : Fin n, i ≠ j → ∀ᶠ ε in 𝓝[≠] (0 : ℝ), x i ε ≠ x j ε := by
    intro i j hij
    by_cases hg : γ i = γ j
    · have hd : HasDerivAt (fun ε ↦ x i ε - x j ε) (lam i - lam j) 0 := (hxd i).sub (hxd j)
      have h0 : x i 0 - x j 0 = 0 := by rw [hx0 i, hx0 j, hg, sub_self]
      have hs := hasDerivAt_iff_tendsto_slope.1 hd
      filter_upwards [hs.eventually_ne (sub_ne_zero.2 (hslope i j hij hg))] with ε hε hxx
      refine hε ?_
      have hzero : x i ε - x j ε = 0 := by rw [hxx, sub_self]
      simp [slope_def_field, h0, hzero]
    · have hlim : Filter.Tendsto (fun ε ↦ x i ε - x j ε) (𝓝 (0 : ℝ)) (𝓝 (x i 0 - x j 0)) :=
        (hxd i).continuousAt.sub (hxd j).continuousAt
      have hne0 : x i 0 - x j 0 ≠ 0 := by rw [hx0 i, hx0 j]; exact sub_ne_zero.2 hg
      filter_upwards [(hlim.eventually_ne hne0).filter_mono nhdsWithin_le_nhds] with ε hε hxx
      exact hε (by rw [hxx, sub_self])
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i j : Fin n, i ≠ j → x i ε ≠ x j ε := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun ε h ↦ absurd hij h
    · exact (hdist i j hij).mono fun ε hε _ ↦ hε
  filter_upwards [h1] with ε hε i j hh
  by_contra hne
  exact hε i j hne hh

/-- The branch data of a collision (paper eq. (73)): `n` analytic functions through the roots
of `h₀ = P_α ⊞[n] P_β`, with velocities that are distinct inside each cluster and which, for
small nonzero `ε`, list all the roots of the fiber `h_ε`. -/
structure IsBranchData (α β u v : Fin n → ℝ) (x : Fin n → ℝ → ℝ) (lam : Fin n → ℝ) : Prop where
  /-- Each branch is analytic at the parameter value `0`. -/
  contDiffAt : ∀ i, ContDiffAt ℝ ω (x i) 0
  /-- At `ε = 0` the branches are at the roots of `P_α ⊞[n] P_β`. -/
  apply_zero : ∀ i, x i 0 = sortedRoots n (rootPoly α ⊞[n] rootPoly β) i
  /-- `lam i` is the velocity of the `i`-th branch. -/
  hasDerivAt : ∀ i, HasDerivAt (x i) (lam i) 0
  /-- Two branches leaving the same root leave it at different speeds. -/
  slope_ne : ∀ i j, i ≠ j → sortedRoots n (rootPoly α ⊞[n] rootPoly β) i =
    sortedRoots n (rootPoly α ⊞[n] rootPoly β) j → lam i ≠ lam j
  /-- For small nonzero `ε` the branches are exactly the roots of the fiber. -/
  eventually_rootPoly : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
    rootPoly (fun i ↦ x i ε) = rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v)

/-- The branches of a collision are pairwise distinct at every small nonzero parameter. -/
theorem IsBranchData.eventually_injective {x : Fin n → ℝ → ℝ} {lam : Fin n → ℝ}
    (hb : IsBranchData α β u v x lam) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Function.Injective fun i ↦ x i ε :=
  eventually_injective_of_hasDerivAt hb.apply_zero hb.hasDerivAt hb.slope_ne

/-- For small nonzero `ε` the sorted roots of the fiber are the branches, sorted. -/
theorem IsBranchData.eventually_sortedRoots_eq {x : Fin n → ℝ → ℝ} {lam : Fin n → ℝ}
    (hb : IsBranchData α β u v x lam) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      sortedRoots n (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v)) =
        (fun i ↦ x i ε) ∘ Tuple.sort fun i ↦ x i ε := by
  filter_upwards [hb.eventually_rootPoly] with ε hrp
  rw [← hrp, sortedRoots_rootPoly_comp_sort]

/-- For small nonzero `ε` the fiber has simple roots. -/
theorem IsBranchData.eventually_injective_sortedRoots {x : Fin n → ℝ → ℝ} {lam : Fin n → ℝ}
    (hb : IsBranchData α β u v x lam) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Function.Injective
      (sortedRoots n (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v))) := by
  filter_upwards [hb.eventually_sortedRoots_eq, hb.eventually_injective] with ε hs hinj
  rw [hs]
  exact hinj.comp (Equiv.injective _)

/-- Two branches leaving the *same* root separate at speed `ε`: the gap divided by the
parameter tends to the gap of the two velocities. -/
theorem IsBranchData.tendsto_sub_div {x : Fin n → ℝ → ℝ} {lam : Fin n → ℝ}
    (hb : IsBranchData α β u v x lam) (i j : Fin n)
    (hg : sortedRoots n (rootPoly α ⊞[n] rootPoly β) i =
      sortedRoots n (rootPoly α ⊞[n] rootPoly β) j) :
    Tendsto (fun ε ↦ (x i ε - x j ε) / ε) (𝓝[≠] (0 : ℝ)) (𝓝 (lam i - lam j)) := by
  have hd : HasDerivAt (fun ε ↦ x i ε - x j ε) (lam i - lam j) 0 :=
    (hb.hasDerivAt i).sub (hb.hasDerivAt j)
  have h0 : x i 0 - x j 0 = 0 := by rw [hb.apply_zero i, hb.apply_zero j, hg, sub_self]
  refine (hasDerivAt_iff_tendsto_slope.1 hd).congr fun ε ↦ ?_
  rw [slope_def_field]
  simp [h0]

/-- Two branches leaving *different* roots stay apart: the gap tends to the gap of the two
roots. -/
theorem IsBranchData.tendsto_sub {x : Fin n → ℝ → ℝ} {lam : Fin n → ℝ}
    (hb : IsBranchData α β u v x lam) (i j : Fin n) :
    Tendsto (fun ε ↦ x i ε - x j ε) (𝓝[≠] (0 : ℝ))
      (𝓝 (sortedRoots n (rootPoly α ⊞[n] rootPoly β) i -
        sortedRoots n (rootPoly α ⊞[n] rootPoly β) j)) := by
  have hc : Tendsto (fun ε ↦ x i ε - x j ε) (𝓝 (0 : ℝ)) (𝓝 (x i 0 - x j 0)) :=
    (hb.hasDerivAt i).continuousAt.sub (hb.hasDerivAt j).continuousAt
  rw [hb.apply_zero i, hb.apply_zero j] at hc
  exact hc.mono_left nhdsWithin_le_nhds

/-- Paper Theorem 6.1, eq. (73): if every tangent polynomial is simple-rooted, the affine
family `h_ε = P_{α+εu} ⊞[n] P_{β+εv}` has branch data at `ε = 0`. -/
theorem exists_isBranchData (hQ : ∀ a b : ℝ, SimpleRooted (tangentPoly α β u v a b)) :
    ∃ (x : Fin n → ℝ → ℝ) (lam : Fin n → ℝ), IsBranchData α β u v x lam := by
  set H : ℝ → ℝ[X] := fun ε ↦ rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v) with hHdef
  have hHm : ∀ ε, (H ε).Monic := fun ε ↦ monic_rootPoly_conv _ _
  have hHd : ∀ ε, (H ε).natDegree = n := fun ε ↦ natDegree_rootPoly_conv _ _
  have hH0 : H 0 = rootPoly α ⊞[n] rootPoly β := by simp [hHdef]
  have haff : ContDiff ℝ ω fun ε : ℝ ↦ ((α + ε • u : Fin n → ℝ), (β + ε • v : Fin n → ℝ)) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hHc : ∀ m, ContDiffAt ℝ ω (fun ε ↦ (H ε).coeff m) 0 := fun m ↦
    ((contDiff_coeff_rootPoly_conv m).comp haff).contDiffAt
  set γ := sortedRoots n (rootPoly α ⊞[n] rootPoly β) with hγdef
  have hγP : rootPoly γ = rootPoly α ⊞[n] rootPoly β := rootPoly_sortedRoots_conv α β
  have hγroot : ∀ i, (H 0).IsRoot (γ i) := fun i ↦ by
    rw [hH0, ← hγP, IsRoot.def, eval_rootPoly]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  -- the multiplicity of the cluster of a value, and the rank of an index inside its cluster
  obtain ⟨ρ, hρ⟩ : ∃ f : ℝ → ℕ, ∀ c, f c = #{j | γ j = c} := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨t, ht⟩ : ∃ f : Fin n → ℕ, ∀ i, f i = #{j | j < i ∧ γ j = γ i} := ⟨_, fun _ ↦ rfl⟩
  have hρmult : ∀ c, ρ c = (rootPoly α ⊞[n] rootPoly β).rootMultiplicity c := fun c ↦ by
    rw [hρ, ← hγP, rootMultiplicity_rootPoly]
  have hρn : ∀ c, ρ c ≤ n := fun c ↦ by
    rw [hρ]
    simpa using card_le_univ {j | γ j = c}
  have htρ : ∀ i : Fin n, t i < ρ (γ i) := fun i ↦ by
    rw [ht, hρ]
    refine card_lt_card ((ssubset_iff_of_subset fun k hk ↦ ?_).2 ⟨i, by simp, by simp⟩)
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact hk.2
  have htn : ∀ i : Fin n, t i < n := fun i ↦ (htρ i).trans_le (hρn _)
  have htlt : ∀ i j : Fin n, i < j → γ i = γ j → t i < t j := fun i j hij hg ↦ by
    rw [ht, ht]
    refine card_lt_card ((ssubset_iff_of_subset fun k hk ↦ ?_).2 ⟨i, by simp [hij, hg], by simp⟩)
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact ⟨hk.1.trans hij, hk.2.trans hg⟩
  -- an atom pair for each multiple root, chosen as a function of the root
  have hatom : ∀ c : ℝ, ∃ ab : ℝ × ℝ, 2 ≤ ρ c →
      ab.1 + ab.2 = c ∧ tangentDegree α β ab.1 ab.2 = ρ c := fun c ↦ by
    by_cases hc : 2 ≤ ρ c
    · rw [hρmult] at hc
      obtain ⟨a, b, hab, -, -, hmul⟩ := exists_atom_of_two_le_rootMultiplicity_conv
        (realRooted_rootPoly α) (realRooted_rootPoly β) (natDegree_rootPoly α)
        (natDegree_rootPoly β) (c := c) hc
      refine ⟨(a, b), fun _ ↦ ⟨hab, ?_⟩⟩
      rw [← card_block, ← card_block] at hmul
      rw [hρmult]
      simp only [tangentDegree]
      lia
    · exact ⟨(0, 0), fun h ↦ absurd h hc⟩
  choose ab hab using hatom
  obtain ⟨sl, hsl⟩ : ∃ f : Fin n → ℝ,
      ∀ i, f i = sortedRoots n (tangentPoly α β u v (ab (γ i)).1 (ab (γ i)).2) ⟨t i, htn i⟩ :=
    ⟨_, fun _ ↦ rfl⟩
  -- one branch through each root of `h₀`
  have key : ∀ i : Fin n, ∃ (xi : ℝ → ℝ) (l : ℝ),
      ContDiffAt ℝ ω xi 0 ∧ xi 0 = γ i ∧ HasDerivAt xi l 0 ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), (H ε).IsRoot (xi ε)) ∧ (2 ≤ ρ (γ i) → l = sl i) := by
    intro i
    by_cases hi : 2 ≤ ρ (γ i)
    · -- a multiple root: continue the roots of the rescaled family
      obtain ⟨habc, hdeg⟩ := hab (γ i) hi
      set a := (ab (γ i)).1
      set b := (ab (γ i)).2
      set Q := tangentPoly α β u v a b with hQdef
      set F := rescaledPoly α β u v a b with hFdef
      have hQmon : Q.Monic := tangentPoly_monic α β u v a b
      have hQdeg : Q.natDegree = ρ (γ i) := by rw [hQdef, natDegree_tangentPoly, hdeg]
      have hQcard : Q.roots.card = ρ (γ i) :=
        (hQ a b).realRooted.natDegree_eq_card_roots.symm.trans hQdeg
      have hsleq : sl i = sortedRoots (ρ (γ i)) Q ⟨t i, htρ i⟩ := by
        rw [hsl]; exact sortedRoots_mk_eq Q (htn i) (htρ i)
      have hslmem : sl i ∈ Q.roots := by
        rw [hsleq, ← univ_val_map_sortedRoots hQcard]
        exact Multiset.mem_map.2 ⟨⟨t i, htρ i⟩, by simp, rfl⟩
      have hslroot : Q.IsRoot (sl i) := (mem_roots'.1 hslmem).2
      have hslsimple : ¬ (derivative Q).IsRoot (sl i) :=
        eval_derivative_ne_zero_of_roots_nodup hQmon.ne_zero (hQ a b).nodup hslroot
      have hn : n ≤ #(block α a) + #(block β b) := by
        have : 2 ≤ tangentDegree α β a b := hdeg ▸ hi
        simp only [tangentDegree] at this
        lia
      have hF0 : F 0 = tangentConst α β a b • Q := rescaledPoly_zero α β u v a b hn
      have hc0 : tangentConst α β a b ≠ 0 := tangentConst_ne_zero α β a b
      have hFroot : (F 0).IsRoot (sl i) := by
        rw [hF0, IsRoot.def, eval_smul, smul_eq_mul, IsRoot.def.1 hslroot, mul_zero]
      have hFderiv : ¬ (derivative (F 0)).IsRoot (sl i) := by
        rw [hF0, derivative_smul, IsRoot.def, eval_smul, smul_eq_mul]
        exact mul_ne_zero hc0 hslsimple
      obtain ⟨z, hz0, hzc, hzf, hzr⟩ := Polynomial.exists_contDiffAt_isRoot
        (P := F) (y₀ := (0 : ℝ)) (x₀ := sl i) (k := ω) (d := n) (by simp)
        (fun m ↦ (contDiff_coeff_rescaledPoly α β u v a b m).contDiffAt)
        (fun ε ↦ natDegree_rescaledPoly_le α β u v a b ε) hFroot hFderiv
      have hzd : HasDerivAt z (deriv z 0) 0 := (hzc.differentiableAt (by simp)).hasDerivAt
      refine ⟨fun ε ↦ a + b + ε * z ε, z 0, contDiffAt_const.add (contDiffAt_id.mul hzc), ?_,
        ?_, ?_, fun _ ↦ hz0⟩
      · simp [habc]
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul hzd).const_add (a + b)
      · filter_upwards [hzr] with ε hε
        rcases eq_or_ne ε 0 with rfl | hε0
        · simpa [habc] using hγroot i
        · rw [hHdef]
          exact (isRoot_conv_iff α β u v a b hn hε0 (z ε)).2 hε
    · -- a simple root: continue it in the family itself
      have h1 : (H 0).rootMultiplicity (γ i) ≤ 1 := by
        rw [hH0, ← hρmult]
        lia
      have hne : ¬ (derivative (H 0)).IsRoot (γ i) := fun hd ↦ by
        have h2 := (one_lt_rootMultiplicity_iff_isRoot (hHm 0).ne_zero).2 ⟨hγroot i, hd⟩
        lia
      obtain ⟨ψ, hψ0, hψc, -, hψr⟩ := Polynomial.exists_contDiffAt_isRoot
        (P := H) (y₀ := (0 : ℝ)) (x₀ := γ i) (k := ω) (d := n) (by simp) hHc
        (fun ε ↦ (hHd ε).le) (hγroot i) hne
      exact ⟨ψ, deriv ψ 0, hψc, hψ0, (hψc.differentiableAt (by simp)).hasDerivAt, hψr,
        fun h ↦ absurd h hi⟩
  choose x lam hxc hx0 hxd hxr hxs using key
  -- two branches of the same cluster leave it at different speeds
  have hslope : ∀ i j : Fin n, i ≠ j → γ i = γ j → lam i ≠ lam j := by
    intro i j hij hgγ
    have hiρ : 2 ≤ ρ (γ i) := by
      rw [hρ]
      exact Finset.one_lt_card.2 ⟨i, by simp, j, by simp [hgγ], hij⟩
    have hjρ : 2 ≤ ρ (γ j) := by rw [← hgγ]; exact hiρ
    have hQ' : SimpleRooted (tangentPoly α β u v (ab (γ i)).1 (ab (γ i)).2) := hQ _ _
    have hmono : StrictMono (sortedRoots (ρ (γ i))
        (tangentPoly α β u v (ab (γ i)).1 (ab (γ i)).2)) := by
      refine (strictMono_sortedRoots_iff ?_ hQ'.realRooted).2 hQ'.nodup
      rw [natDegree_tangentPoly, (hab (γ i) hiρ).2]
    have htj : t j < ρ (γ i) := by rw [hgγ]; exact htρ j
    have key1 : sl i = sortedRoots (ρ (γ i)) (tangentPoly α β u v (ab (γ i)).1 (ab (γ i)).2)
        ⟨t i, htρ i⟩ := by
      rw [hsl i]
      exact sortedRoots_mk_eq _ (htn i) (htρ i)
    have key2 : sl j = sortedRoots (ρ (γ i)) (tangentPoly α β u v (ab (γ i)).1 (ab (γ i)).2)
        ⟨t j, htj⟩ := by
      rw [hsl j, ← hgγ]
      exact sortedRoots_mk_eq _ (htn j) htj
    have htij : t i ≠ t j := by
      rcases lt_trichotomy i j with h | h | h
      · exact (htlt i j h hgγ).ne
      · exact absurd h hij
      · exact (htlt j i h hgγ.symm).ne'
    rw [hxs i hiρ, hxs j hjρ, key1, key2]
    exact fun hcontra ↦ htij (congrArg Fin.val (hmono.injective hcontra))
  refine ⟨x, lam, ⟨hxc, hx0, hxd, fun i j hij hg ↦ hslope i j hij hg, ?_⟩⟩
  have hinj := eventually_injective_of_hasDerivAt (γ := γ) hx0 hxd hslope
  have hroots : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i, (H ε).IsRoot (x i ε) :=
    (eventually_all.2 hxr).filter_mono nhdsWithin_le_nhds
  filter_upwards [hinj, hroots] with ε h1 h2
  exact rootPoly_eq_of_injective_isRoot (hHm ε) (hHd ε) h1 h2

/-- Paper Theorem 6.1 together with Lemma 6.2, in the form every application uses it: a single
fiber with simple roots is enough for the branches to exist. -/
theorem exists_isBranchData_of_simpleRooted {ε₀ : ℝ}
    (h : SimpleRooted (rootPoly (α + ε₀ • u) ⊞[n] rootPoly (β + ε₀ • v))) :
    ∃ (x : Fin n → ℝ → ℝ) (lam : Fin n → ℝ), IsBranchData α β u v x lam :=
  exists_isBranchData (simpleRooted_tangentPoly h)

end FiniteFree
