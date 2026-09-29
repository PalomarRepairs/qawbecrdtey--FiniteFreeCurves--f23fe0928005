module

public import FiniteFreeCurves.Geometry.Arrangement
public import FiniteFreeCurves.Geometry.Discriminant
public import FiniteFreeCurves.Tangent.Information
public import FiniteFreeCurves.Curve.SingularDirection
public import FiniteFreeCurves.Curve.Stam
public import FiniteFreeCurves.Equality.Stam
public import ToMathlib.Basic.Nontrivial.Basic

@[expose] public section

/-!
# Paper eq. (93)–(97) and Corollary 7.8: the entropy criterion for Stam equality

Book chapter 11 §3.2. The collision proportion of a velocity `w = u ⊕ v` is

  `ϑ(w) = (1 / n(n-1)) ∑_{ξ ∈ ℙ¹(ℝ)} ord_ξ Disc_x h_w`,

the proportion of ordered pairs of output roots that meet in a real fiber. Paper Corollary 6.4
identifies it with the rate at which the entropy of the fiber diverges at the collision, and
that rate is already in the library: `collisionRate` (`Tangent/Information.lean`) is
`collisionPairs γ / (n(n-1))` for the root vector `γ` of a fiber, and `collisionPairs` counts
exactly the ordered pairs of coordinates that agree. So `ϑ` needs no discriminant, and none is
used here.

What it does need is the passage from a fiber to a direction, and that is a supremum:

  `collisionProportion α β u v = ⨆_{(y,t) ≠ 0} collisionRate (sortedRoots n (h_w(·, y, t)))`.

The supremum is over the *nonzero* parameters, which makes the definition projective without a
case split: the degenerate parameter `(0, 0)`, whose fiber is `xⁿ` and would report a collision
for trivial reasons, is the only one excluded. It is attained, and is the rate at the collision
fiber when there is one, because of two facts:

* paper Lemma 3.3 (`collision_param_unique`) allows at most one collision up to
  proportionality, so every other parameter contributes `0`;
* `collisionPairs` is unchanged by a nonzero dilation of the configuration and by a permutation
  (`collisionPairs_sortedRoots_scaleRoots`, `Tangent/Discriminant.lean`), so two proportional
  parameters contribute the same value.

`collisionProportion_eq_of_not_nodup` is that statement, and the paper's remark that `ϑ` must
be defined projectively is honoured by it: for a pure translation `w = a·1 ⊕ b·1` the collision
is at `[0 : 1]`, a parameter that an affine definition in the time chart would never see, and
there `ϑ = 1`.

## The three equivalences and the criterion

With `ϑ` in place, paper eq. (95)–(97) are the split classification and the maximisation of
paper eq. (92) read through the rate: all `n(n-1)` pairs meet exactly when some fiber is a
single `n`-fold root, which by paper Theorem 7.2 at `r = n` is `w ∈ L_{α,β}`; otherwise at most
`(n-1)(n-2)` do, that is `ϑ ≤ (n-2)/n`, with equality exactly at the pattern `(n-1, 1)`, that
is on `Σ_{n-1}`. The two `(⇒)` directions use that `collisionPairs` is a *natural number*: the
values of the rate are the multiples `k/(n(n-1))` of one step, so a supremum equal to
`N/(n(n-1))` and bounded by it is attained (`exists_collisionPairs_eq`), and no separate
compactness or attainment argument is needed.

Paper Corollary 7.8 is then the chain

  `ϑ(w_*) = 1 ⟺ w_* ∈ L_{α,β} ⟺ w_* ∈ ℝ·(α°, β°) ⟺ ‖J w_*‖² = ‖w_*‖² ⟺ Stam equality`,

whose middle step is `splitLocus_inf_separatelyCentered` (`w_*` is separately centered, being
built from scores) and whose third is paper Corollary 1.3 (`sum_sq_jacobian_eq_iff`) together
with score transport (`jacobian_score`) and the optimal-weight identity (`inv_add_inv_eq_iff`,
`Curve/Stam.lean`). Paper Theorem 1.5 (`stam_eq_iff`) turns the last condition into "both
inputs are translated, positively scaled Hermite polynomials".

All of (95)–(97) hold from `2 ≤ n`, not the paper's `n ≥ 3`; at `n = 2` they are degenerate
but true, `(n-2)/n` being `0` and `Σ_{n-1} = Σ_1` everything.

**Everything here is unconditional.** Corollary 1.3 and Theorem 1.5, on which the four
theorems about `optimalDirection` rest, went through the Helton–Vinnikov assumption until
`records/20260921_131407` (H6) routed the matrix defect through the *Hermitian* pencil, which
is proved; everything about `ϑ` itself — paper eq. (93)–(97) — and the definition of
`optimalDirection` never depended on a pencil at all.
-/

open Polynomial Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ}

/-! ### The rate of one fiber -/

/-- The denominator `n(n-1)` of the collision rate is positive from degree two on. -/
private theorem denom_pos (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- The denominator `n(n-1)` of the collision rate, cast out of `ℕ`. -/
private theorem cast_mul_sub_one (hn : 1 ≤ n) :
    ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  push_cast [Nat.cast_sub hn]
  ring

/-- The bound `(n-1)(n-2)` of paper eq. (92), cast out of `ℕ`. -/
private theorem cast_sub_one_mul_sub_two (hn : 2 ≤ n) :
    (((n - 1) * (n - 2) : ℕ) : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  push_cast [Nat.cast_sub (by lia : 1 ≤ n), Nat.cast_sub hn]
  ring

/-- The collision rate is nonnegative. -/
theorem collisionRate_nonneg (γ : Fin n → ℝ) : 0 ≤ collisionRate γ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [collisionRate]
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (Nat.cast_nonneg _) (by nlinarith)

/-- The collision rate is a proportion: at most all `n(n-1)` ordered pairs collide. -/
theorem collisionRate_le_one (γ : Fin n → ℝ) : collisionRate γ ≤ 1 := by
  rcases le_or_gt n 1 with hn | hn
  · have h := collisionPairs_le γ
    have hz : n * (n - 1) = 0 := by lia
    have h0 : collisionPairs γ = 0 := by lia
    simp [collisionRate, h0]
  · rw [collisionRate, div_le_one (denom_pos (by lia)), ← cast_mul_sub_one (by lia)]
    exact_mod_cast collisionPairs_le γ

/-- All pairs collide exactly when the fiber is a single `n`-fold root. -/
theorem collisionRate_eq_one_iff (hn : 2 ≤ n) (γ : Fin n → ℝ) :
    collisionRate γ = 1 ↔ ∃ c : ℝ, ∀ i, γ i = c := by
  rw [collisionRate, div_eq_one_iff_eq (denom_pos hn).ne', ← cast_mul_sub_one (by lia),
    ← collisionPairs_eq_iff_const γ]
  exact Nat.cast_inj

/-- Paper eq. (96) for one fiber: a fiber that is not a single `n`-fold root has at most the
proportion `(n-2)/n` of colliding pairs. -/
theorem collisionRate_le_of_not_const (hn : 2 ≤ n) {γ : Fin n → ℝ}
    (hγ : ¬ ∃ c : ℝ, ∀ i, γ i = c) : collisionRate γ ≤ ((n : ℝ) - 2) / n := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := denom_pos hn
  have h := (Nat.cast_le (α := ℝ)).2 (collisionPairs_le_of_not_const hγ)
  rw [cast_sub_one_mul_sub_two hn] at h
  rw [collisionRate, div_le_div_iff₀ hd (by linarith)]
  nlinarith [h]

/-- Paper eq. (97) for one fiber: the proportion `(n-2)/n` is reached exactly at the
multiplicity pattern `(n-1, 1)`. -/
theorem collisionRate_eq_iff_of_not_const (hn : 2 ≤ n) {γ : Fin n → ℝ}
    (hγ : ¬ ∃ c : ℝ, ∀ i, γ i = c) :
    collisionRate γ = ((n : ℝ) - 2) / n ↔ ∃ a : ℝ, #{i | γ i = a} = n - 1 := by
  have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := denom_pos hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [← collisionPairs_eq_iff hγ, collisionRate, div_eq_div_iff hd.ne' hn0]
  constructor
  · intro h
    have hR : ((collisionPairs γ : ℕ) : ℝ) = (((n - 1) * (n - 2) : ℕ) : ℝ) := by
      rw [cast_sub_one_mul_sub_two hn]
      nlinarith [h]
    exact_mod_cast hR
  · intro h
    rw [h, cast_sub_one_mul_sub_two hn]
    ring

/-! ### The collision proportion -/

/-- Paper eq. (93): the collision proportion `ϑ(w)`, the largest proportion of ordered pairs of
output roots that meet in a real fiber. The supremum runs over the nonzero parameters, so the
quantity is projective; paper Lemma 3.3 makes it attained. -/
noncomputable def collisionProportion (α β u v : Fin n → ℝ) : ℝ :=
  ⨆ p : {p : ℝ × ℝ // p ≠ 0}, collisionRate (sortedRoots n (curvePoly α β u v p.1.1 p.1.2))

/-- The family whose supremum is `ϑ` is bounded above by `1`. -/
theorem bddAbove_range_collisionRate (α β u v : Fin n → ℝ) :
    BddAbove (Set.range fun p : {p : ℝ × ℝ // p ≠ 0} ↦
      collisionRate (sortedRoots n (curvePoly α β u v p.1.1 p.1.2))) := by
  refine ⟨1, ?_⟩
  rintro x ⟨p, rfl⟩
  exact collisionRate_le_one _

/-- Every real parameter contributes at most `ϑ`. -/
theorem collisionRate_le_collisionProportion (α β u v : Fin n → ℝ) {y t : ℝ}
    (hp : (y, t) ≠ 0) :
    collisionRate (sortedRoots n (curvePoly α β u v y t)) ≤ collisionProportion α β u v :=
  le_ciSup (bddAbove_range_collisionRate α β u v) ⟨(y, t), hp⟩

/-- `ϑ` is a proportion. -/
theorem collisionProportion_le_one (α β u v : Fin n → ℝ) :
    collisionProportion α β u v ≤ 1 :=
  ciSup_le fun _ ↦ collisionRate_le_one _

/-- `ϑ` is nonnegative. -/
theorem collisionProportion_nonneg (α β u v : Fin n → ℝ) :
    0 ≤ collisionProportion α β u v :=
  le_trans (collisionRate_nonneg _)
    (collisionRate_le_collisionProportion α β u v (y := 1) (t := 0) (by simp))

/-- The rate depends only on the point of `ℙ¹(ℝ)`: a nonzero dilation of the parameter dilates
the fiber, and `collisionPairs` does not see a dilation. -/
theorem collisionRate_curvePoly_smul (α β u v : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) (y t : ℝ) :
    collisionRate (sortedRoots n (curvePoly α β u v (c * y) (c * t)))
      = collisionRate (sortedRoots n (curvePoly α β u v y t)) := by
  rw [collisionRate, collisionRate, curvePoly_smul,
    collisionPairs_sortedRoots_scaleRoots (curvePoly_monic α β u v y t)
      (natDegree_curvePoly α β u v y t) (realRooted_curvePoly α β u v y t) hc]

/-- Two nonzero proportional parameters differ by a nonzero scalar. This is the only place
where the real projective line is unfolded into coordinates.

No vocabulary of this project occurs in it, but it is the coordinate step of paper Lemma 3.3's
passage from "the collision parameter is unique up to proportionality" to "`ϑ` is attained",
and it stays here with its single consumer — the same judgement as
`card_add_card_le_of_mul_ne_mul` in `Curve/Collision.lean` and
`IsLocalEquation.homogeneousComponent_eq_of_tendsto` in `Geometry/LocalEquation.lean`. Were it
ever wanted elsewhere it would go to `ToMathlib/`, stated over a field. -/
theorem exists_smul_of_mul_eq_mul {y₁ t₁ y₂ t₂ : ℝ} (h1 : (y₁, t₁) ≠ 0) (h2 : (y₂, t₂) ≠ 0)
    (h : y₁ * t₂ = y₂ * t₁) : ∃ c : ℝ, c ≠ 0 ∧ y₂ = c * y₁ ∧ t₂ = c * t₁ := by
  rw [Ne, Prod.mk_eq_zero, not_and_or] at h1 h2
  rcases h1 with hy1 | ht1
  · refine ⟨y₂ / y₁, ?_, by field_simp, ?_⟩
    · rcases h2 with hy2 | ht2
      · exact div_ne_zero hy2 hy1
      · intro hz
        rw [div_eq_zero_iff] at hz
        rcases hz with hz | hz
        · have hzero : y₁ * t₂ = 0 := by rw [h, hz, zero_mul]
          exact ht2 ((mul_eq_zero.1 hzero).resolve_left hy1)
        · exact hy1 hz
    · field_simp
      linarith [h]
  · refine ⟨t₂ / t₁, ?_, ?_, by field_simp⟩
    · rcases h2 with hy2 | ht2
      · intro hz
        rw [div_eq_zero_iff] at hz
        rcases hz with hz | hz
        · have hzero : y₂ * t₁ = 0 := by rw [← h, hz, mul_zero]
          exact hy2 ((mul_eq_zero.1 hzero).resolve_right ht1)
        · exact ht1 hz
      · exact div_ne_zero ht2 ht1
    · field_simp
      linarith [h]

/-- A fiber with pairwise distinct roots contributes nothing to `ϑ`. -/
theorem collisionRate_eq_zero_of_nodup (α β u v : Fin n → ℝ) {y t : ℝ}
    (hnd : (curvePoly α β u v y t).roots.Nodup) :
    collisionRate (sortedRoots n (curvePoly α β u v y t)) = 0 := by
  have hmono := (strictMono_sortedRoots_iff (natDegree_curvePoly α β u v y t)
    (realRooted_curvePoly α β u v y t)).2 hnd
  have hpos := collisionPairs_pos_iff (sortedRoots n (curvePoly α β u v y t))
  have h0 : collisionPairs (sortedRoots n (curvePoly α β u v y t)) = 0 := by
    by_contra hne
    exact (hpos.1 (by lia)) hmono.injective
  rw [collisionRate, h0]
  simp

/-- Paper Lemma 3.3 makes the supremum attained: `ϑ` is the rate at the collision fiber. -/
theorem collisionProportion_eq_of_not_nodup (hα : Function.Injective α)
    (hβ : Function.Injective β) {u v : Fin n → ℝ} {y t : ℝ} (hp : (y, t) ≠ 0)
    (hcol : ¬ (curvePoly α β u v y t).roots.Nodup) :
    collisionProportion α β u v = collisionRate (sortedRoots n (curvePoly α β u v y t)) := by
  refine le_antisymm (ciSup_le fun p ↦ ?_) (collisionRate_le_collisionProportion α β u v hp)
  by_cases hnd : (curvePoly α β u v p.1.1 p.1.2).roots.Nodup
  · rw [collisionRate_eq_zero_of_nodup α β u v hnd]
    exact collisionRate_nonneg _
  · obtain ⟨c, hc, hy, ht⟩ :=
      exists_smul_of_mul_eq_mul hp p.2 (collision_param_unique hα hβ hcol hnd)
    rw [hy, ht, collisionRate_curvePoly_smul α β u v hc]

/-- A fiber that is a single `n`-fold root puts the velocity in `Σ_n`. -/
theorem mem_collisionLocus_of_const (α β u v : Fin n → ℝ) {y t : ℝ} (hp : (y, t) ≠ 0)
    {c : ℝ} (hconst : ∀ i, sortedRoots n (curvePoly α β u v y t) i = c) :
    (u, v) ∈ collisionLocus α β n := by
  refine ⟨y, t, c, hp, ?_⟩
  rw [rootMultiplicity_curvePoly]
  exact le_of_eq (by rw [Finset.filter_true_of_mem fun i _ ↦ hconst i]; simp)

/-- Off the split locus no fiber is a single `n`-fold root: such a fiber would put the velocity
in `Σ_n`, which is `L_{α,β}` by paper Theorem 7.2 at `r = n`. This is what every one of
paper eq. (95)–(97) feeds to `collisionRate_le_of_not_const`. -/
theorem not_const_sortedRoots_of_notMem_splitLocus (hn : 2 ≤ n) (hα : Function.Injective α)
    {u v : Fin n → ℝ} (hw : (u, v) ∉ splitLocus α β) {y t : ℝ} (hp : (y, t) ≠ 0) :
    ¬ ∃ c : ℝ, ∀ i, sortedRoots n (curvePoly α β u v y t) i = c := by
  rintro ⟨c, hc⟩
  have hin := mem_collisionLocus_of_const α β u v hp hc
  rw [collisionLocus_self hα hn] at hin
  exact hw hin

/-- The values of the rate are the multiples `k/(n(n-1))` of one step, so a supremum equal to
`N/(n(n-1))` and bounded by it is attained. This is what replaces a compactness argument in the
`(⇒)` halves of paper eq. (95) and (97). -/
theorem exists_collisionPairs_eq (hn : 2 ≤ n) {u v : Fin n → ℝ} {N : ℕ}
    (hle : ∀ p : {p : ℝ × ℝ // p ≠ 0},
      collisionPairs (sortedRoots n (curvePoly α β u v p.1.1 p.1.2)) ≤ N)
    (heq : collisionProportion α β u v = (N : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) :
    ∃ y t : ℝ, (y, t) ≠ 0 ∧
      collisionPairs (sortedRoots n (curvePoly α β u v y t)) = N := by
  have hd : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := denom_pos hn
  by_contra hcon
  push Not at hcon
  have hlt : ∀ p : {p : ℝ × ℝ // p ≠ 0},
      collisionPairs (sortedRoots n (curvePoly α β u v p.1.1 p.1.2)) + 1 ≤ N := fun p ↦ by
    have := hle p
    have := hcon p.1.1 p.1.2 p.2
    lia
  have hbound : collisionProportion α β u v ≤ ((N : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
    refine ciSup_le fun p ↦ ?_
    have hcast : ((collisionPairs (sortedRoots n (curvePoly α β u v p.1.1 p.1.2)) : ℕ) : ℝ)
        ≤ (N : ℝ) - 1 := by
      have := (Nat.cast_le (α := ℝ)).2 (hlt p)
      push_cast at this
      linarith
    rw [collisionRate, div_le_div_iff₀ hd hd]
    nlinarith [hcast]
  rw [heq, div_le_div_iff₀ hd hd] at hbound
  nlinarith [hbound]

/-! ### Paper eq. (95), (96), (97) -/

/-- Paper eq. (95): the collision proportion is `1` exactly on the split locus. -/
theorem collisionProportion_eq_one_iff (hn : 2 ≤ n) (hα : Function.Injective α)
    (u v : Fin n → ℝ) :
    collisionProportion α β u v = 1 ↔ (u, v) ∈ splitLocus α β := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  constructor
  · intro h
    have hlt : ((n : ℝ) - 2) / n < collisionProportion α β u v := by
      rw [h, div_lt_one hn0]
      linarith
    obtain ⟨p, hp⟩ := exists_lt_of_lt_ciSup hlt
    by_contra hmem
    exact absurd hp (not_lt.2 (collisionRate_le_of_not_const hn
      (not_const_sortedRoots_of_notMem_splitLocus hn hα hmem p.2)))
  · intro hmem
    obtain ⟨a, b, c, rfl, rfl⟩ := (mem_splitLocus_iff u v).1 hmem
    set k : ℝ := a + b - c * (𝔼 i, rootMap α β i) with hk
    have hvec : ((-c) • rootMap α β +
        (1 : ℝ) • fun i ↦ a + b + c * Fintype.balance (rootMap α β) i)
          = fun _ : Fin n ↦ k := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Fintype.balance_apply, hk]
      ring
    have hmono : Monotone (fun _ : Fin n ↦ k) := monotone_const
    have hconst : ∀ i, sortedRoots n (curvePoly α β (a • 1 + c • Fintype.balance α)
        (b • 1 + c • Fintype.balance β) (-c) 1) i = k := fun i ↦ by
      rw [curvePoly_smul_one_add_smul_balance α β a b c (-c) 1, hvec,
        sortedRoots_rootPoly hmono]
    refine le_antisymm (collisionProportion_le_one _ _ _ _) ?_
    rw [← (collisionRate_eq_one_iff hn _).2 ⟨k, hconst⟩]
    exact collisionRate_le_collisionProportion α β _ _ (y := -c) (t := 1) (by simp)

/-- Paper eq. (96): off the split locus the collision proportion is at most `(n-2)/n`. -/
theorem collisionProportion_le (hn : 2 ≤ n) (hα : Function.Injective α)
    {u v : Fin n → ℝ} (hw : (u, v) ∉ splitLocus α β) :
    collisionProportion α β u v ≤ ((n : ℝ) - 2) / n :=
  ciSup_le fun p ↦ collisionRate_le_of_not_const hn
    (not_const_sortedRoots_of_notMem_splitLocus hn hα hw p.2)

/-- Paper eq. (97): off the split locus the value `(n-2)/n` is reached exactly on
`Σ_{n-1}`. -/
theorem collisionProportion_eq_iff (hn : 2 ≤ n) (hα : Function.Injective α)
    {u v : Fin n → ℝ} (hw : (u, v) ∉ splitLocus α β) :
    collisionProportion α β u v = ((n : ℝ) - 2) / n ↔ (u, v) ∈ collisionLocus α β (n - 1) := by
  have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by lia : 1 < n)
  -- the fibers are never a single `n`-fold root, since `w` is not split
  have hnc : ∀ y t : ℝ, (y, t) ≠ 0 →
      ¬ ∃ c : ℝ, ∀ i, sortedRoots n (curvePoly α β u v y t) i = c := fun y t hp ↦
    not_const_sortedRoots_of_notMem_splitLocus hn hα hw hp
  constructor
  · intro heq
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hval : ((n : ℝ) - 2) / n
        = (((n - 1) * (n - 2) : ℕ) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      rw [cast_sub_one_mul_sub_two hn]
      field_simp
    obtain ⟨y, t, hp, hk⟩ := exists_collisionPairs_eq hn
      (fun p ↦ collisionPairs_le_of_not_const (hnc p.1.1 p.1.2 p.2)) (by rw [heq, hval])
    obtain ⟨a, ha⟩ := (collisionPairs_eq_iff (hnc y t hp)).1 hk
    refine ⟨y, t, a, hp, ?_⟩
    rw [rootMultiplicity_curvePoly, ha]
  · rintro ⟨y, t, x, hp, hmul⟩
    refine le_antisymm (collisionProportion_le hn hα hw) ?_
    rw [rootMultiplicity_curvePoly] at hmul
    -- the multiplicity is at most `n - 1`, because `w` is not split
    have hlt : #{i | sortedRoots n (curvePoly α β u v y t) i = x} ≠ n := by
      intro hfull
      refine hnc y t hp ⟨x, fun i ↦ ?_⟩
      have : ({i | sortedRoots n (curvePoly α β u v y t) i = x} : Finset (Fin n)) = univ :=
        Finset.eq_univ_of_card _ (by simpa using hfull)
      have hi : i ∈ ({i | sortedRoots n (curvePoly α β u v y t) i = x} : Finset (Fin n)) := by
        rw [this]; exact mem_univ i
      simpa using hi
    have hcard : #{i | sortedRoots n (curvePoly α β u v y t) i = x} = n - 1 := by
      have hle : #{i | sortedRoots n (curvePoly α β u v y t) i = x} ≤ n := by
        simpa using card_le_univ {i | sortedRoots n (curvePoly α β u v y t) i = x}
      lia
    rw [← (collisionRate_eq_iff_of_not_const hn (hnc y t hp)).2 ⟨x, hcard⟩]
    exact collisionRate_le_collisionProportion α β u v hp

/-! ### Paper Corollary 7.8 -/

/-- The optimally weighted score direction `w_*` of paper eq. (98). -/
noncomputable def optimalDirection (α β : Fin n → ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  ((∑ i, score α i ^ 2)⁻¹ • score α, (∑ i, score β i ^ 2)⁻¹ • score β)

/-- The weighted score direction lies in the split locus exactly when the Stam inequality is an
equality: it is separately centered, so membership is membership in the radial line
(`splitLocus_inf_separatelyCentered`), which paper Corollary 1.3 identifies with norm
preservation, which score transport turns into the optimal-weight identity. -/
theorem optimalDirection_mem_splitLocus_iff (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    optimalDirection α β ∈ splitLocus α β ↔
      invFisher (rootMap α β) = invFisher α + invFisher β := by
  have hγ : Function.Injective (rootMap α β) := injective_rootMap_of_injective_left hα β
  have hA := sum_sq_score_pos hα hn
  have hB := sum_sq_score_pos hβ hn
  have hC := sum_sq_score_pos hγ hn
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hK : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) ^ 2 / 4 := by positivity
  have hmem : (((∑ i, score α i ^ 2)⁻¹ • score α, (∑ i, score β i ^ 2)⁻¹ • score β) :
      (Fin n → ℝ) × (Fin n → ℝ)) ∈ separatelyCentered n :=
    score_mem_separatelyCentered _ _ α β
  -- the split locus meets the separately centered space in the radial line
  have hsplit : optimalDirection α β ∈ splitLocus α β ↔
      ∃ c : ℝ, (((∑ i, score α i ^ 2)⁻¹ • score α, (∑ i, score β i ^ 2)⁻¹ • score β) :
        (Fin n → ℝ) × (Fin n → ℝ)) = c • (Fintype.balance α, Fintype.balance β) := by
    constructor
    · intro h
      have hinf : optimalDirection α β ∈ splitLocus α β ⊓ separatelyCentered n := ⟨h, hmem⟩
      rw [splitLocus_inf_separatelyCentered] at hinf
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hinf
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, hc⟩
      have : optimalDirection α β = c • (Fintype.balance α, Fintype.balance β) := hc
      rw [this]
      exact Submodule.smul_mem _ _ ((mem_splitLocus_iff _ _).2 ⟨0, 0, 1, by simp, by simp⟩)
  -- reciprocal Fisher informations are reciprocal squared score norms
  have hstam : (invFisher (rootMap α β) = invFisher α + invFisher β) ↔
      (∑ i, score (rootMap α β) i ^ 2)⁻¹
        = (∑ i, score α i ^ 2)⁻¹ + (∑ i, score β i ^ 2)⁻¹ := by
    rw [invFisher_of_injective_eq_mul_inv hγ, invFisher_of_injective_eq_mul_inv hα,
      invFisher_of_injective_eq_mul_inv hβ, ← mul_add]
    exact mul_right_inj' hK.ne'
  have hexp : ∀ (c : ℝ) (ρ : Fin n → ℝ), ∑ i, (c • ρ) i ^ 2 = c ^ 2 * ∑ i, ρ i ^ 2 :=
    fun c ρ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsplit, hstam, ← inv_add_inv_eq_iff hA hB hC, ← sum_sq_jacobian_eq_iff hα hβ hmem,
    jacobian_score hα hβ, hexp, hexp, hexp]

/-- Paper Corollary 7.8: the entropy of the fibers along the weighted score direction detects
equality in the finite free Stam inequality. -/
theorem collisionProportion_optimalDirection_eq_one_iff (hn : 2 ≤ n)
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    collisionProportion α β (optimalDirection α β).1 (optimalDirection α β).2 = 1 ↔
      invFisher (rootMap α β) = invFisher α + invFisher β := by
  rw [collisionProportion_eq_one_iff hn hα, ← optimalDirection_mem_splitLocus_iff hn hα hβ]

/-- Paper Corollary 7.8, second half: and therefore detects the Hermite inputs. -/
theorem collisionProportion_optimalDirection_eq_one_iff_isHermiteRoots (hn : 2 ≤ n)
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    collisionProportion α β (optimalDirection α β).1 (optimalDirection α β).2 = 1 ↔
      ∃ τa τb : ℝ, 0 < τa ∧ 0 < τb ∧ IsHermiteRoots α τa ∧ IsHermiteRoots β τb :=
  (collisionProportion_optimalDirection_eq_one_iff hn hα hβ).trans (stam_eq_iff hn hα hβ)

/-- Paper Corollary 7.8, last sentence: for every other simple pair the weighted score
direction has collision proportion at most `(n-2)/n`. -/
theorem collisionProportion_optimalDirection_le (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β)
    (h : invFisher (rootMap α β) ≠ invFisher α + invFisher β) :
    collisionProportion α β (optimalDirection α β).1 (optimalDirection α β).2
      ≤ ((n : ℝ) - 2) / n :=
  collisionProportion_le hn hα
    (fun hmem ↦ h ((optimalDirection_mem_splitLocus_iff hn hα hβ).1 hmem))

end FiniteFree
