module

public import FiniteFreeCurves.Curve.Form
public import FiniteFreeCurves.Convolution.Atoms
public import FiniteFreeCurves.Tangent.Branches
public import ToMathlib.Algebra.Module.Torsion.Free
public import ToMathlib.Combinatorics.Enumerative.Composition
public import ToMathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

@[expose] public section

/-!
# Paper §7.2: the real monodromy of the normalization covering

Book, ch. 16. Following the `n` output roots of `h_w` once around the real parameter
circle permutes them, and paper Theorem 7.4 says that this permutation — the monodromy of
`C̃_w(ℝ) → ℙ¹(ℝ)` — has the shape of paper eq. (90): list the distinct roots of the singular
real fiber increasingly with their multiplicities `(r₁, …, r_κ)`, an *ordered composition* of
`n`, put `N_j = r₁ + … + r_j`, and take the product of

* `σ_blk`, which reverses each block `(N_{j-1}, N_j]`, with
* `σ_rev`, which reverses the whole list.

An ordered composition is Mathlib's `Composition`, whose `blocks`, `length`, `sizeUpTo` (the
`N_j`) and `index` (the block of a label) are exactly the data eq. (90) uses; `σ_rev` is
Mathlib's `Fin.revPerm`. So the two permutations are `blockReversal c` and `Fin.revPerm`, and
their product is `monodromy c`. Lean counts from zero, so the formulas read
`σ_blk i = N_{j-1} + N_j - 1 - i` and `σ_rev i = n - 1 - i`.

## The two local facts

The paper's proof produces the two factors from two local statements, and those — not a global
continuation — are what is formalized here.

* `σ_rev` comes from the projective identification `[x : -y : -t] = [-x : y : t]`: a half-turn
  of the parameter circle negates the fiber, hence reverses its increasing order. That is
  `sortedRoots_curvePoly_neg`, whose polynomial content is
  `sortedRoots_scaleRoots_neg_one`: dilating by `-1` negates and reverses the sorted root
  vector.
* `σ_blk` comes from the behaviour of the analytic branches of `Tangent/Branches.lean` through a
  collision. `IsBranchData.eventually_lt_iff_pos` and `IsBranchData.eventually_lt_iff_neg` say that
  just to the right of the collision the branches are ordered lexicographically by `(γ i, lam i)`
  and just to the left by `(γ i, -lam i)`, where `γ` is the colliding fiber and `lam` the branch
  velocities. Since `γ` is already sorted, the two orders differ exactly by a reversal inside each
  block of equal `γ`.

## Corollaries 7.5 and 7.6

`exists_velocity_fiber_eq` is paper Corollary 7.5: through a fixed simple base pair every
ordered composition occurs, and — when some part is `≥ 2` — as the *only* singular real fiber.
The direction is `u = α`, `v i = β i + b (c.index i)`; at `[y : t] = [-1 : 1]` the first input
collapses to `Xⁿ`, the unit of `⊞[n]`, and at every other parameter it is
`P_{(y+t)α}`, whose roots are distinct, so Fujie's theorem makes the fiber simple.

`monodromy_twoBlocks` and `orderOf_monodromy_twoBlocks` are paper Corollary 7.6: with two
blocks of sizes `r` and `s` the monodromy is the rotation by `s`, `finRotate n ^ s`, of order
`n / gcd(r, s)` — the covering degree. The *number* of cycles, `gcd(r, s)`, is **not**
formalized: it is the cycle type of a power of a cycle, which Mathlib does not have (it has
`cycleType_finRotate_of_le`, but nothing about its powers).

## What is not formalized

* The **global layer** of Theorem 7.4 — that `C_w` is geometrically reduced, that the
  projection from the normalization is finite of degree `n` and real-fibered, that the cycles
  of `σ_rev σ_blk` are the connected components of `C̃_w(ℝ)`, and that a single cycle makes
  `C_w` absolutely irreducible. Mathlib has the relative normalization of a scheme
  (`AlgebraicGeometry.Scheme.Hom.normalization`) and the monodromy of a covering map
  (`IsCoveringMap.monodromy`), but this library carries `h_w` as a family of fibers and `C_w` as
  a set of points of `ℙ²(ℝ)`, and connecting them to schemes and to covering maps is a separate
  development; none of this is stated here.
* The **continuation itself**, i.e. a single theorem saying that transport along the parameter
  circle realizes `monodromy c`. Continuing a root along a path *through* a singular fiber is a
  covering-space argument; the project's root-continuation theorems
  (`Polynomial/SmoothRoots.lean`, `Tangent/Branches.lean`) are local, and the two local facts
  above are what the paper's proof actually uses.
* The **composition of a fiber**, i.e. a map from a root vector to the `Composition n` of its
  multiplicities. It would have to sort the distinct values and prove that the multiplicities
  sum to `n`; the two local facts determine `σ_blk` without it, so it is not built, and the
  corollary tying the *rank* of a branch on one side of a collision to its rank on the other
  through `blockReversal` is left unstated.

Three lemmas used here are about Mathlib's objects only and live in `ToMathlib/`:
`Composition.index_eq_of` with its natural-number form `Composition.val_index_eq_of`,
`Composition.card_index_eq` (`ToMathlib/Combinatorics/Enumerative/Composition.lean`) and
`coe_finRotate_pow` (`ToMathlib/GroupTheory/Perm/Fin.lean`).
-/

open Polynomial Filter Finset Topology

namespace FiniteFree

variable {n : ℕ}

/-! ### The two permutations of paper eq. (90) -/

/-- The underlying map of `blockReversal`: send the label `i` to `N_{j-1} + N_j - 1 - i`,
where `j = c.index i` is its block. Bundled as a permutation in `blockReversal`. -/
def blockRevFun (c : Composition n) (i : Fin n) : Fin n :=
  ⟨c.sizeUpTo (c.index i) + c.sizeUpTo ((c.index i : ℕ) + 1) - 1 - (i : ℕ), by
    have h1 := c.sizeUpTo_index_le i
    have h2 := c.lt_sizeUpTo_index_succ i
    have h3 : c.sizeUpTo ((c.index i : ℕ) + 1) ≤ n := c.sizeUpTo_le _
    lia⟩

/-- The value of `blockRevFun`, as a natural number. -/
theorem val_blockRevFun (c : Composition n) (i : Fin n) :
    (blockRevFun c i : ℕ)
      = c.sizeUpTo (c.index i) + c.sizeUpTo ((c.index i : ℕ) + 1) - 1 - (i : ℕ) := rfl

/-- Reversing a block does not leave it. -/
theorem index_blockRevFun (c : Composition n) (i : Fin n) :
    c.index (blockRevFun c i) = c.index i := by
  have h1 := c.sizeUpTo_index_le i
  have h2 : (i : ℕ) < c.sizeUpTo ((c.index i : ℕ) + 1) := by
    simpa [Fin.succ] using c.lt_sizeUpTo_index_succ i
  refine c.index_eq_of (i := blockRevFun c i) (j := c.index i) ?_ ?_ <;>
    rw [val_blockRevFun] <;> lia

/-- Reversing a block twice is the identity. -/
theorem blockRevFun_involutive (c : Composition n) : Function.Involutive (blockRevFun c) := by
  intro i
  have h1 := c.sizeUpTo_index_le i
  have h2 : (i : ℕ) < c.sizeUpTo ((c.index i : ℕ) + 1) := by
    simpa [Fin.succ] using c.lt_sizeUpTo_index_succ i
  apply Fin.val_injective
  rw [val_blockRevFun, index_blockRevFun, val_blockRevFun]
  lia

/-- Paper eq. (90), the factor `σ_blk`: the permutation of the labels `{0, …, n-1}` that
reverses each block of the ordered composition `c`. Zero-indexed, the label `i` of the block
`j = c.index i` goes to `N_{j-1} + N_j - 1 - i`; the map is an involution, which is how the
permutation is built. -/
def blockReversal (c : Composition n) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm _ (blockRevFun_involutive c)

/-- The defining formula of `blockReversal` (paper eq. (90), zero-indexed). -/
theorem blockReversal_apply (c : Composition n) (i : Fin n) :
    (blockReversal c i : ℕ)
      = c.sizeUpTo (c.index i) + c.sizeUpTo ((c.index i : ℕ) + 1) - 1 - (i : ℕ) := rfl

/-- Paper eq. (90): the real monodromy permutation `σ_rev σ_blk`. The full reversal `σ_rev` is
Mathlib's `Fin.revPerm`, `i ↦ n - 1 - i`. -/
def monodromy (c : Composition n) : Equiv.Perm (Fin n) := Fin.revPerm * blockReversal c

/-- The monodromy as a formula on labels: reverse the block, then reverse everything. -/
theorem monodromy_apply (c : Composition n) (i : Fin n) :
    (monodromy c i : ℕ) = n - 1 - (blockReversal c i : ℕ) := by
  rw [monodromy, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.val_rev]
  lia

/-- The monodromy written out on a label whose block is known by its two bounds. This is the
form in which the examples below are computed, `Composition.index` being defined through
`Nat.find` and therefore out of reach of `decide`. -/
theorem val_monodromy (c : Composition n) (i : Fin n) (k : ℕ) (hk : k < c.length)
    (h1 : c.sizeUpTo k ≤ (i : ℕ)) (h2 : (i : ℕ) < c.sizeUpTo (k + 1)) :
    (monodromy c i : ℕ) = n - 1 - (c.sizeUpTo k + c.sizeUpTo (k + 1) - 1 - (i : ℕ)) := by
  rw [monodromy_apply, blockReversal_apply, c.val_index_eq_of i k hk h1 h2]

/-! ### Paper Corollary 7.6: two blocks give a rotation -/

/-- The ordered composition of `r + s` into the two blocks `r` and `s`: Mathlib's
`Composition.append` of two `Composition.single`s, so nothing of `Composition` is rebuilt
here. It stays in this file because it is the *hypothesis* of paper Corollary 7.6, not a
general fact about compositions. -/
def twoBlocks (r s : ℕ) (hr : 0 < r) (hs : 0 < s) : Composition (r + s) :=
  (Composition.single r hr).append (Composition.single s hs)

/-- The blocks of `twoBlocks r s` are `[r, s]`. -/
theorem blocks_twoBlocks (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (twoBlocks r s hr hs).blocks = [r, s] := by
  simp [twoBlocks, Composition.append]

section TwoBlocks

variable (r s : ℕ) (hr : 0 < r) (hs : 0 < s)

/-- The composition `twoBlocks r s` has two blocks. -/
theorem length_twoBlocks : (twoBlocks r s hr hs).length = 2 := by
  rw [Composition.length, blocks_twoBlocks]
  rfl

/-- `N₁ = r`. -/
theorem sizeUpTo_twoBlocks_one : (twoBlocks r s hr hs).sizeUpTo 1 = r := by
  simp [Composition.sizeUpTo, blocks_twoBlocks]

/-- `N₂ = r + s`. -/
theorem sizeUpTo_twoBlocks_two : (twoBlocks r s hr hs).sizeUpTo 2 = r + s := by
  simp [Composition.sizeUpTo, blocks_twoBlocks]

/-- Paper Corollary 7.6 on labels: with two blocks the monodromy is the rotation by `s`. -/
theorem val_monodromy_twoBlocks (i : Fin (r + s)) :
    (monodromy (twoBlocks r s hr hs) i : ℕ) = ((i : ℕ) + s) % (r + s) := by
  have hi : (i : ℕ) < r + s := i.isLt
  have hN1 : (twoBlocks r s hr hs).sizeUpTo 1 = r := sizeUpTo_twoBlocks_one r s hr hs
  have hN2 : (twoBlocks r s hr hs).sizeUpTo 2 = r + s := sizeUpTo_twoBlocks_two r s hr hs
  have hN0 : (twoBlocks r s hr hs).sizeUpTo 0 = 0 := Composition.sizeUpTo_zero _
  have hlen : (twoBlocks r s hr hs).length = 2 := length_twoBlocks r s hr hs
  rcases lt_or_ge (i : ℕ) r with hlt | hge
  · rw [val_monodromy _ i 0 (by lia) (by lia) (by lia), hN0, hN1,
      Nat.mod_eq_of_lt (by lia)]
    lia
  · rw [val_monodromy _ i 1 (by lia) (by lia) (by lia), hN1, hN2,
      Nat.mod_eq_sub_mod (by lia), Nat.mod_eq_of_lt (by lia)]
    lia

/-- Paper Corollary 7.6: with two collision blocks of sizes `r` and `s` the real monodromy is
the rotation by `s` of the `n = r + s` labels. -/
theorem monodromy_twoBlocks : monodromy (twoBlocks r s hr hs) = finRotate (r + s) ^ s := by
  refine Equiv.ext fun i ↦ Fin.val_injective ?_
  rw [val_monodromy_twoBlocks r s hr hs i, coe_finRotate_pow]

/-- Paper Corollary 7.6: the order of the monodromy — the degree with which each component of
the real normalization covers the parameter line — is `n / gcd(r, s)`. -/
theorem orderOf_monodromy_twoBlocks :
    orderOf (monodromy (twoBlocks r s hr hs)) = (r + s) / Nat.gcd r s := by
  have hrot : orderOf (finRotate (r + s)) = r + s := by
    rw [← Equiv.Perm.lcm_cycleType, cycleType_finRotate_of_le (by lia)]
    simp
  rw [monodromy_twoBlocks, orderOf_pow, hrot, Nat.gcd_add_self_left]

end TwoBlocks

/-! ### The two degree-four examples -/

/-- The ordered composition `(2, 1, 1)` of `4`: a double root at the bottom of the fiber. -/
def twoOneOne : Composition 4 := ⟨[2, 1, 1], by decide, by decide⟩

/-- The ordered composition `(1, 2, 1)` of `4`: the same double root moved to the middle. -/
def oneTwoOne : Composition 4 := ⟨[1, 2, 1], by decide, by decide⟩

private theorem val_index_twoOneOne (i : Fin 4) : (twoOneOne.index i : ℕ) = ![0, 0, 1, 2] i := by
  fin_cases i
  · exact twoOneOne.val_index_eq_of ⟨0, by decide⟩ 0 (by decide) (by decide) (by decide)
  · exact twoOneOne.val_index_eq_of ⟨1, by decide⟩ 0 (by decide) (by decide) (by decide)
  · exact twoOneOne.val_index_eq_of ⟨2, by decide⟩ 1 (by decide) (by decide) (by decide)
  · exact twoOneOne.val_index_eq_of ⟨3, by decide⟩ 2 (by decide) (by decide) (by decide)

private theorem val_index_oneTwoOne (i : Fin 4) : (oneTwoOne.index i : ℕ) = ![0, 1, 1, 2] i := by
  fin_cases i
  · exact oneTwoOne.val_index_eq_of ⟨0, by decide⟩ 0 (by decide) (by decide) (by decide)
  · exact oneTwoOne.val_index_eq_of ⟨1, by decide⟩ 1 (by decide) (by decide) (by decide)
  · exact oneTwoOne.val_index_eq_of ⟨2, by decide⟩ 1 (by decide) (by decide) (by decide)
  · exact oneTwoOne.val_index_eq_of ⟨3, by decide⟩ 2 (by decide) (by decide) (by decide)

private theorem monodromy_twoOneOne :
    monodromy twoOneOne = ([0, 2, 1, 3] : List (Fin 4)).formPerm := by
  refine Equiv.ext fun i ↦ Fin.val_injective ?_
  rw [monodromy_apply, blockReversal_apply]
  simp only [val_index_twoOneOne]
  fin_cases i <;> decide

private theorem monodromy_oneTwoOne :
    monodromy oneTwoOne = ([0, 3] : List (Fin 4)).formPerm := by
  refine Equiv.ext fun i ↦ Fin.val_injective ?_
  rw [monodromy_apply, blockReversal_apply]
  simp only [val_index_oneTwoOne]
  fin_cases i <;> decide

/-- In degree four the composition `(2, 1, 1)` gives a single four-cycle, so the real normalization
is connected and covers the parameter line with degree four. -/
theorem cycleType_monodromy_twoOneOne : (monodromy twoOneOne).cycleType = {4} := by
  have hnd : ([0, 2, 1, 3] : List (Fin 4)).Nodup := by decide
  rw [monodromy_twoOneOne, (List.isCycle_formPerm hnd (by decide)).cycleType,
    List.support_formPerm_of_nodup _ hnd (by decide)]
  decide

/-- Moving the double block to the middle, `(1, 2, 1)`, turns that one component of degree four into
a transposition and two fixed points, i.e. three components of degrees `2, 1, 1`. -/
theorem cycleType_monodromy_oneTwoOne : (monodromy oneTwoOne).cycleType = {2} := by
  have hnd : ([0, 3] : List (Fin 4)).Nodup := by decide
  rw [monodromy_oneTwoOne, (List.isCycle_formPerm hnd (by decide)).cycleType,
    List.support_formPerm_of_nodup _ hnd (by decide)]
  decide

/-! ### `σ_rev`: the half-turn of the parameter circle -/

/-- Dilating a monic real-rooted polynomial of degree `n` by `-1` negates its roots, hence
reverses their increasing order. This is the polynomial content of the factor `σ_rev`. -/
theorem sortedRoots_scaleRoots_neg_one {p : ℝ[X]} (hm : p.Monic) (hd : p.natDegree = n)
    (hr : RealRooted p) :
    sortedRoots n (p.scaleRoots (-1)) = fun i ↦ -sortedRoots n p i.rev := by
  have hcard : p.roots.card = n := hr.natDegree_eq_card_roots.symm.trans hd
  have hmono : Monotone (sortedRoots n p) := sortedRoots_monotone hcard.ge
  have hrev : Monotone fun i : Fin n ↦ -sortedRoots n p i.rev := fun i j hij ↦
    neg_le_neg (hmono (Fin.rev_le_rev.2 hij))
  have hcomp : (fun i : Fin n ↦ -sortedRoots n p i.rev) ∘ (Fin.revPerm : Equiv.Perm (Fin n))
      = (-1 : ℝ) • sortedRoots n p := by
    funext k
    simp
  have hP : p.scaleRoots (-1) = rootPoly fun i : Fin n ↦ -sortedRoots n p i.rev := by
    conv_lhs => rw [← rootPoly_sortedRoots hm hd hr]
    rw [scaleRoots_rootPoly, ← hcomp, rootPoly_comp_perm]
  rw [hP, sortedRoots_rootPoly hrev]

/-- Paper eq. (90), the factor `σ_rev`: the half-turn `[x : -y : -t] = [-x : y : t]` of the
real parameter circle negates the output roots, so the increasingly ordered fiber comes back
negated *and reversed*. -/
theorem sortedRoots_curvePoly_neg (α β u v : Fin n → ℝ) (y t : ℝ) :
    sortedRoots n (curvePoly α β u v (-y) (-t))
      = fun i ↦ -sortedRoots n (curvePoly α β u v y t) i.rev := by
  have hsc := curvePoly_smul α β u v y t (-1)
  rw [neg_one_mul, neg_one_mul] at hsc
  rw [hsc]
  exact sortedRoots_scaleRoots_neg_one (curvePoly_monic α β u v y t)
    (natDegree_curvePoly α β u v y t) (realRooted_curvePoly α β u v y t)

/-! ### `σ_blk`: the branches reverse their order through the collision -/

section Branches

variable {α β u v : Fin n → ℝ} {x : Fin n → ℝ → ℝ} {lam : Fin n → ℝ}

/-- The two sign facts about the branches of a collision that the order statements below read
off: branches leaving different roots keep their order, and two branches leaving the *same*
root separate at a rate whose sign is that of the velocity difference. -/
private theorem IsBranchData.eventually_branch_order (hb : IsBranchData α β u v x lam) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i j : Fin n,
      (sortedRoots n (rootPoly α ⊞[n] rootPoly β) i <
          sortedRoots n (rootPoly α ⊞[n] rootPoly β) j → x i ε < x j ε) ∧
        (sortedRoots n (rootPoly α ⊞[n] rootPoly β) i =
          sortedRoots n (rootPoly α ⊞[n] rootPoly β) j → i ≠ j →
            0 < (x i ε - x j ε) / ε * (lam i - lam j)) := by
  refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), sortedRoots n (rootPoly α ⊞[n] rootPoly β) i <
      sortedRoots n (rootPoly α ⊞[n] rootPoly β) j → x i ε < x j ε := by
    by_cases hlt : sortedRoots n (rootPoly α ⊞[n] rootPoly β) i <
        sortedRoots n (rootPoly α ⊞[n] rootPoly β) j
    · have hlt0 : sortedRoots n (rootPoly α ⊞[n] rootPoly β) i -
          sortedRoots n (rootPoly α ⊞[n] rootPoly β) j < 0 := by linarith
      filter_upwards [(hb.tendsto_sub i j).eventually_lt_const hlt0] with ε hε _
      linarith
    · exact Eventually.of_forall fun _ h ↦ absurd h hlt
  have h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), sortedRoots n (rootPoly α ⊞[n] rootPoly β) i =
      sortedRoots n (rootPoly α ⊞[n] rootPoly β) j → i ≠ j →
        0 < (x i ε - x j ε) / ε * (lam i - lam j) := by
    by_cases heq : sortedRoots n (rootPoly α ⊞[n] rootPoly β) i =
        sortedRoots n (rootPoly α ⊞[n] rootPoly β) j
    · by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ h ↦ absurd hij h
      · have hne : lam i - lam j ≠ 0 := sub_ne_zero.2 (hb.slope_ne i j hij heq)
        have hlim := (hb.tendsto_sub_div i j heq).mul (tendsto_const_nhds (x := lam i - lam j))
        filter_upwards [hlim.eventually_const_lt (mul_self_pos.2 hne)] with ε hε _ _
        exact hε
    · exact Eventually.of_forall fun _ h ↦ absurd h heq
  filter_upwards [h1, h2] with ε e1 e2
  exact ⟨e1, e2⟩

/-- Paper eq. (90), the factor `σ_blk`, on the right of the collision: for small `ε > 0` the
branches are ordered lexicographically by `(γ i, lam i)`, where `γ` is the colliding fiber. -/
theorem IsBranchData.eventually_lt_iff_pos (hb : IsBranchData α β u v x lam) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j : Fin n, x i ε < x j ε ↔
      (sortedRoots n (rootPoly α ⊞[n] rootPoly β) i
          < sortedRoots n (rootPoly α ⊞[n] rootPoly β) j ∨
        (sortedRoots n (rootPoly α ⊞[n] rootPoly β) i
            = sortedRoots n (rootPoly α ⊞[n] rootPoly β) j ∧ lam i < lam j)) := by
  filter_upwards [hb.eventually_branch_order.filter_mono (nhdsGT_le_nhdsNE 0),
    self_mem_nhdsWithin] with ε hord hε i j
  have hpos : (0 : ℝ) < ε := hε
  constructor
  · intro hx
    rcases lt_trichotomy (sortedRoots n (rootPoly α ⊞[n] rootPoly β) i)
      (sortedRoots n (rootPoly α ⊞[n] rootPoly β) j) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have hij : i ≠ j := fun hh ↦ absurd hx (by rw [hh]; exact lt_irrefl _)
      have hq : (x i ε - x j ε) / ε < 0 := div_neg_of_neg_of_pos (by linarith) hpos
      rcases mul_pos_iff.1 ((hord i j).2 h hij) with ⟨hq', _⟩ | ⟨_, hd⟩
      · linarith
      · linarith
    · exact absurd ((hord j i).1 h) (by linarith)
  · rintro (h | ⟨h, hlam⟩)
    · exact (hord i j).1 h
    · have hij : i ≠ j := fun hh ↦ absurd hlam (by rw [hh]; exact lt_irrefl _)
      rcases mul_pos_iff.1 ((hord i j).2 h hij) with ⟨_, hd⟩ | ⟨hq, _⟩
      · linarith
      · rcases div_neg_iff.1 hq with ⟨_, hε'⟩ | ⟨hx', _⟩
        · linarith
        · linarith

/-- Paper eq. (90), the factor `σ_blk`, on the left of the collision: for small `ε < 0` the
branches are ordered lexicographically by `(γ i, -lam i)`. Comparing with
`IsBranchData.eventually_lt_iff_pos`: the blocks of equal `γ` — the clusters of the collision —
come out in the reverse order, which is exactly the block reversal of paper eq. (90). -/
theorem IsBranchData.eventually_lt_iff_neg (hb : IsBranchData α β u v x lam) :
    ∀ᶠ ε in 𝓝[<] (0 : ℝ), ∀ i j : Fin n, x i ε < x j ε ↔
      (sortedRoots n (rootPoly α ⊞[n] rootPoly β) i
          < sortedRoots n (rootPoly α ⊞[n] rootPoly β) j ∨
        (sortedRoots n (rootPoly α ⊞[n] rootPoly β) i
            = sortedRoots n (rootPoly α ⊞[n] rootPoly β) j ∧ lam j < lam i)) := by
  filter_upwards [hb.eventually_branch_order.filter_mono (nhdsLT_le_nhdsNE 0),
    self_mem_nhdsWithin] with ε hord hε i j
  have hneg : ε < (0 : ℝ) := hε
  constructor
  · intro hx
    rcases lt_trichotomy (sortedRoots n (rootPoly α ⊞[n] rootPoly β) i)
      (sortedRoots n (rootPoly α ⊞[n] rootPoly β) j) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have hij : i ≠ j := fun hh ↦ absurd hx (by rw [hh]; exact lt_irrefl _)
      have hq : 0 < (x i ε - x j ε) / ε := div_pos_of_neg_of_neg (by linarith) hneg
      rcases mul_pos_iff.1 ((hord i j).2 h hij) with ⟨_, hd⟩ | ⟨hq', _⟩
      · linarith
      · linarith
    · exact absurd ((hord j i).1 h) (by linarith)
  · rintro (h | ⟨h, hlam⟩)
    · exact (hord i j).1 h
    · have hij : i ≠ j := fun hh ↦ absurd hlam (by rw [hh]; exact lt_irrefl _)
      rcases mul_pos_iff.1 ((hord i j).2 h hij) with ⟨hq, _⟩ | ⟨_, hd⟩
      · rcases div_pos_iff.1 hq with ⟨_, hε'⟩ | ⟨hx', _⟩
        · linarith
        · linarith
      · linarith

end Branches

/-! ### Paper Corollary 7.5: every ordered composition is realised -/

/-- The multiplicity of `b j` in the fiber built for paper Corollary 7.5 is the size of the
`j`-th block of the composition. -/
theorem rootMultiplicity_rootPoly_index (c : Composition n) {b : Fin c.length → ℝ}
    (hb : Function.Injective b) (j : Fin c.length) :
    (rootPoly fun i ↦ b (c.index i)).rootMultiplicity (b j) = c.blocksFun j := by
  have hset : ({i | b (c.index i) = b j} : Finset (Fin n))
      = ({i | c.index i = j} : Finset (Fin n)) := by
    ext i
    simp [hb.eq_iff]
  rw [rootMultiplicity_rootPoly, hset, c.card_index_eq j]

/-- Paper Corollary 7.5: through every fixed simple base pair `α, β` and for every ordered
composition `c` of `n` with a strictly increasing choice `b` of block values there is a
velocity direction whose fiber at `[y : t] = [-1 : 1]` has exactly the multiplicities of `c`;
and every parameter with `y + t ≠ 0` — that is, every parameter not proportional to `[-1 : 1]`
— has a simple fiber, so that fiber is the *unique* singular real one. -/
theorem exists_velocity_fiber_eq {α : Fin n → ℝ} (hα : Function.Injective α) (β : Fin n → ℝ)
    (c : Composition n) (b : Fin c.length → ℝ) (hb : StrictMono b) :
    ∃ u v : Fin n → ℝ,
      curvePoly α β u v (-1) 1 = rootPoly (fun i ↦ b (c.index i)) ∧
      sortedRoots n (curvePoly α β u v (-1) 1) = (fun i ↦ b (c.index i)) ∧
      (∀ y t : ℝ, y + t ≠ 0 → SimpleRooted (curvePoly α β u v y t)) ∧
      ∀ j : Fin c.length,
        (curvePoly α β u v (-1) 1).rootMultiplicity (b j) = c.blocksFun j := by
  have h1 : (-1 : ℝ) • α + (1 : ℝ) • α = 0 := by
    rw [← add_smul, neg_add_cancel, zero_smul]
  have h2 : ((-1 : ℝ) • β + (1 : ℝ) • fun i ↦ β i + b (c.index i))
      = fun i ↦ b (c.index i) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
    ring
  have hfib : curvePoly α β α (fun i ↦ β i + b (c.index i)) (-1) 1
      = rootPoly (fun i ↦ b (c.index i)) := by
    rw [curvePoly, h1, h2]
    exact rootPoly_zero_conv (natDegree_rootPoly _).le
  have hmono : Monotone (fun i ↦ b (c.index i)) := hb.monotone.comp c.monotone_index
  refine ⟨α, fun i ↦ β i + b (c.index i), hfib, ?_, fun y t hyt ↦ ?_, fun j ↦ ?_⟩
  · rw [hfib, sortedRoots_rootPoly hmono]
  · have hsum : y • α + t • α = (y + t) • α := (add_smul y t α).symm
    rw [curvePoly, hsum]
    exact SimpleRooted.conv_of_left
      ((simpleRooted_rootPoly_iff _).2 (hα.const_smul hyt))
      (realRooted_rootPoly _) (natDegree_rootPoly _) (natDegree_rootPoly _)
  · rw [hfib]
    exact rootMultiplicity_rootPoly_index c hb.injective j

end FiniteFree
