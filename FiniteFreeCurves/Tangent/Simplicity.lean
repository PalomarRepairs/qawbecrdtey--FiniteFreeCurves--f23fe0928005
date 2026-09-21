module

public import FiniteFreeCurves.Tangent.Convolution
public import FiniteFreeCurves.Convolution.Atoms
public import FiniteFreeCurves.Convolution.Multiplicity
public import ToMathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# Lemma 6.2: simplicity of the tangent configuration

Paper Lemma 6.2, book chapter 10 §1.4: if the output has simple roots at even one parameter
value, then every tangent polynomial is simple-rooted.

The proof here is the paper's, with its analytic last step removed. Suppose `Q` has a root `c`
of multiplicity `ρ ≥ 2`. Fujie's atom theorem in degree `r` makes `c = u₀ + v₀` an atom of the
two normalized derivatives, with multiplicities `μ, ν ≤ r` adding up to `r + ρ`, so both are at
least `ρ`; Rolle (`RealRooted.rootMultiplicity_iterate_derivative`) lifts them to velocities
`u₀`, `v₀` occurring `M = μ + (m - r)` and `K = ν + (k - r)` times inside the two blocks. The
`M` indices of the first block with velocity `u₀` satisfy `αᵢ + εuᵢ = a + εu₀` for *every* `ε`,
and likewise for the second, so Fujie's part (i) gives a root of multiplicity at least
`M + K - n = ρ` at `a + b + εc` in every fiber.

The paper then says "the discriminant vanishes on a punctured interval, hence identically",
because its hypothesis is that `Disc_x(h_ε)` is not the zero polynomial in `ε`. Nothing of the
sort is needed: the blocks at `a + εu₀` and `b + εv₀` can only *grow* with `ε`, never shrink, so
the conclusion holds at every parameter and not merely at small ones
(`le_rootMultiplicity_conv_of_two_le_rootMultiplicity_tangentPoly`). The hypothesis of
`simpleRooted_tangentPoly` is therefore a single simple fiber, which is what every application
supplies, and no discriminant — an object this project does not have — appears.
-/

open Polynomial Finset

namespace FiniteFree

variable {n : ℕ} {α β u v : Fin n → ℝ}

/-- Paper Lemma 6.2, in the form the proof gives: a root `c` of the tangent polynomial of
multiplicity `ρ ≥ 2` is the tangent direction of an output collision of multiplicity at least
`ρ`, at *every* parameter `ε` and not only at small ones. -/
theorem le_rootMultiplicity_conv_of_two_le_rootMultiplicity_tangentPoly (a b : ℝ) {c : ℝ}
    (hc : 2 ≤ (tangentPoly α β u v a b).rootMultiplicity c) (ε : ℝ) :
    (tangentPoly α β u v a b).rootMultiplicity c ≤
      (rootPoly (α + ε • u) ⊞[n] rootPoly (β + ε • v)).rootMultiplicity (a + b + ε * c) := by
  have hrm : tangentDegree α β a b ≤ #(block α a) := tangentDegree_le_card_block_left α β a b
  have hrk : tangentDegree α β a b ≤ #(block β b) := tangentDegree_le_card_block_right α β a b
  have hρr : (tangentPoly α β u v a b).rootMultiplicity c ≤ tangentDegree α β a b := by
    have h := rootMultiplicity_le_natDegree (tangentPoly_monic α β u v a b).ne_zero c
    rwa [natDegree_tangentPoly] at h
  have hmk : #(block α a) + #(block β b) = n + tangentDegree α β a b := by
    have h2r : 2 ≤ tangentDegree α β a b := hc.trans hρr
    simp only [tangentDegree] at h2r ⊢
    lia
  -- Fujie's atom theorem in degree `r`
  obtain ⟨u₀, v₀, huv, -, -, hmul⟩ := exists_atom_of_two_le_rootMultiplicity_conv
    (realRooted_normIterDeriv_blockPoly (block α a) (tangentDegree α β a b) u)
    (realRooted_normIterDeriv_blockPoly (block β b) (tangentDegree α β a b) v)
    (natDegree_normIterDeriv_blockPoly hrm u) (natDegree_normIterDeriv_blockPoly hrk v) hc
  rw [← tangentPoly_eq] at hmul
  set r := tangentDegree α β a b with hrdef
  set m := #(block α a) with hmdef
  set k := #(block β b) with hkdef
  set μ := (normIterDeriv m r (blockPoly u (block α a))).rootMultiplicity u₀ with hμdef
  set ν := (normIterDeriv k r (blockPoly v (block β b))).rootMultiplicity v₀ with hνdef
  have hμr : μ ≤ r := by
    have h := rootMultiplicity_le_natDegree (monic_normIterDeriv_blockPoly hrm u).ne_zero u₀
    rwa [natDegree_normIterDeriv_blockPoly hrm u] at h
  have hνr : ν ≤ r := by
    have h := rootMultiplicity_le_natDegree (monic_normIterDeriv_blockPoly hrk v).ne_zero v₀
    rwa [natDegree_normIterDeriv_blockPoly hrk v] at h
  -- Rolle: the two multiplicities are inherited from the velocity polynomials
  have hμeq : (derivative^[m - r] (blockPoly u (block α a))).rootMultiplicity u₀ = μ :=
    (rootMultiplicity_normIterDeriv _ _ _ _).symm
  have hνeq : (derivative^[k - r] (blockPoly v (block β b))).rootMultiplicity v₀ = ν :=
    (rootMultiplicity_normIterDeriv _ _ _ _).symm
  have hMU : #{i ∈ block α a | u i = u₀} = μ + (m - r) := by
    rw [← rootMultiplicity_blockPoly u (block α a) u₀,
      (realRooted_blockPoly u (block α a)).rootMultiplicity_iterate_derivative (m - r)
        (by rw [hμeq]; lia), hμeq]
  have hKV : #{j ∈ block β b | v j = v₀} = ν + (k - r) := by
    rw [← rootMultiplicity_blockPoly v (block β b) v₀,
      (realRooted_blockPoly v (block β b)).rootMultiplicity_iterate_derivative (k - r)
        (by rw [hνeq]; lia), hνeq]
  -- those indices keep their common value at every parameter
  have hsubU : {i ∈ block α a | u i = u₀} ⊆ block (α + ε • u) (a + ε * u₀) := fun i hi ↦ by
    simp only [mem_filter, mem_block, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [hi.1, hi.2]
  have hsubV : {j ∈ block β b | v j = v₀} ⊆ block (β + ε • v) (b + ε * v₀) := fun j hj ↦ by
    simp only [mem_filter, mem_block, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
    rw [hj.1, hj.2]
  have hcU := card_le_card hsubU
  have hcV := card_le_card hsubV
  -- Fujie's part (i) in degree `n`
  have hmult := rootMultiplicity_conv_add (n := n) (rootPoly_monic (α + ε • u)).ne_zero
    (rootPoly_monic (β + ε • v)).ne_zero (natDegree_rootPoly _).le (natDegree_rootPoly _).le
    (a := a + ε * u₀) (b := b + ε * v₀)
    (by rw [← card_block, ← card_block]; lia)
  rw [← card_block, ← card_block] at hmult
  rw [show a + b + ε * c = a + ε * u₀ + (b + ε * v₀) by rw [← huv]; ring, hmult]
  lia

/-- Paper Lemma 6.2: if one fiber of the affine family has simple roots, then the tangent
polynomial of every pair `(a, b)` is simple-rooted. -/
theorem simpleRooted_tangentPoly {ε₀ : ℝ}
    (h : SimpleRooted (rootPoly (α + ε₀ • u) ⊞[n] rootPoly (β + ε₀ • v))) (a b : ℝ) :
    SimpleRooted (tangentPoly α β u v a b) := by
  refine simpleRooted_of_rootMultiplicity_le_one (realRooted_tangentPoly α β u v a b) fun c ↦ ?_
  by_contra hc
  rw [not_le] at hc
  have h1 := le_rootMultiplicity_conv_of_two_le_rootMultiplicity_tangentPoly a b hc ε₀
  have h2 := h.rootMultiplicity_le_one (a + b + ε₀ * c)
  lia

end FiniteFree
