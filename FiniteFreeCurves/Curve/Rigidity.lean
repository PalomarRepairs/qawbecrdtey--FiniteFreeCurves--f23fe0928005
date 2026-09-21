module

public import FiniteFreeCurves.Curve.Collision
public import FiniteFreeCurves.Convolution.Moments

@[expose] public section

/-!
# Lemma 3.4: rigidity of an affine convolution trajectory

Book chapter 7 §1, paper Lemma 3.4 and eq. (41). Both theorems of this file take the same
hypothesis: the output roots move along straight lines,

  `P_{α + tu} ⊞[n] P_{β + tv} = P_{γ + tz}`   for every `t : ℝ`,

which is the paper's `Ω(α + tu, β + tv) = γ + tz` "as unordered root multisets" — two monic
real-rooted polynomials of the same degree have the same root multiset exactly when they are
equal, so the polynomial form says neither more nor less, and it is what both the producer of
the hypothesis (a splitting of `h_w`, `Curve/Split.lean`) and the consumers work with. Nothing
here mentions `curvePoly`: Lemma 3.4 is a statement about the convolution, and the fiber of
`h_w` over the line `y = 1` is that convolution (`curvePoly_one`).

* `variance_add_smul_of_affine`: the hypothesis turned into variance additivity at each
  time, `Var(γ + tz) = Var(α + tu) + Var(β + tv)`. Both theorems below are read off it.
* `variance_velocity_add`: along such a trajectory the velocity variances add,
  `Var z = Var u + Var v`. This is variance additivity differentiated twice — the
  `t²`-coefficient of the quadratic identity `Var(γ + tz) = Var(α + tu) + Var(β + tv)`,
  extracted as the second difference at `t = 0, ±1` (`variance_add_add_variance_sub`,
  `Polynomial/Statistics.lean`), so that neither side has to be seen as a polynomial in `t`.
  It is what **replaces the paper's one use of Theorem 1.1** in the proof of Theorem 1.2 (book
  §7.2.2): where the paper says "if all `zᵢ` are equal then `z = 0`, and the zero-defect
  identity gives `‖w‖ = 0`", here a constant `z` has `Var z = 0`, hence `Var u = Var v = 0`,
  hence `u` and `v` are constant. This is why the split classification needs no
  Helton–Vinnikov theorem, and also why it needs no reduction to the separately centered
  space: those two constants are exactly the `a` and `b` of paper eq. (11).
* `exists_common_collapse`: Lemma 3.4 itself. If `z` is *not* constant, the three families
  collapse simultaneously at one nonzero time.

The proof of the last is the paper's. Two output lines with different slopes meet; Lemma 3.3
(`collision_time_unique`) makes every meeting happen at that one time `t₀`, which is nonzero
because `γ` is simple — and that `γ` is simple is not a hypothesis but a consequence of the
trajectory at `t = 0` and the simplicity of `α` (Fujie's theorem,
`SimpleRooted.conv_of_left`). At `t₀` all output lines take the same value: otherwise a line `k`
misses the common value, so it can never meet the two lines `i₀`, `j₀` that do meet there — a
meeting would have to happen at `t₀` — so it is parallel to both, and `z i₀ = z j₀`,
contradicting the choice of `i₀`, `j₀`. Finally the output at `t₀` has zero variance, and
variance additivity writes `0` as a sum of two nonnegative terms.
-/

open Polynomial Finset

namespace FiniteFree

variable {n : ℕ} {α β u v γ z : Fin n → ℝ}

/-- Variance additivity read along the trajectory: at every time the variance of the output
is the sum of the two input variances. The output is given as an unsorted vector `γ + tz`, and
sorting does not change a variance (`sortedRoots_rootPoly_comp_sort`, `variance_comp_perm`), so
no ordering of the output roots has to be exhibited. Both theorems below start here. -/
theorem variance_add_smul_of_affine
    (hΩ : ∀ t : ℝ, rootPoly (α + t • u) ⊞[n] rootPoly (β + t • v) = rootPoly (γ + t • z))
    (t : ℝ) : variance (γ + t • z) = variance (α + t • u) + variance (β + t • v) := by
  have h := variance_sortedRoots_conv (α + t • u) (β + t • v) (realRooted_rootPoly_conv _ _)
  rwa [hΩ t, sortedRoots_rootPoly_comp_sort, variance_comp_perm] at h

/-- Paper eq. (41) differentiated twice (book §7.2.2, Milestone `ms:constant-output`): along
an affine output trajectory the velocity variances add. In particular a trajectory whose
output lines are all parallel — `z` constant, so `Var z = 0` — has constant input velocities.
This is the statement that replaces the use of the matrix defect in the proof of
Theorem 1.2. -/
theorem variance_velocity_add
    (hΩ : ∀ t : ℝ, rootPoly (α + t • u) ⊞[n] rootPoly (β + t • v) = rootPoly (γ + t • z)) :
    variance z = variance u + variance v := by
  have h0 := variance_add_smul_of_affine hΩ 0
  have h1 := variance_add_smul_of_affine hΩ 1
  have hm1 := variance_add_smul_of_affine hΩ (-1)
  simp only [zero_smul, add_zero, one_smul, neg_one_smul, ← sub_eq_add_neg] at h0 h1 hm1
  have vz := variance_add_add_variance_sub γ z
  have vu := variance_add_add_variance_sub α u
  have vv := variance_add_add_variance_sub β v
  linarith

/-- Paper Lemma 3.4, Milestone `ms:lemma34`: rigidity of an affine convolution trajectory. If
the output roots of two affinely moving simple inputs travel along lines that are not all
parallel, then at one nonzero time each of the three families collapses to a single point.

No hypothesis on `n`: `hz` already forces `2 ≤ n`. -/
theorem exists_common_collapse (hα : Function.Injective α) (hβ : Function.Injective β)
    (hΩ : ∀ t : ℝ, rootPoly (α + t • u) ⊞[n] rootPoly (β + t • v) = rootPoly (γ + t • z))
    (hz : ∃ i j, z i ≠ z j) :
    ∃ t₀ : ℝ, t₀ ≠ 0 ∧ (∀ i j, α i + t₀ * u i = α j + t₀ * u j) ∧
      (∀ i j, β i + t₀ * v i = β j + t₀ * v j) ∧
      (∀ i j, γ i + t₀ * z i = γ j + t₀ * z j) := by
  -- `γ` lists the roots of the output at time `0`, which is simple because `α` is
  have hγ : Function.Injective γ := by
    have h0 := hΩ 0
    simp only [zero_smul, add_zero] at h0
    exact (simpleRooted_rootPoly_iff γ).1 (h0 ▸ ((simpleRooted_rootPoly_iff α).2 hα).conv_of_left
      (realRooted_rootPoly β) (natDegree_rootPoly α) (natDegree_rootPoly β))
  -- two output lines with distinct slopes meet somewhere
  have hmeet : ∀ k l : Fin n, z k ≠ z l → ∃ s : ℝ, γ k + s * z k = γ l + s * z l := by
    refine fun k l hkl ↦ ⟨(γ l - γ k) / (z k - z l), ?_⟩
    have h : z k - z l ≠ 0 := sub_ne_zero.2 hkl
    field_simp
    ring
  -- a meeting of two output lines is a repeated root of the fiber
  have hcoll : ∀ (s : ℝ) (i j : Fin n), i ≠ j → γ i + s * z i = γ j + s * z j →
      ¬ (rootPoly (α + s • u) ⊞[n] rootPoly (β + s • v)).roots.Nodup := by
    intro s i j hij hval hnd
    rw [hΩ s, nodup_roots_rootPoly_iff] at hnd
    exact hij (hnd (show (γ + s • z) i = (γ + s • z) j by simpa using hval))
  obtain ⟨i₀, j₀, hz₀⟩ := hz
  have hij₀ : i₀ ≠ j₀ := fun h ↦ hz₀ (by rw [h])
  obtain ⟨t₀, ht₀meet⟩ := hmeet i₀ j₀ hz₀
  -- Lemma 3.3: every meeting of two output lines happens at this one time
  have huniq : ∀ (s : ℝ) (i j : Fin n), i ≠ j → γ i + s * z i = γ j + s * z j → s = t₀ :=
    fun s i j hij hval ↦
      collision_time_unique hα hβ (hcoll s i j hij hval) (hcoll t₀ i₀ j₀ hij₀ ht₀meet)
  have ht₀ : t₀ ≠ 0 := fun h0 ↦ hij₀ (hγ (by simpa [h0] using ht₀meet))
  -- two output lines that do not meet at `t₀` never meet, so they are parallel
  have hpar : ∀ k l : Fin n, k ≠ l → γ k + t₀ * z k ≠ γ l + t₀ * z l → z k = z l := by
    intro k l hkl hne
    by_contra hzkl
    obtain ⟨s, hs⟩ := hmeet k l hzkl
    exact hne (huniq s k l hkl hs ▸ hs)
  -- so at `t₀` all output lines take one and the same value
  have hall : ∀ k : Fin n, γ k + t₀ * z k = γ i₀ + t₀ * z i₀ := by
    intro k
    by_contra hk
    have hkj : γ k + t₀ * z k ≠ γ j₀ + t₀ * z j₀ := fun h ↦ hk (h.trans ht₀meet.symm)
    exact hz₀ ((hpar k i₀ (fun h ↦ hk (by rw [h])) hk).symm.trans
      (hpar k j₀ (fun h ↦ hkj (by rw [h])) hkj))
  -- the output variance at `t₀` is zero, and variance additivity splits it in two
  have hvar : variance (α + t₀ • u) + variance (β + t₀ • v) = 0 := by
    rw [← variance_add_smul_of_affine hΩ t₀, variance_eq_zero_iff]
    exact fun i j ↦ by simpa using (hall i).trans (hall j).symm
  have hvu : variance (α + t₀ • u) = 0 := by
    have := variance_nonneg (α + t₀ • u)
    have := variance_nonneg (β + t₀ • v)
    linarith
  have hvv : variance (β + t₀ • v) = 0 := by linarith
  exact ⟨t₀, ht₀, fun i j ↦ by simpa using (variance_eq_zero_iff _).1 hvu i j,
    fun i j ↦ by simpa using (variance_eq_zero_iff _).1 hvv i j,
    fun i j ↦ (hall i).trans (hall j).symm⟩

end FiniteFree
