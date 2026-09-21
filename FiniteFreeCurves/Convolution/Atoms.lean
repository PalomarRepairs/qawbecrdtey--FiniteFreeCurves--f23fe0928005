module

public import FiniteFreeCurves.Convolution.RealRooted
public import Fujie.Statement
public import ToMathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# Atoms and simplicity of the output: the consumer of Fujie's theorem

Fujie's atom theorem, part (ii), `FiniteFree.exists_atom_of_two_le_rootMultiplicity_conv` in
`Fujie/Statement.lean`, says that every repeated root of `p ⊞[n] q` is an atom `a + b` with
`a`, `b` roots of `p`, `q` whose multiplicities add up to `n` plus the multiplicity of `a + b`.
This is the only file of the main library that imports the subproject's statement (book
§3.4.2). The paper uses the theorem through the two halves of its Corollary "Fujie, simple":

* a repeated output root of multiplicity `r ≥ 2` comes from a *collision* `a + b` with
  `m + k = n + r`. That is the atom theorem itself, and it is already phrased in the main
  library's vocabulary, so it is not restated here: a restatement would be a verbatim copy.
  Downstream modules see `exists_atom_of_two_le_rootMultiplicity_conv` through this file's
  `public import` and use it directly, exactly as they use Walsh's `RealRooted.conv` through
  `Convolution/RealRooted.lean`. The invariant is the one on imports — no module of
  `FiniteFreeCurves/` other than this one imports `Fujie/Statement.lean`. What the file *does*
  add for this half is the passage to root vectors,
  `exists_collision_blocks_of_not_nodup`: for `P_ρ ⊞[n] P_σ` a multiplicity becomes the size
  of a *block* of coordinates (`rootMultiplicity_rootPoly`), which is the shape an incidence
  count consumes (`Curve/Collision.lean`). It keeps only the bound `m + k ≥ n + 2`, and that is
  not a loss, because the exact multiplicity stays available from the atom theorem itself;
* if one input is simple-rooted, the output is simple-rooted (`SimpleRooted.conv_of_left`,
  `SimpleRooted.conv_of_right`): a collision would need `m ≤ 1` and `k ≤ n`, hence
  `m + k ≤ n + 1`, while `m + k = n + r ≥ n + 2`. This one does need to be derived, and is
  the content of the file.

The paper points out after Lemma 2.1 that the second consequence is what makes the Jacobian
of the root map well defined at pairs where one input has repeated roots.
-/

open Polynomial Finset

namespace FiniteFree

variable {n : ℕ}

/-- A simple-rooted left input makes the output simple-rooted. -/
theorem SimpleRooted.conv_of_left {p q : ℝ[X]} (hp : SimpleRooted p) (hq : RealRooted q)
    (hpn : p.natDegree = n) (hqn : q.natDegree = n) : SimpleRooted (p ⊞[n] q) := by
  refine ⟨hp.realRooted.conv hq hpn hqn, Multiset.nodup_iff_count_le_one.mpr fun c ↦ ?_⟩
  rw [count_roots]
  by_contra h
  obtain ⟨a, b, -, -, -, hab⟩ := exists_atom_of_two_le_rootMultiplicity_conv hp.realRooted
    hq hpn hqn (c := c) (by lia)
  have h1 : p.rootMultiplicity a ≤ 1 := by
    rw [← count_roots]
    exact Multiset.nodup_iff_count_le_one.mp hp.nodup a
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at h
  have h2 : q.rootMultiplicity b ≤ n := hqn ▸ rootMultiplicity_le_natDegree hq0 b
  lia

/-- A simple-rooted right input makes the output simple-rooted. -/
theorem SimpleRooted.conv_of_right {p q : ℝ[X]} (hp : RealRooted p) (hq : SimpleRooted q)
    (hpn : p.natDegree = n) (hqn : q.natDegree = n) : SimpleRooted (p ⊞[n] q) := by
  rw [conv_comm]
  exact hq.conv_of_left hp hqn hpn

/-- Fujie's atom theorem in root-vector form, paper eq. (39): if `P_ρ ⊞[n] P_σ` has a repeated
root, there are values `a` and `b` whose *blocks* `{i : ρᵢ = a}` and `{j : σⱼ = b}` have at
least `n + 2` elements together. This weak form is all the incidence count of
`Curve/Collision.lean` needs — the exact multiplicity `m + k - n` of the repeated root is
discarded — and it is the form in which Fujie's theorem enters the split classification. -/
theorem exists_collision_blocks_of_not_nodup {ρ σ : Fin n → ℝ}
    (h : ¬ (rootPoly ρ ⊞[n] rootPoly σ).roots.Nodup) :
    ∃ a b : ℝ, n + 2 ≤ #{i | ρ i = a} + #{i | σ i = b} := by
  obtain ⟨c, hc⟩ := not_forall.1 fun H ↦ h (Multiset.nodup_iff_count_le_one.2 H)
  rw [not_le, count_roots] at hc
  obtain ⟨a, b, -, -, -, hab⟩ := exists_atom_of_two_le_rootMultiplicity_conv
    (realRooted_rootPoly ρ) (realRooted_rootPoly σ) (natDegree_rootPoly ρ)
    (natDegree_rootPoly σ) (c := c) (by lia)
  refine ⟨a, b, ?_⟩
  rw [← rootMultiplicity_rootPoly, ← rootMultiplicity_rootPoly, hab]
  lia

end FiniteFree
