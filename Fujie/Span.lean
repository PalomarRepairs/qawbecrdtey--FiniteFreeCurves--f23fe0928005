module

public import FiniteFreeCurves.Polynomial.RealRooted
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# The span of a polynomial and its cofactors

Lemma A.1 of `Fuj26`: if `∏ᵢ (X - γᵢ)` has distinct roots then it and its cofactors
`∏_{j ≠ i} (X - γⱼ)` span the polynomials of degree `≤ card`. This file proves the form the
Fujie subproject uses (book, chapter on Fujie's theorem, §"The span lemma"): a linear map
that kills `g · ∏ᵢ (X - γᵢ)` and every `g · ∏_{j ≠ i} (X - γⱼ)` kills `g · h` for every `h` of
degree `≤ card`. The proof is Lagrange interpolation at the nodes `γᵢ` (Mathlib's
`Lagrange.interpolate`): after subtracting the right multiple of the nodal polynomial, `h` has
degree `< card`, so it is the interpolation of its values, a combination of the Lagrange basis
polynomials, which are the cofactors up to nonzero constants.

The second half writes a real-rooted polynomial all of whose roots other than `α` are simple
as `c · (X - α)^m · ∏_{γ ≠ α} (X - γ)` with `m` the multiplicity of `α`
(`eq_smul_pow_mul_nodal`); this is the shape to which the span lemma is applied.
-/

open Polynomial Finset FiniteFree

namespace Fujie

/-- The span lemma: a linear map killing `g · nodal s` and every `g · nodal (s.erase γ)` kills
`g · h` for every `h` of degree `≤ #s`. -/
theorem map_mul_eq_zero_of_natDegree_le {M : Type*} [AddCommGroup M] [Module ℝ M]
    (L : ℝ[X] →ₗ[ℝ] M) (g : ℝ[X]) (s : Finset ℝ) (h0 : L (g * Lagrange.nodal s id) = 0)
    (h1 : ∀ γ ∈ s, L (g * Lagrange.nodal (s.erase γ) id) = 0) {h : ℝ[X]}
    (hh : h.natDegree ≤ s.card) : L (g * h) = 0 := by
  set r := h - h.coeff s.card • Lagrange.nodal s id with hr
  have hdeg : r.degree < s.card := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [hr, coeff_sub, coeff_smul, smul_eq_mul]
    rcases hm.lt_or_eq with hlt | heq
    · rw [coeff_eq_zero_of_natDegree_lt (hh.trans_lt hlt),
        coeff_eq_zero_of_natDegree_lt (p := Lagrange.nodal s id) (n := m)
          (by rw [Lagrange.natDegree_nodal]; exact hlt)]
      ring
    · have hc := (Lagrange.nodal_monic (s := s) (v := (id : ℝ → ℝ))).coeff_natDegree
      rw [Lagrange.natDegree_nodal] at hc
      rw [← heq, hc]
      ring
  have hr' := Lagrange.eq_interpolate (Set.injOn_id _) hdeg
  have hgr : L (g * r) = 0 := by
    rw [hr', Lagrange.interpolate_apply, Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, ← Lagrange.nodal_erase_eq_nodal_div hi]
    have hsm : g * (C (r.eval (id i)) * (C (Lagrange.nodalWeight s id i) *
        Lagrange.nodal (s.erase i) id)) =
        (r.eval (id i) * Lagrange.nodalWeight s id i) • (g * Lagrange.nodal (s.erase i) id) := by
      rw [smul_eq_C_mul, C_mul]; ring
    rw [hsm, map_smul, h1 i hi, smul_zero]
  have hsplit : g * h = g * r + h.coeff s.card • (g * Lagrange.nodal s id) := by
    rw [hr, mul_sub, mul_smul_comm, sub_add_cancel]
  rw [hsplit, map_add, hgr, map_smul, h0, smul_zero, add_zero]

/-- The roots of a real-rooted polynomial all of whose roots other than `α` are simple:
`α` with its multiplicity, plus the other distinct roots once each. -/
theorem roots_eq_replicate_add_erase {p : ℝ[X]} (hp0 : p ≠ 0) (α : ℝ)
    (hs : ∀ β, β ≠ α → p.rootMultiplicity β ≤ 1) :
    p.roots = Multiset.replicate (p.rootMultiplicity α) α + (p.roots.toFinset.erase α).val := by
  ext β
  rw [Multiset.count_add, Multiset.count_replicate, count_roots]
  by_cases hβ : β = α
  · subst hβ
    rw [if_pos rfl, Multiset.count_eq_zero_of_notMem
      (fun h ↦ (Finset.mem_erase.1 h).1 rfl), add_zero]
  · rw [if_neg (Ne.symm hβ), zero_add]
    by_cases hmem : β ∈ p.roots
    · rw [Multiset.count_eq_one_of_mem (Finset.nodup _)
        (Finset.mem_erase.2 ⟨hβ, Multiset.mem_toFinset.2 hmem⟩)]
      have h1 := hs β hβ
      have h2 := (rootMultiplicity_pos hp0).2 ((mem_roots hp0).1 hmem)
      lia
    · rw [Multiset.count_eq_zero_of_notMem
        (fun h ↦ hmem (Multiset.mem_toFinset.1 (Finset.mem_erase.1 h).2)),
        rootMultiplicity_eq_zero (mt (mem_roots hp0).2 hmem)]

/-- The degree count behind `roots_eq_replicate_add_erase`: the degree is the multiplicity of
`α` plus the number of other distinct roots. -/
theorem natDegree_eq_rootMultiplicity_add_card {p : ℝ[X]} (hp : RealRooted p) (hp0 : p ≠ 0)
    (α : ℝ) (hs : ∀ β, β ≠ α → p.rootMultiplicity β ≤ 1) :
    p.natDegree = p.rootMultiplicity α + (p.roots.toFinset.erase α).card := by
  have h := roots_eq_replicate_add_erase hp0 α hs
  rw [hp.natDegree_eq_card_roots]
  conv_lhs => rw [h]
  rw [Multiset.card_add, Multiset.card_replicate, Finset.card_val]

/-- A real-rooted polynomial all of whose roots other than `α` are simple, through its
distinct roots: `p = c · (X - α)^m · ∏_{γ ≠ α} (X - γ)`, `m` the multiplicity of `α`. -/
theorem eq_smul_pow_mul_nodal {p : ℝ[X]} (hp : RealRooted p) (α : ℝ)
    (hs : ∀ β, β ≠ α → p.rootMultiplicity β ≤ 1) :
    p = p.leadingCoeff • ((X - C α) ^ p.rootMultiplicity α *
      Lagrange.nodal (p.roots.toFinset.erase α) id) := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hp.natDegree_eq_card_roots.symm
  conv_lhs => rw [← h, roots_eq_replicate_add_erase hp0 α hs]
  rw [smul_eq_C_mul, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Lagrange.nodal_eq, Finset.prod_eq_multiset_prod]
  rfl

/-- The cofactor of a simple root `γ ≠ α` of such a polynomial. -/
theorem eq_X_sub_C_mul_of_mem_erase {p : ℝ[X]} (hp : RealRooted p) (α : ℝ)
    (hs : ∀ β, β ≠ α → p.rootMultiplicity β ≤ 1) {γ : ℝ} (hγ : γ ∈ p.roots.toFinset.erase α) :
    p = (X - C γ) * (p.leadingCoeff • ((X - C α) ^ p.rootMultiplicity α *
      Lagrange.nodal ((p.roots.toFinset.erase α).erase γ) id)) := by
  conv_lhs => rw [eq_smul_pow_mul_nodal hp α hs, Lagrange.nodal_eq_mul_nodal_erase hγ]
  simp only [id, smul_eq_C_mul]
  ring

/-- A real-rooted polynomial with only simple roots has as many distinct roots as its degree. -/
theorem card_roots_toFinset_eq_natDegree {p : ℝ[X]} (hp : RealRooted p)
    (h : ∀ β, p.rootMultiplicity β ≤ 1) : p.roots.toFinset.card = p.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (Multiset.nodup_iff_count_le_one.2 fun β ↦ by
    rw [count_roots]; exact h β), hp.natDegree_eq_card_roots]

/-- The multiplicity of a root is at most the degree. -/
theorem _root_.Polynomial.rootMultiplicity_le_natDegree {p : ℝ[X]} (hp : p ≠ 0) (a : ℝ) :
    p.rootMultiplicity a ≤ p.natDegree := by
  have := natDegree_le_of_dvd (pow_rootMultiplicity_dvd p a) hp
  rwa [(monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one] at this

end Fujie
