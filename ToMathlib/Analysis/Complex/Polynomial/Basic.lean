module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

/-!
# Real interpolation of conjugation-symmetric data

Destined for `Mathlib/Analysis/Complex/Polynomial/Basic.lean`, next to
`Polynomial.mul_star_dvd_of_aeval_eq_zero_im_ne_zero`. The merge costs one import,
`Mathlib.LinearAlgebra.Lagrange`.

* `Polynomial.conj_mem_aroots`, `Polynomial.conj_mem_toFinset_aroots`: the complex roots of a
  real polynomial are closed under conjugation.
* `Polynomial.splits_iff_forall_aroots_im_eq_zero`: a real polynomial splits over `ℝ` iff all
  its complex roots are real.
* `Polynomial.exists_aeval_eq_of_conj_mem`: on a finite set of complex numbers closed under
  conjugation, data compatible with conjugation is interpolated by a polynomial with *real*
  coefficients. The complex Lagrange interpolant is fixed by conjugation (uniqueness of the
  interpolant), so its coefficients are real.
-/

open Polynomial ComplexConjugate

namespace Polynomial

variable {f : ℝ[X]}

/-- The complex roots of a real polynomial are closed under conjugation. -/
theorem conj_mem_aroots {z : ℂ} (hz : z ∈ f.aroots ℂ) : conj z ∈ f.aroots ℂ := by
  rw [mem_aroots] at hz ⊢
  exact ⟨hz.1, by rw [aeval_conj, hz.2, map_zero]⟩

/-- The distinct complex roots of a real polynomial are closed under conjugation. -/
theorem conj_mem_toFinset_aroots {z : ℂ} (hz : z ∈ (f.aroots ℂ).toFinset) :
    conj z ∈ (f.aroots ℂ).toFinset :=
  Multiset.mem_toFinset.2 (conj_mem_aroots (Multiset.mem_toFinset.1 hz))

/-- A real polynomial splits over `ℝ` iff all its complex roots are real. -/
theorem splits_iff_forall_aroots_im_eq_zero : f.Splits ↔ ∀ z ∈ f.aroots ℂ, z.im = 0 := by
  constructor
  · intro hs z hz
    rw [aroots_def, ← roots_map_of_injective_of_card_eq_natDegree (algebraMap ℝ ℂ).injective
      (splits_iff_card_roots.1 hs), Multiset.mem_map] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact Complex.ofReal_im x
  · intro h
    rw [splits_iff_exists_multiset]
    refine ⟨(f.aroots ℂ).map Complex.re, Polynomial.map_injective _ (algebraMap ℝ ℂ).injective ?_⟩
    rw [Polynomial.map_mul, map_C, Polynomial.map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    conv_lhs => rw [(IsAlgClosed.splits (f.map (algebraMap ℝ ℂ))).eq_prod_roots, ← aroots_def,
      leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]
    congr 2
    refine Multiset.map_congr rfl fun z hz ↦ ?_
    simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
    congr 2
    exact (Complex.ext (by simp) (by simp [h z hz])).symm

end Polynomial

/-- Real Lagrange interpolation: conjugation-compatible data on a conjugation-closed finite set
of complex numbers is interpolated by a real polynomial. -/
theorem Polynomial.exists_aeval_eq_of_conj_mem {S : Finset ℂ} (hS : ∀ z ∈ S, conj z ∈ S)
    {r : ℂ → ℂ} (hr : ∀ z ∈ S, r (conj z) = conj (r z)) :
    ∃ p : ℝ[X], ∀ z ∈ S, aeval z p = r z := by
  set P : ℂ[X] := Lagrange.interpolate S id r with hPdef
  have hP : ∀ z ∈ S, P.eval z = r z := fun z hz ↦
    Lagrange.eval_interpolate_at_node r (Set.injOn_id _) hz
  -- the interpolant is fixed by conjugation, by uniqueness of the interpolant
  have hconj : P.map (starRingEnd ℂ) = P := by
    conv_rhs => rw [hPdef]
    refine Lagrange.eq_interpolate_of_eval_eq r (Set.injOn_id _) ?_ ?_
    · rw [degree_map]
      exact Lagrange.degree_interpolate_lt r (Set.injOn_id _)
    · intro z hz
      rw [id, eval_map]
      nth_rewrite 1 [← Complex.conj_conj z]
      rw [eval₂_at_apply, hP _ (hS z hz), hr z hz, Complex.conj_conj]
  -- so its coefficients are real
  obtain ⟨p, hp⟩ := (mem_map_range (algebraMap ℝ ℂ)).2 fun n ↦ by
    have : conj (P.coeff n) = P.coeff n := by
      conv_rhs => rw [← hconj]
      rw [coeff_map]
    obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.1 this
    exact ⟨x, hx.symm⟩
  refine ⟨p, fun z hz ↦ ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, ← coe_mapRingHom, hp, hP z hz]

/-- If `-1` is not a square in a field `k` over `ℝ`, then every element of `k` algebraic over
`ℝ` lies in `ℝ`: an irreducible real polynomial has degree at most two, and a real quadratic
without real roots has negative discriminant, so its roots are square roots of negative numbers.

In other words, `ℝ` is relatively algebraically closed in such a `k`; the hypothesis cannot be
dropped, as `ℂ` shows. -/
theorem Real.exists_algebraMap_eq_of_isAlgebraic {k : Type*} [Field k] [Algebra ℝ k]
    (hk : ¬ IsSquare (-1 : k)) {y : k} (hy : IsAlgebraic ℝ y) :
    ∃ r : ℝ, algebraMap ℝ k r = y := by
  have hint : IsIntegral ℝ y := hy.isIntegral
  have hmm : (minpoly ℝ y).Monic := minpoly.monic hint
  have hirr : Irreducible (minpoly ℝ y) := minpoly.irreducible hint
  have hroot : (Polynomial.aeval y) (minpoly ℝ y) = 0 := minpoly.aeval ℝ y
  rcases show (minpoly ℝ y).natDegree = 1 ∨ (minpoly ℝ y).natDegree = 2 by
    have := hirr.natDegree_pos
    have := hirr.natDegree_le_two
    lia with hd | hd
  · refine ⟨-(minpoly ℝ y).coeff 0, ?_⟩
    rw [hmm.eq_X_add_C hd] at hroot
    simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hroot
    rw [map_neg]
    linear_combination -hroot
  · exfalso
    set p := (minpoly ℝ y).coeff 1 with hp
    set q := (minpoly ℝ y).coeff 0 with hq
    have hc2 : (minpoly ℝ y).coeff 2 = 1 := by rw [← hd, hmm.coeff_natDegree]
    have hy2 : y * y + algebraMap ℝ k p * y + algebraMap ℝ k q = 0 := by
      rw [Polynomial.aeval_eq_sum_range, hd] at hroot
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc2, ← hp, ← hq] at hroot
      simp only [Algebra.smul_def, map_one] at hroot
      linear_combination hroot
    have hD : discrim 1 p q < 0 := by
      by_contra hD
      push Not at hD
      obtain ⟨r, hr⟩ := exists_quadratic_eq_zero one_ne_zero
        ⟨Real.sqrt (discrim 1 p q), (Real.mul_self_sqrt hD).symm⟩
      have hdvd : Polynomial.X - Polynomial.C r ∣ minpoly ℝ y := by
        refine Polynomial.dvd_iff_isRoot.2 ?_
        rw [Polynomial.IsRoot, Polynomial.eval_eq_sum_range, hd]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc2, ← hp, ← hq]
        linear_combination hr
      obtain ⟨g, hg⟩ := hdvd
      have hXC : ¬ IsUnit (Polynomial.X - Polynomial.C r) := by
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_X_sub_C]
        exact one_ne_zero
      have hg0 : g ≠ 0 := fun h ↦ hmm.ne_zero (by rw [hg, h, mul_zero])
      have hgdeg : g.natDegree = 1 := by
        have hmul := congrArg Polynomial.natDegree hg
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hg0,
          Polynomial.natDegree_X_sub_C] at hmul
        lia
      refine (hirr.isUnit_or_isUnit hg).elim hXC fun hu ↦ ?_
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hg0, hgdeg] at hu
      exact one_ne_zero (Nat.cast_injective hu)
    refine hk ⟨(2 * y + algebraMap ℝ k p) / algebraMap ℝ k (Real.sqrt (-discrim 1 p q)), ?_⟩
    have hd0 : Real.sqrt (-discrim 1 p q) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have hdk : algebraMap ℝ k (Real.sqrt (-discrim 1 p q)) ≠ 0 :=
      fun h ↦ hd0 ((algebraMap ℝ k).injective (by rw [h, map_zero]))
    have hsq : algebraMap ℝ k (Real.sqrt (-discrim 1 p q))
        * algebraMap ℝ k (Real.sqrt (-discrim 1 p q)) = -algebraMap ℝ k (discrim 1 p q) := by
      rw [← map_mul, Real.mul_self_sqrt (by linarith), map_neg]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hdk hdk), hsq]
    have hdis : algebraMap ℝ k (discrim 1 p q) = algebraMap ℝ k p * algebraMap ℝ k p
        - 4 * algebraMap ℝ k q := by
      rw [discrim, map_sub, map_mul, map_mul, map_pow, map_ofNat, map_one, mul_one]
      ring
    rw [hdis]
    linear_combination (-4 : k) * hy2
