module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import ToMathlib.Algebra.MvPolynomial.Eval

@[expose] public section

/-!
# Homogeneous polynomials scale under scaling of the point

Destined for `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean`; the merge costs no new import
(`Mathlib/Algebra/Polynomial/AlgebraMap.lean`, for the univariate polynomials that are
substituted, and `Mathlib/Algebra/Polynomial/Roots.lean` are both already reached from there,
the second directly). It uses `MvPolynomial.eval_aeval` from
`ToMathlib/Algebra/MvPolynomial/Eval.lean`, which is destined for
`Mathlib/Algebra/MvPolynomial/Eval.lean`, upstream of this file.

`MvPolynomial.IsHomogeneous.eval_smul`: `eval (c • x) φ = c ^ n * eval x φ` for `φ` homogeneous
of degree `n`. Mathlib has homogeneity as a condition on the support (`IsWeightedHomogeneous`)
and the closure properties of the graded pieces, but not this — the defining property of a
homogeneous function, and the only thing most consumers want from homogeneity.

`MvPolynomial.IsHomogeneous.aeval_C_mul_X` is the same statement with the scalar kept as a
variable: substituting `aᵢ X` for the variable `i` turns a form of degree `d` into
`(eval a φ) Xᵈ`. Applied to a polynomial that is *not* homogeneous it separates the components:
`MvPolynomial.coeff_aeval_C_mul_X` says that the coefficient of `Xᵈ` in the restriction of `φ`
to the line through the origin in the direction `a` is the degree-`d` homogeneous component of
`φ` evaluated at `a`. That is the standard way to read a homogeneous decomposition off one
univariate polynomial, and Mathlib has no form of it.

`MvPolynomial.IsHomogeneous.funext_of_eval_cons_one` is the converse bookkeeping for two
variables: a binary form is determined by its dehomogenisation, so two forms of the same degree
agreeing on the line `X₁ = 1` are equal.
-/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- A homogeneous polynomial of degree `n` scales by `c ^ n` when the point is scaled by `c`. -/
theorem IsHomogeneous.eval_smul {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n) (c : R)
    (x : σ → R) : eval (c • x) φ = c ^ n * eval x φ := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    have h := hφ (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  calc φ.coeff d * ∏ i ∈ d.support, (c • x) i ^ d i
      = φ.coeff d * ((∏ i ∈ d.support, c ^ d i) * ∏ i ∈ d.support, x i ^ d i) := by
        simp [mul_pow, Finset.prod_mul_distrib]
    _ = c ^ n * (φ.coeff d * ∏ i ∈ d.support, x i ^ d i) := by
        rw [Finset.prod_pow_eq_pow_sum, hdeg]; ring

/-- Substituting the linear polynomials `aᵢ X` for the variables of a homogeneous polynomial of
degree `d` gives `(eval a φ) Xᵈ`. -/
theorem IsHomogeneous.aeval_C_mul_X {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n)
    (a : σ → R) :
    MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X) φ
      = Polynomial.C (eval a φ) * Polynomial.X ^ n := by
  classical
  rw [MvPolynomial.aeval_def, eval₂_eq, eval_eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : ∑ i ∈ d.support, d i = n := by
    have h := hφ (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  calc (algebraMap R (Polynomial R)) (φ.coeff d) *
        ∏ i ∈ d.support, (Polynomial.C (a i) * Polynomial.X) ^ d i
      = Polynomial.C (φ.coeff d) * ((∏ i ∈ d.support, Polynomial.C (a i) ^ d i) *
          ∏ i ∈ d.support, Polynomial.X ^ d i) := by
        simp [Polynomial.algebraMap_eq, mul_pow, Finset.prod_mul_distrib]
    _ = Polynomial.C (φ.coeff d * ∏ i ∈ d.support, a i ^ d i) * Polynomial.X ^ n := by
        rw [Finset.prod_pow_eq_pow_sum, hdeg]
        simp only [map_mul, map_prod, map_pow]
        ring

/-- The coefficient of `Xᵈ` in the restriction of `φ` to the line through the origin in the
direction `a` is the degree-`d` homogeneous component of `φ`, evaluated at `a`. -/
theorem coeff_aeval_C_mul_X (φ : MvPolynomial σ R) (a : σ → R) (d : ℕ) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) * Polynomial.X) φ).coeff d
      = eval a (homogeneousComponent d φ) := by
  conv_lhs => rw [← sum_homogeneousComponent φ]
  rw [map_sum, Polynomial.finsetSum_coeff]
  rcases le_or_gt d φ.totalDegree with hd | hd
  · refine (Finset.sum_eq_single d ?_ ?_).trans ?_
    · intro i _ hne
      rw [(homogeneousComponent_isHomogeneous i φ).aeval_C_mul_X, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hne), mul_zero]
    · intro hnm
      exact absurd (Finset.mem_range.2 (by lia)) hnm
    · rw [(homogeneousComponent_isHomogeneous d φ).aeval_C_mul_X, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
  · rw [homogeneousComponent_eq_zero d φ hd, map_zero]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [(homogeneousComponent_isHomogeneous i φ).aeval_C_mul_X, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ite_eq_right (by lia), mul_zero]

/-- A binary form is determined by its dehomogenisation: two forms of the same degree that take
the same values on the line `X₁ = 1` are equal. Away from `X₁ = 0` the values are those on
`X₁ = 1` rescaled by homogeneity; on `X₁ = 0` they are the value at `0` of a univariate
polynomial with infinitely many roots. -/
theorem IsHomogeneous.funext_of_eval_cons_one {K : Type*} [Field K] [Infinite K]
    {F G : MvPolynomial (Fin 2) K} {d : ℕ} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d)
    (h : ∀ z : K, eval ![z, 1] F = eval ![z, 1] G) : F = G := by
  -- off the line `X₁ = 0` the values are those on `X₁ = 1`, rescaled
  have hne : ∀ z w : K, w ≠ 0 → eval ![z, w] F = eval ![z, w] G := fun z w hw ↦ by
    have hrw : (![z, w] : Fin 2 → K) = w • ![z / w, 1] := by
      funext i
      fin_cases i <;> simp [mul_div_cancel₀ _ hw]
    rw [hrw, hF.eval_smul, hG.eval_smul, h]
  refine hF.funext hG fun x ↦ ?_
  have hx : x = ![x 0, x 1] := by
    funext i
    fin_cases i <;> rfl
  rcases eq_or_ne (x 1) 0 with hx1 | hx1
  · -- on the line both sides are polynomial in the second coordinate and agree off `0`
    have hq : MvPolynomial.aeval ![Polynomial.C (x 0), Polynomial.X] (F - G) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _
        (Set.Infinite.mono (fun w (hw : w ∈ ({0}ᶜ : Set K)) ↦ ?_)
          (Set.finite_singleton (0 : K)).infinite_compl)
      have harg : (fun i ↦ Polynomial.eval w ((![Polynomial.C (x 0), Polynomial.X] :
          Fin 2 → Polynomial K) i)) = ![x 0, w] := by
        funext i
        fin_cases i <;> simp
      change Polynomial.eval w _ = 0
      rw [eval_aeval, harg, map_sub, hne _ _ hw, sub_self]
    have h0 := congrArg (Polynomial.eval 0) hq
    have harg0 : (fun i ↦ Polynomial.eval (0 : K) ((![Polynomial.C (x 0), Polynomial.X] :
        Fin 2 → Polynomial K) i)) = ![x 0, 0] := by
      funext i
      fin_cases i <;> simp
    rw [eval_aeval, harg0, map_sub, Polynomial.eval_zero, sub_eq_zero] at h0
    rw [hx, hx1]
    exact h0
  · rw [hx]
    exact hne _ _ hx1

end MvPolynomial
