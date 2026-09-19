module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-!
# Homogeneous polynomials scale under scaling of the point

Destined for `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean`; the merge costs nothing, the
file already has everything the proof uses.

`MvPolynomial.IsHomogeneous.eval_smul`: `eval (c • x) φ = c ^ n * eval x φ` for `φ` homogeneous
of degree `n`. Mathlib has homogeneity as a condition on the support (`IsWeightedHomogeneous`)
and the closure properties of the graded pieces, but not this — the defining property of a
homogeneous function, and the only thing most consumers want from homogeneity.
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

end MvPolynomial
