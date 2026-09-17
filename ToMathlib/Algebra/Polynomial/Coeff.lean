module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Coeff

@[expose] public section

/-!
# Coefficients of a product

Destined for `Mathlib/Algebra/Polynomial/Coeff.lean`:

* `Polynomial.coeff_mul_eq_of_coeff_eq`: the only consequence of `Polynomial.coeff_mul` that the
  project needs and Mathlib does not state. It was written inside
  `FiniteFreeCurves/Convolution/Symbol.lean`, where the symbol of a product is compared with a
  product of symbols degree by degree, and moved here in `records/20260917_053415`.
* `Polynomial.coeff_one_prod_C_add_X_mul_C`: the linear coefficient of a finite product of
  linear polynomials `a i + b i X`. It was written inside
  `ToMathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean`, which is where its consumer lives, and
  moved here in `records/20260917_145632` because it has no matrix content and `Charpoly/Coeff`
  is not where a reader would look for it.

The merge cost of the second lemma is one import: its proof identifies the constant coefficient
of the product through `coeff_zero_eq_eval_zero` and `eval_prod`, which live in
`Mathlib/Algebra/Polynomial/Eval/{Coeff,Defs}.lean`, downstream of `Coeff.lean`. Either the
lemma is placed in `Eval/Coeff.lean` instead, or the constant coefficient is computed from
`coeff_mul` by an induction that does not leave `Coeff.lean`. The first lemma costs nothing.
-/

open Finset

namespace Polynomial

/-- Two products agree in degree `k` as soon as the factors agree in all degrees `≤ k`. -/
theorem coeff_mul_eq_of_coeff_eq {R : Type*} [Semiring R] {a a' b b' : R[X]} {k : ℕ}
    (ha : ∀ i ≤ k, a.coeff i = a'.coeff i) (hb : ∀ j ≤ k, b.coeff j = b'.coeff j) :
    (a * b).coeff k = (a' * b').coeff k := by
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun _ h ↦ ?_
  rw [mem_antidiagonal] at h
  rw [ha _ (by lia), hb _ (by lia)]

/-- The linear coefficient of a product of polynomials `a i + b i X`. -/
theorem coeff_one_prod_C_add_X_mul_C {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → R) :
    (∏ i ∈ s, (C (a i) + X * C (b i))).coeff 1 = ∑ j ∈ s, b j * ∏ k ∈ s.erase j, a k := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert i s hi ih =>
    rw [prod_insert hi, add_mul, coeff_add, coeff_C_mul, mul_assoc, coeff_X_mul, coeff_C_mul,
      ih, sum_insert hi, erase_insert hi, coeff_zero_eq_eval_zero, eval_prod]
    simp only [eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero, mul_sum]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj hi).symm,
      prod_insert (fun h ↦ hi (mem_of_mem_erase h))]
    ring

end Polynomial
