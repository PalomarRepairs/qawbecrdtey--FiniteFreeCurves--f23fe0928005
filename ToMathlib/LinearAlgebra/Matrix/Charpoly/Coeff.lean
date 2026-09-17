module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import ToMathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-!
# The linear term of `det (D + X • N)` for a diagonal `D`

Destined for `Mathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean`, next to
`Matrix.coeff_det_one_add_X_smul_one` (the case `D = 1`, whose value is `trace N`): for
`D = diagonal d`,

  `(det (D + X • N)).coeff 1 = ∑ j, N j j * ∏ k ≠ j, d k`.

Mathlib's lemma cannot be applied when some `d k` vanish (there is no `D⁻¹`), and that is
exactly the case of first-order eigenvalue perturbation, where `D = γᵢ • 1 - diagonal γ` has
a zero `i`-th entry. The proof is the Leibniz expansion: a non-identity permutation moves two
indices, so its term is divisible by `X²`; the identity term is a product of
`C (d k) + X * C (N k k)`, whose linear coefficient is `Polynomial.coeff_one_prod_C_add_X_mul_C`
(`ToMathlib/Algebra/Polynomial/Coeff.lean`, which is where that purely univariate lemma
belongs). The merge costs nothing beyond that lemma: this file already imports the determinant
and the permutation support.
-/

open Polynomial Finset Equiv

namespace Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The linear term of `det (D + t N)` for diagonal `D = diagonal d`:
`∑ j, N j j * ∏ k ≠ j, d k`. -/
theorem coeff_one_det_diagonal_add_X_smul (d : n → R) (N : Matrix n n R) :
    (det (diagonal (fun i ↦ C (d i)) + (X : R[X]) • N.map C)).coeff 1 =
      ∑ j, N j j * ∏ k ∈ univ.erase j, d k := by
  rw [det_apply', finsetSum_coeff, Finset.sum_eq_single 1]
  · simp only [Perm.sign_one, Units.val_one, Int.cast_one, one_mul, add_apply, diagonal_apply,
      Perm.one_apply, if_true, smul_apply, map_apply, smul_eq_mul]
    exact coeff_one_prod_C_add_X_mul_C univ d fun i ↦ N i i
  · intro σ _ hσ
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (Perm.two_le_card_support_of_ne_one hσ)
    rw [Perm.mem_support] at hi hj
    refine X_pow_dvd_iff.1 (dvd_mul_of_dvd_right ?_ _) 1 one_lt_two
    rw [sq, ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
    simp only [add_apply, diagonal_apply, if_neg hi, if_neg hj, zero_add, smul_apply, map_apply,
      smul_eq_mul]
    exact mul_dvd_mul (dvd_mul_right X _) (dvd_mul_of_dvd_left (dvd_mul_right X _) _)
  · simp

end Matrix
