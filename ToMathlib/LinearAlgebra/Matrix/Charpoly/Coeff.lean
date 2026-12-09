module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import ToMathlib.Algebra.Polynomial.Coeff

@[expose] public section

/-!
# Two coefficient lemmas for `Mathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean`

Both are destined for that file; they are unrelated to each other beyond their home. The
first costs that file the import of `Mathlib/RingTheory/Polynomial/ScaleRoots.lean` (for
`Polynomial.scaleRoots`; that file imports only `Algebra/Polynomial/Splits.lean`, so there is
no cycle).

## The characteristic polynomial of a rescaled matrix

`Matrix.charpoly_smul`: `(c • M).charpoly = M.charpoly.scaleRoots c`, the algebraic form of
"the eigenvalues of `c M` are `c` times the eigenvalues of `M`", with no invertibility
hypothesis on `c`. It sits next to `Matrix.charpoly_coeff_eq_sum_minors`, from which it follows
in one line per coefficient: the `k`-th principal minors of `c • M` are `c ^ k` times those of
`M`.

## The linear term of `det (D + X • N)` for a diagonal `D`

Next to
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

## The characteristic polynomial in dimension one

`Matrix.charpoly_fin_one`, next to Mathlib's own `charpoly_fin_two` and needing no
`Nontrivial R`: the determinant of a `1 × 1` matrix is its entry, so the characteristic
polynomial is `X - C (M 0 0)` in one rewrite. The merge costs nothing.
-/

open Polynomial Finset Equiv

namespace Matrix

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- The characteristic polynomial of `c • M` is that of `M` with its roots scaled by `c`:
`det (X I - c M) = cⁿ det ((X / c) I - M)`, written without dividing by `c`, so that no
invertibility hypothesis is needed. -/
theorem charpoly_smul (c : R) (M : Matrix n n R) :
    (c • M).charpoly = M.charpoly.scaleRoots c := by
  nontriviality R
  ext i
  rw [coeff_scaleRoots, charpoly_natDegree_eq_dim]
  rcases le_or_gt i (Fintype.card n) with hi | hi
  · obtain ⟨k, hk, rfl⟩ : ∃ k, k ≤ Fintype.card n ∧ i = Fintype.card n - k :=
      ⟨Fintype.card n - i, by lia, by lia⟩
    rw [charpoly_coeff_eq_sum_minors _ k hk, charpoly_coeff_eq_sum_minors _ k hk,
      show Fintype.card n - (Fintype.card n - k) = k by lia, Finset.mul_sum, mul_comm _ (c ^ k),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsub : (c • M).submatrix (Subtype.val : s → n) (Subtype.val : s → n) =
        c • M.submatrix (Subtype.val : s → n) (Subtype.val : s → n) := rfl
    rw [hsub, det_smul, Fintype.card_coe, (Finset.mem_powersetCard.1 hs).2]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [charpoly_natDegree_eq_dim]),
      coeff_eq_zero_of_natDegree_lt (by rwa [charpoly_natDegree_eq_dim]), zero_mul]

/-- The characteristic polynomial of a `1 × 1` matrix, the missing companion of
`Matrix.charpoly_fin_two`. -/
theorem charpoly_fin_one (M : Matrix (Fin 1) (Fin 1) R) : M.charpoly = X - C (M 0 0) := by
  rw [charpoly, det_fin_one, charmatrix_apply_eq]

/-- The linear term of `det (D + t N)` for diagonal `D = diagonal d`:
`∑ j, N j j * ∏ k ≠ j, d k`. -/
theorem coeff_one_det_diagonal_add_X_smul (d : n → R) (N : Matrix n n R) :
    (det (diagonal (fun i ↦ C (d i)) + (X : R[X]) • N.map C)).coeff 1 =
      ∑ j, N j j * ∏ k ∈ univ.erase j, d k := by
  rw [det_apply', finsetSum_coeff, Finset.sum_eq_single 1]
  · simp only [Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Matrix.add_apply,
      diagonal_apply, Perm.one_apply, ite_true, Matrix.smul_apply, map_apply, smul_eq_mul]
    exact coeff_one_prod_C_add_X_mul_C univ d fun i ↦ N i i
  · intro σ _ hσ
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (Perm.two_le_card_support_of_ne_one hσ)
    rw [Perm.mem_support] at hi hj
    refine X_pow_dvd_iff.1 (dvd_mul_of_dvd_right ?_ _) 1 one_lt_two
    rw [sq, ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
    simp only [Matrix.add_apply, diagonal_apply, ite_eq_right hi, ite_eq_right hj, zero_add,
      Matrix.smul_apply, map_apply, smul_eq_mul]
    exact mul_dvd_mul (dvd_mul_right X _) (dvd_mul_of_dvd_left (dvd_mul_right X _) _)
  · simp

end Matrix
