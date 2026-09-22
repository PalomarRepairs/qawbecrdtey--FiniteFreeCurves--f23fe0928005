module

public import HeltonVinnikov.Degree
public import ToMathlib.FieldTheory.RatFunc.Complex
public import ToMathlib.LinearAlgebra.Matrix.Polynomial

@[expose] public section

/-!
# The degree argument, Hermitian form: a Hermitian matrix over `ℂ[x]` of the right charpoly
degree is a pencil

The Hermitian counterpart of `HeltonVinnikov/Degree.lean`, and the first half of the step that
turns the Hermitian analogue of Hanselka's Theorem 1 (`HeltonVinnikov/HermitianMain.lean`) into
the Hermitian Helton–Vinnikov theorem: if `M ∈ Herₙ(ℂ[x])` and the *total* degree of its
characteristic polynomial is `n`, then every entry of `M` is linear, so that
`Matrix.exists_transpose_map_map_C_add_X_smul` (`ToMathlib/`) writes it as `A + x B` with `A`
and `B` Hermitian over `ℂ`.

"Hermitian" is `Mᵀ.map Polynomial.complexConjEnd = M`, `Matrix.conjTranspose`'s own definition
with `star` replaced by coefficientwise conjugation, because Mathlib has no `Star` instance on
`Polynomial`; this is the convention of the whole Hermitian chain (H5), and the reason
`Matrix.exists_transpose_map_charpoly_eq_mul` and
`Matrix.exists_transpose_map_map_C_add_X_smul` are stated for a bare ring endomorphism.

## The route taken here

It is the Frobenius route of `Degree.lean` with `conj` in place of the transpose. Over `ℂ[x]`,

  `∑ᵢⱼ Mᵢⱼ M̄ᵢⱼ = trace (M · M) = c₁² - 2 c₂`

with `c₁ = charpoly.coeff (n-1)` and `c₂ = charpoly.coeff (n-2)`, and the degree of a Hermitian
sum of squares over `ℂ[x]` is *twice* the largest degree of its summands
(`Polynomial.natDegree_sum_mul_complexConj`), because the top coefficient of `∑ pᵢ p̄ᵢ` is
`∑ ‖(pᵢ)_d‖²` and no cancellation is possible. A bound of `2` on the degree of the left-hand
side therefore bounds every entry by `1`, exactly as in the symmetric case.

Both halves of the identity are already available: the right-hand half is
`trace_mul_self_eq_charpoly_coeff`, which `Degree.lean` states for a Hermitian matrix over any
`RCLike` field, and the passage from `ℂ` to `ℂ[x]` is evaluation at the *real* points. That is
the one thing the Hermitian case must be careful about: `M.map (evalRingHom z)` is Hermitian
only for `z` real (for a general `z` its conjugate transpose is `M.map (evalRingHom z̄)`), but
the real points are infinite in `ℂ`, so `Polynomial.eq_of_infinite_eval_eq` still upgrades the
pointwise identity to an identity of polynomials. There is no need for a Hermitian analogue of
`Polynomial.funext`, which would be false in the form used over `ℝ`.

The `n ≤ 1` case is `natDegree_le_one_of_lt_two` (`Degree.lean`), which assumes nothing about
the matrix.

`isHermitian_map_evalRingHom_ofReal` and `sum_mul_complexConj_apply_eq_charpoly_coeff` mention
only Mathlib's objects and `Polynomial.complexConj`, so by the usual rule they would belong in
`ToMathlib/`. They stay here because there is no file for them: `complexConj` lives in
`ToMathlib/FieldTheory/RatFunc/Complex.lean`, which is a leaf with four Mathlib imports and no
matrices, and giving it the matrix theory would be a merge cost out of all proportion to two
lemmas that exist only to carry Hanselka's Corollary 6.2 from `ℂ` to `ℂ[x]`. If the complex
line is ever upstreamed, they go with it.
-/

open Polynomial
open scoped Matrix

namespace HeltonVinnikov

/-- A Hermitian matrix over `ℂ[x]`, evaluated at a **real** point, is a Hermitian matrix over
`ℂ`. At a non-real `z` the conjugate transpose of `M.map (evalRingHom z)` is
`M.map (evalRingHom z̄)` instead, which is why the degree argument below runs over the real
points only. -/
theorem isHermitian_map_evalRingHom_ofReal {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ[X]}
    (hM : Mᵀ.map Polynomial.complexConjEnd = M) (a : ℝ) :
    (M.map (Polynomial.evalRingHom (a : ℂ))).IsHermitian := by
  have hentry : ∀ i j, Polynomial.complexConj (M j i) = M i j := fun i j ↦ by
    have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ[X] ↦ N i j) hM
    simpa only [Matrix.map_apply, Matrix.transpose_apply,
      Polynomial.complexConjEnd_apply] using h
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
  rw [← starRingEnd_apply, ← Polynomial.eval_complexConj_ofReal, hentry]

/-- **The Frobenius identity over `ℂ[x]`**: for a Hermitian `M`, `∑ᵢⱼ Mᵢⱼ M̄ᵢⱼ` is read off the
two top coefficients of the characteristic polynomial. Both sides are polynomials in `x`, and
they agree at every real point by `trace_mul_self_eq_charpoly_coeff`; the real points are
infinite in `ℂ`, so the identity holds. -/
theorem sum_mul_complexConj_apply_eq_charpoly_coeff {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℂ[X]} (hM : Mᵀ.map Polynomial.complexConjEnd = M) :
    ∑ i, ∑ j, M i j * Polynomial.complexConj (M i j)
      = M.charpoly.coeff (n - 1) ^ 2 - 2 * M.charpoly.coeff (n - 2) := by
  have hinf : (Set.range ((↑) : ℝ → ℂ)).Infinite :=
    Set.infinite_range_of_injective Complex.ofReal_injective
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_ hinf)
  rintro _ ⟨a, rfl⟩
  have hN := isHermitian_map_evalRingHom_ofReal hM a
  have hkey := trace_mul_self_eq_charpoly_coeff hn hN
  rw [Matrix.IsHermitian.trace_mul_self hN, Matrix.charpoly_map, Polynomial.coeff_map,
    Polynomial.coeff_map] at hkey
  change Polynomial.eval _ _ = Polynomial.eval _ _
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_complexConj_ofReal,
    Matrix.map_apply, Polynomial.coe_evalRingHom, starRingEnd_apply] at hkey ⊢
  rw [← hkey]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Hanselka Corollary 6.2, Hermitian form**: a Hermitian matrix over `ℂ[x]` whose
characteristic polynomial has total degree `n` — the coefficient of `tⁿ⁻¹` linear and that of
`tⁿ⁻²` quadratic is already enough — has linear entries. -/
theorem natDegree_le_one_of_transpose_map {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ[X]}
    (hM : Mᵀ.map Polynomial.complexConjEnd = M)
    (h₁ : (M.charpoly.coeff (n - 1)).natDegree ≤ 1)
    (h₂ : (M.charpoly.coeff (n - 2)).natDegree ≤ 2) (i j : Fin n) :
    (M i j).natDegree ≤ 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · exact natDegree_le_one_of_lt_two hn h₁ i j
  · have key := sum_mul_complexConj_apply_eq_charpoly_coeff hn hM
    have hdeg : (∑ i, ∑ j, M i j * Polynomial.complexConj (M i j)).natDegree ≤ 2 := by
      rw [key]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_pow]; lia
      · refine natDegree_mul_le.trans ?_
        have h2 : (2 : ℂ[X]).natDegree = 0 := by simp
        lia
    have hsum : ∑ i, ∑ j, M i j * Polynomial.complexConj (M i j)
        = ∑ p : Fin n × Fin n, M p.1 p.2 * Polynomial.complexConj (M p.1 p.2) :=
      (Fintype.sum_prod_type fun p : Fin n × Fin n ↦
        M p.1 p.2 * Polynomial.complexConj (M p.1 p.2)).symm
    rw [hsum, Polynomial.natDegree_sum_mul_complexConj] at hdeg
    exact le_trans (Finset.le_sup (f := fun p : Fin n × Fin n ↦ (M p.1 p.2).natDegree)
      (Finset.mem_univ (i, j))) (by lia)

end HeltonVinnikov
