module

public import FiniteFreeCurves.Polynomial.RootVector
public import ToMathlib.Algebra.Polynomial.BigOperators
public import ToMathlib.Analysis.Matrix.Spectrum
public import ToMathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

/-!
# The degree argument: a symmetric polynomial matrix of the right charpoly degree is a pencil

Hanselka's §6 (arXiv:1610.06634, Proposition 6.1 and Corollary 6.2), the step that turns his
Theorem 1 into the Helton–Vinnikov theorem: if `M ∈ Symₙ ℝ[x]` and the *total* degree of its
characteristic polynomial is `n`, i.e. the coefficient of `tⁿ⁻ᵐ` has degree at most `m` in `x`,
then every entry of `M` is linear. That it is then a symmetric pencil `M = A + x B` is
`Matrix.exists_isSymm_map_C_add_X_smul`, which says nothing about characteristic polynomials or
about `ℝ` and therefore lives in `ToMathlib/LinearAlgebra/Matrix/Polynomial.lean`.

## The route taken here

Hanselka proves Proposition 6.1 for an arbitrary real valuation `v` on a field `K`: rescaling
`M` by an entry of minimal value makes `M₀` a nonzero symmetric matrix over the formally real
residue field, which therefore cannot be nilpotent, so some non-leading coefficient of its
characteristic polynomial survives and the bound `v(aᵢ) ≥ (n - i) v(M)` is attained. Applied to
the degree valuation `v = -deg` on `ℝ(x)` this is Corollary 6.2.

Over `ℝ[x]` the same content is available without valuations, and that is what is formalized
here: for a symmetric matrix the squared Frobenius norm is read off the two top coefficients of
the characteristic polynomial,

  `∑ᵢⱼ Mᵢⱼ² = trace (M · M) = c₁² - 2 c₂`

with `c₁ = charpoly.coeff (n-1)` and `c₂ = charpoly.coeff (n-2)`,

and over `ℝ[x]` the degree of a sum of squares is *twice* the largest degree of its summands
(`Polynomial.natDegree_sum_sq`), because leading coefficients of squares cannot cancel in a
formally real field — this is exactly "a nonzero real symmetric matrix is not nilpotent", in
coefficient-free form. A bound of `2` on the degree of the left-hand side therefore bounds every
entry by `1`.

The identity `sum_sq_apply_eq_charpoly_coeff` is false for `n ≤ 1`: for `n = 1` it reads
`s² = s² + 2s` and for `n = 0` it reads `0 = -1`, since `n - 1` and `n - 2` both truncate to `0`.
It therefore carries the hypothesis `2 ≤ n`, and `natDegree_le_one_of_isSymm` dispatches `n ≤ 1`
separately (through `Matrix.trace_eq_neg_charpoly_coeff` for `n = 1`, vacuously for `n = 0`).

## Imports

The sum of the squared eigenvalues is obtained from `Matrix.IsHermitian.eigenvalues` and
`ToMathlib`'s `trace_mul_self_eq_sum_sq_eigenvalues`, *not* from the main library's
`FiniteFree.sum_sq_sortedRoots_charpoly`: the latter is phrased with `sortedRoots` and lives in
`FiniteFreeCurves/Curve/Pencil.lean`, a module of the curve chapter that this subproject must
not depend on. (That shared step used to be spelled out at both sites; it is now the one
`ToMathlib` lemma both of them call.) Only the foundational `Polynomial/RootVector.lean` is
imported from the main library, for Vieta's formulas `coeff_rootPoly_succ` and
`two_mul_coeff_rootPoly` — which is also why the two theorems below stay here although their
*statements* mention only Mathlib's objects: their proofs run through `FiniteFree.rootPoly`,
this project's vocabulary, and moving them would mean reproving them through Mathlib's
`Multiset.prod_X_sub_C_coeff`.
-/

open Polynomial

namespace HeltonVinnikov

/-- The squared Frobenius norm of a real symmetric matrix, read off the two top coefficients of
its characteristic polynomial: `∑ᵢⱼ Sᵢⱼ² = c₁² - 2c₂` for `c₁ = coeff (n-1)`, `c₂ = coeff (n-2)`.
The hypothesis `2 ≤ n` cannot be dropped — for `n = 1` the right-hand side is `S₀₀² + 2S₀₀`. -/
theorem sum_sq_apply_eq_charpoly_coeff {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) :
    ∑ i, ∑ j, S i j ^ 2 = S.charpoly.coeff (n - 1) ^ 2 - 2 * S.charpoly.coeff (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by lia⟩
  have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.2 hS
  set r := hH.eigenvalues with hr
  have hroots : S.charpoly.roots = Multiset.map r Finset.univ.val := by
    rw [hH.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Function.id_comp]
  have hchar : FiniteFree.rootPoly r = S.charpoly := by
    rw [FiniteFree.rootPoly_eq_multiset_prod, ← hroots]
    conv_rhs => rw [hH.splits_charpoly.eq_prod_roots]
    rw [(Matrix.charpoly_monic S).leadingCoeff, map_one, one_mul]
  have h1 : S.charpoly.coeff (m + 1) = -∑ i, r i := by
    rw [← hchar, FiniteFree.coeff_rootPoly_succ]
  have h2 : 2 * S.charpoly.coeff m = (∑ i, r i) ^ 2 - ∑ i, r i ^ 2 := by
    rw [← hchar, FiniteFree.two_mul_coeff_rootPoly]
  have h3 : ∑ i, r i ^ 2 = ∑ i, ∑ j, S i j ^ 2 := by
    rw [← Matrix.IsSymm.trace_mul_self hS, hH.trace_mul_self_eq_sum_sq_eigenvalues, hr]
  simp only [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl]
  rw [h1]
  linarith [h2, h3]

/-- **Hanselka Corollary 6.2**: a symmetric matrix over `ℝ[x]` whose characteristic polynomial
has total degree `n` — the coefficient of `tⁿ⁻¹` linear and that of `tⁿ⁻²` quadratic is already
enough — has linear entries. -/
theorem natDegree_le_one_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ[X]} (hM : M.IsSymm)
    (h₁ : (M.charpoly.coeff (n - 1)).natDegree ≤ 1)
    (h₂ : (M.charpoly.coeff (n - 2)).natDegree ≤ 2) (i j : Fin n) :
    (M i j).natDegree ≤ 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · match n, hn, M, h₁, h₂, i, j with
    | 0, _, _, _, _, i, _ => exact i.elim0
    | 1, _, M, h₁, _, i, j =>
      have htr : M.trace = -M.charpoly.coeff 0 := by
        simpa using Matrix.trace_eq_neg_charpoly_coeff M
      have h00 : M 0 0 = -M.charpoly.coeff 0 := by
        rw [← htr, Matrix.trace_fin_one]
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [h00, natDegree_neg]
      simpa using h₁
  · have key : ∑ i, ∑ j, M i j ^ 2
        = M.charpoly.coeff (n - 1) ^ 2 - 2 * M.charpoly.coeff (n - 2) := by
      refine Polynomial.funext fun a ↦ ?_
      have hmap : (M.map (Polynomial.evalRingHom a) : Matrix (Fin n) (Fin n) ℝ).IsSymm := hM.map _
      have hkey := sum_sq_apply_eq_charpoly_coeff hn hmap
      rw [Matrix.charpoly_map] at hkey
      simpa [eval_finsetSum, coeff_map] using hkey
    have hdeg : (∑ i, ∑ j, M i j ^ 2).natDegree ≤ 2 := by
      rw [key]
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_pow]; lia
      · refine natDegree_mul_le.trans ?_
        have h2 : (2 : ℝ[X]).natDegree = 0 := by simp
        lia
    have hsum : ∑ i, ∑ j, M i j ^ 2 = ∑ p : Fin n × Fin n, M p.1 p.2 ^ 2 :=
      (Fintype.sum_prod_type fun p : Fin n × Fin n ↦ M p.1 p.2 ^ 2).symm
    rw [hsum, Polynomial.natDegree_sum_sq] at hdeg
    exact le_trans (Finset.le_sup (f := fun p : Fin n × Fin n ↦ (M p.1 p.2).natDegree)
      (Finset.mem_univ (i, j))) (by lia)

end HeltonVinnikov
