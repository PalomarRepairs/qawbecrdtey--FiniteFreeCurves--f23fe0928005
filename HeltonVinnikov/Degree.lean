module

public import FiniteFreeCurves.Polynomial.RootVector
public import ToMathlib.Algebra.Polynomial.BigOperators
public import ToMathlib.Analysis.Matrix.Spectrum
public import ToMathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import ToMathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.LinearCombination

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

The identity itself, `trace_mul_self_eq_charpoly_coeff`, is Newton's `p₂ = e₁² - 2e₂` and is
stated for a *Hermitian* matrix over any `RCLike` field, because the Hermitian chain
(`HeltonVinnikov/HermitianDegree.lean`) needs exactly the same identity over `ℂ` and the proof
does not know the difference: `Matrix.IsHermitian.charpoly_eq` exhibits the characteristic
polynomial as `P_γ` for the (real) eigenvalues in both cases.
`sum_sq_apply_eq_charpoly_coeff` is its case `𝕜 = ℝ`, where `Matrix.IsSymm` is
`Matrix.IsHermitian` and `trace (M²)` is the squared Frobenius norm.

The identity is false for `n ≤ 1`: for `n = 1` it reads
`s² = s² + 2s` and for `n = 0` it reads `0 = -1`, since `n - 1` and `n - 2` both truncate to `0`.
It therefore carries the hypothesis `2 ≤ n`, and `natDegree_le_one_of_lt_two` dispatches `n ≤ 1`
separately (through `Matrix.charpoly_fin_one` for `n = 1`, vacuously for `n = 0`) — with no
hypothesis on the matrix at all, over any commutative ring, so that the Hermitian form of the
corollary shares it. Its statement mentions only Mathlib's objects, but it is not a `ToMathlib/`
lemma: it is the degenerate case of Hanselka's Corollary 6.2 and says nothing outside it. What
*was* general in it, `Matrix.charpoly_fin_one` — the missing companion of Mathlib's own
`charpoly_fin_two` — has been extracted to
`ToMathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean`, which is where `charpoly_fin_two` itself
is destined.

## Imports

The sum of the squared eigenvalues is obtained from `Matrix.IsHermitian.eigenvalues` and
`ToMathlib`'s `trace_pow_eq_sum_eigenvalues_pow`, *not* from the main library's
`FiniteFree.sum_sq_sortedRoots_charpoly`: the latter is phrased with `sortedRoots` and lives in
`FiniteFreeCurves/Curve/Pencil.lean`, a module of the curve chapter that this subproject must
not depend on. Only the foundational `Polynomial/RootVector.lean` is
imported from the main library, for Vieta's formulas `coeff_rootPoly_succ` and
`two_mul_coeff_rootPoly` — which is also why the theorems below stay here although their
*statements* mention only Mathlib's objects: their proofs run through `FiniteFree.rootPoly`,
this project's vocabulary, and moving them would mean reproving them through Mathlib's
`Multiset.prod_X_sub_C_coeff`.
-/

open Polynomial

namespace HeltonVinnikov

/-- **The Frobenius identity for a Hermitian matrix**: `trace (S²)` is read off the two top
coefficients of the characteristic polynomial, `tr (S²) = c₁² - 2c₂` for `c₁ = coeff (n-1)` and
`c₂ = coeff (n-2)`. It is Newton's identity `p₂ = e₁² - 2e₂` for the eigenvalues, which are
real and which `Matrix.IsHermitian.charpoly_eq` exhibits as the roots of the characteristic
polynomial. The hypothesis `2 ≤ n` cannot be dropped — for `n = 1` the right-hand side is
`S₀₀² + 2S₀₀`, since `n - 1` and `n - 2` both truncate to `0`. -/
theorem trace_mul_self_eq_charpoly_coeff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 2 ≤ n)
    {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian) :
    (S * S).trace = S.charpoly.coeff (n - 1) ^ 2 - 2 * S.charpoly.coeff (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by lia⟩
  have hchar : S.charpoly = FiniteFree.rootPoly fun i ↦ (hS.eigenvalues i : 𝕜) := hS.charpoly_eq
  have h1 : S.charpoly.coeff (m + 1) = -∑ i, (hS.eigenvalues i : 𝕜) := by
    rw [hchar, FiniteFree.coeff_rootPoly_succ]
  have h2 : 2 * S.charpoly.coeff m
      = (∑ i, (hS.eigenvalues i : 𝕜)) ^ 2 - ∑ i, (hS.eigenvalues i : 𝕜) ^ 2 := by
    rw [hchar, FiniteFree.two_mul_coeff_rootPoly]
  have h3 : (S * S).trace = ∑ i, (hS.eigenvalues i : 𝕜) ^ 2 := by
    rw [← pow_two, hS.trace_pow_eq_sum_eigenvalues_pow 2]
  simp only [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl]
  rw [h1, h3]
  linear_combination h2

/-- The squared Frobenius norm of a real symmetric matrix, read off the two top coefficients of
its characteristic polynomial: `∑ i j, Sᵢⱼ² = c₁² - 2c₂` for `c₁ = coeff (n-1)`, `c₂ = coeff (n-2)`.
This is `trace_mul_self_eq_charpoly_coeff` at `𝕜 = ℝ`, where `Matrix.IsSymm` is
`Matrix.IsHermitian` and `trace (S²)` is the sum of the squares of the entries. -/
theorem sum_sq_apply_eq_charpoly_coeff {n : ℕ} (hn : 2 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) :
    ∑ i, ∑ j, S i j ^ 2 = S.charpoly.coeff (n - 1) ^ 2 - 2 * S.charpoly.coeff (n - 2) := by
  rw [← hS.trace_mul_self]
  exact trace_mul_self_eq_charpoly_coeff hn (Matrix.isHermitian_iff_isSymm.2 hS)

/-- The degree bound in dimension `n < 2`, where it needs neither symmetry nor positivity: the
only entry of a `1 × 1` matrix is minus the constant coefficient of its characteristic
polynomial, and a `0 × 0` matrix has no entry. Shared by the symmetric and the Hermitian form
of Hanselka's Corollary 6.2, which differ only above it. -/
theorem natDegree_le_one_of_lt_two {R : Type*} [CommRing R] {n : ℕ} (hn : n < 2)
    {M : Matrix (Fin n) (Fin n) R[X]} (h₁ : (M.charpoly.coeff (n - 1)).natDegree ≤ 1)
    (i j : Fin n) : (M i j).natDegree ≤ 1 := by
  match n, hn, M, h₁, i, j with
  | 0, _, _, _, i, _ => exact i.elim0
  | 1, _, M, h₁, i, j =>
    have h00 : M 0 0 = -M.charpoly.coeff 0 := by
      rw [Matrix.charpoly_fin_one]; simp
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [h00, natDegree_neg]
    simpa using h₁

/-- **Hanselka Corollary 6.2**: a symmetric matrix over `ℝ[x]` whose characteristic polynomial
has total degree `n` — the coefficient of `tⁿ⁻¹` linear and that of `tⁿ⁻²` quadratic is already
enough — has linear entries. -/
theorem natDegree_le_one_of_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ[X]} (hM : M.IsSymm)
    (h₁ : (M.charpoly.coeff (n - 1)).natDegree ≤ 1)
    (h₂ : (M.charpoly.coeff (n - 2)).natDegree ≤ 2) (i j : Fin n) :
    (M i j).natDegree ≤ 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · exact natDegree_le_one_of_lt_two hn h₁ i j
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
