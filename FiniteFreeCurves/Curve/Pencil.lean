module

public import FiniteFreeCurves.Curve.TernaryForm
public import FiniteFreeCurves.Polynomial.SmoothRoots
public import ToMathlib.Analysis.Matrix.Charpoly
public import ToMathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import ToMathlib.LinearAlgebra.Matrix.Trace
public import ToMathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# Determinantal pencils: fibers, eigenvalue velocity, trace identities

The linear algebra behind the proof of Theorem 1.1 (book §5.2). A *symmetric pencil* is
`xI - yA - tB` with `A`, `B` real symmetric; its characteristic polynomial at `(y, t)` is
Mathlib's `(y • A + t • B).charpoly`, monic of degree `n` in `x`, and "`h = det (xI - yA - tB)`"
is the predicate `Represents A B h`, which is defined one layer down in `Curve/TernaryForm.lean`
(the layer the Helton–Vinnikov subproject shares with the curve chapters) together with the four
lemmas that only unfold it. Nothing here involves the convolution.

* Symmetric pencils (book Milestone `ms:pencil`): a symmetric pencil is a hyperbolic family, by
  the spectral theorem (`Matrix.IsHermitian.splits_charpoly`).
* First-order perturbation of a simple eigenvalue (book Proposition `prop:eigen-velocity`,
  Milestone `ms:eigvelocity`): if `Uᵀ A U = diagonal γ` with `Uᵀ U = 1` and `γ` strictly
  increasing, the `i`-th ordered root of `det (xI - A - tB)` has velocity `(Uᵀ B U) i i` at
  `t = 0`. The paper says "work in an orthonormal eigenbasis of `A`; first-order perturbation
  of a simple eigenvalue". Here the roots are `sortedRoots`, their smoothness is the
  smooth-roots theorem (`hasDerivAt_sortedRoots`, applied with analytic coefficients, since
  they are polynomial in `t` by `Matrix.contDiff_coeff_charpoly_add_smul`), and the derivative is
  `-∂ₜ/∂ₓ`: the denominator is `P_γ'(γᵢ) = ∏_{k ≠ i} (γᵢ - γₖ)` (`eval_derivative_rootPoly`),
  the numerator is the linear term of `det (diagonal (γᵢ - γ) - t Uᵀ B U)`
  (`Matrix.coeff_one_det_diagonal_add_X_smul`), in which only the `i`-th diagonal entry of
  `Uᵀ B U` survives. No symmetry of `A` or `B` is used (the book's statement had both).
* Trace identities (book Milestone `ms:trace`): for symmetric `M`, the sum of the squared
  eigenvalues is `tr (M²)`, which is the squared Frobenius norm `∑ Mᵢⱼ²`; the latter is
  invariant under orthogonal conjugation and splits into diagonal and off-diagonal parts. The
  off-diagonal part in the eigenbasis `U` of `A` is `offDiagEnergy U B`, the right-hand side
  of Theorem 1.1. Every statement here that mentions no project vocabulary is in `ToMathlib/`
  instead — `Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow`,
  `Matrix.trace_transpose_mul_self`, `Matrix.IsSymm.trace_mul_self`,
  `Matrix.trace_transpose_mul_self_conj`, `Matrix.sum_sq_apply_conj`, imported here so that the
  curve chapters get them together with `offDiagEnergy`; this file keeps only what is phrased in
  `sortedRoots` and `offDiagEnergy`.

The existence of an orthogonal `U` diagonalising a symmetric `A` with *monotone* eigenvalues is
`Matrix.IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone` (`ToMathlib/`), so `hU` and
`hdiag` below can be supplied for any symmetric `A`. The `hγ : StrictMono γ` of the velocity
theorem is strictly more: that lemma only gives `Monotone γ`, and `γ` is injective exactly when
`A` has distinct eigenvalues, i.e. when `A.charpoly` is simple-rooted. That is where the
hypothesis comes from in Theorem 1.1, whose output `P_α ⊞[n] P_β` is assumed simple.
-/

open Polynomial Matrix Finset
open scoped ContDiff

namespace FiniteFree

variable {n : ℕ} {A B U : Matrix (Fin n) (Fin n) ℝ} {h : ℝ → ℝ → ℝ[X]} {γ : Fin n → ℝ}

/-! ### Symmetric pencils -/

/-- Book Milestone `ms:pencil`: a symmetric pencil is a hyperbolic family (its fibers are the
characteristic polynomials of the real symmetric matrices `y A + t B`, which split over `ℝ`). -/
theorem hyperbolicFamily_of_represents (hA : A.IsSymm) (hB : B.IsSymm)
    (hrep : Represents A B h) : HyperbolicFamily h :=
  ⟨hrep.monic, fun y t ↦ by
    rw [← hrep]
    exact (isHermitian_iff_isSymm.2 ((hA.smul y).add (hB.smul t))).splits_charpoly⟩

/-! ### The pencil `A + t B` and its ordered eigenvalues -/

/-- A matrix diagonalised by an orthogonal `U` has characteristic polynomial `P_γ`. -/
theorem charpoly_eq_rootPoly_of_transpose_mul (hU : Uᵀ * U = 1)
    (hdiag : Uᵀ * A * U = diagonal γ) : A.charpoly = rootPoly γ := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  have hA : A = U * diagonal γ * Uᵀ := by
    rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU', Matrix.one_mul, Matrix.mul_assoc,
      hU', Matrix.mul_one]
  rw [hA, charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, charpoly_diagonal, rootPoly]

/-- The ordered eigenvalues of a matrix diagonalised by an orthogonal `U` with monotone
diagonal `γ` are `γ`. -/
theorem sortedRoots_charpoly_eq (hU : Uᵀ * U = 1) (hdiag : Uᵀ * A * U = diagonal γ)
    (hγ : Monotone γ) : sortedRoots n A.charpoly = γ := by
  rw [charpoly_eq_rootPoly_of_transpose_mul hU hdiag, sortedRoots_rootPoly hγ]

/-- `det (X I - A - t B)`, evaluated at `x`, in the eigenbasis `U` of `A`:
`det (diagonal (x - γ) - t Uᵀ B U)`. -/
theorem eval_charpoly_add_smul (hU : Uᵀ * U = 1) (hdiag : Uᵀ * A * U = diagonal γ)
    (B : Matrix (Fin n) (Fin n) ℝ) (x t : ℝ) :
    (A + t • B).charpoly.eval x = det (diagonal (fun k ↦ x - γ k) - t • (Uᵀ * B * U)) := by
  rw [eval_charpoly]
  have hconj : ∀ M : Matrix (Fin n) (Fin n) ℝ, det M = det (Uᵀ * M * U) := fun M ↦ by
    rw [det_mul, det_mul, mul_right_comm, ← det_mul, hU, det_one, one_mul]
  rw [hconj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hdiag,
    Matrix.mul_smul, Matrix.smul_mul, scalar_apply, ← smul_eq_mul_diagonal, Matrix.smul_mul, hU,
    smul_one_eq_diagonal, sub_add_eq_sub_sub, diagonal_sub]

/-- Book Proposition `prop:eigen-velocity`, Milestone `ms:eigvelocity`: the velocity at `t = 0`
of the `i`-th ordered eigenvalue of `A + t B` is `(Uᵀ B U) i i`, for any orthogonal `U`
diagonalising `A` with strictly increasing diagonal `γ`. No symmetry of `A` or `B` is needed:
`A = U (diagonal γ) Uᵀ` is symmetric automatically, and `B` enters only through the linear term
of a determinant. -/
theorem hasDerivAt_sortedRoots_charpoly_add_smul (hU : Uᵀ * U = 1)
    (hdiag : Uᵀ * A * U = diagonal γ) (hγ : StrictMono γ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ sortedRoots n (A + t • B).charpoly i) ((Uᵀ * B * U) i i) 0 := by
  have hAc : A.charpoly = rootPoly γ := charpoly_eq_rootPoly_of_transpose_mul hU hdiag
  have hP0 : (A + (0 : ℝ) • B).charpoly = rootPoly γ := by rw [zero_smul, add_zero, hAc]
  have hsr : sortedRoots n (A + (0 : ℝ) • B).charpoly = γ := by
    rw [hP0, sortedRoots_rootPoly hγ.monotone]
  have key := hasDerivAt_sortedRoots (P := fun t : ℝ ↦ (A + t • B).charpoly) (t₀ := 0)
    (k := ω) (by simp) (fun m ↦ (contDiff_coeff_charpoly_add_smul A B m ω).contDiffAt)
    (fun t ↦ by rw [charpoly_natDegree_eq_dim, Fintype.card_fin])
    (hP0 ▸ (simpleRooted_rootPoly_iff γ).2 hγ.injective)
  refine (hasDerivAt_pi.1 key i).congr_deriv ?_
  -- the denominator `P_γ'(γᵢ) = ∏_{k ≠ i} (γᵢ - γₖ)` and the numerator `-(Uᵀ B U) i i · (same)`
  set D : ℝ := ∏ k ∈ univ.erase i, (γ i - γ k) with hD
  have hDne : D ≠ 0 :=
    prod_ne_zero_iff.2 fun k hk ↦ sub_ne_zero.2 (hγ.injective.ne (ne_of_mem_erase hk).symm)
  have hden : (derivative (A + (0 : ℝ) • B).charpoly).eval
      (sortedRoots n (A + (0 : ℝ) • B).charpoly i) = D := by
    rw [hsr, hP0, eval_derivative_rootPoly]
  have hnum : deriv (fun t : ℝ ↦ (A + t • B).charpoly.eval
      (sortedRoots n (A + (0 : ℝ) • B).charpoly i)) 0 = -(Uᵀ * B * U) i i * D := by
    rw [hsr]
    -- the function is the polynomial `det (diagonal (C (γᵢ - γ)) + X • (-(Uᵀ B U)).map C)` in `t`
    have hpoly : (fun t : ℝ ↦ (A + t • B).charpoly.eval (γ i)) = fun t ↦
        (det (diagonal (fun k ↦ C (γ i - γ k)) + (X : ℝ[X]) • (-(Uᵀ * B * U)).map C)).eval t := by
      funext t
      rw [eval_charpoly_add_smul hU hdiag, ← coe_evalRingHom, RingHom.map_det,
        RingHom.mapMatrix_apply, sub_eq_add_neg, ← smul_neg]
      congr 1
      ext k l
      simp only [Matrix.add_apply, diagonal_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
        Matrix.map_apply, coe_evalRingHom, eval_add, eval_mul, eval_X, eval_C]
      split_ifs
      · rw [eval_C, mul_comm]
      · rw [eval_zero, mul_comm]
    rw [hpoly, Polynomial.deriv, ← coeff_zero_eq_eval_zero, coeff_derivative,
      coeff_one_det_diagonal_add_X_smul, sum_eq_single i]
    · simp [hD]
    · intro j _ hji
      rw [prod_eq_zero (mem_erase.2 ⟨hji.symm, mem_univ i⟩) (sub_self _), mul_zero]
    · simp
  rw [hden, hnum]
  field_simp

/-! ### Trace and Frobenius identities -/

/-- Book Milestone `ms:trace`, eq. `eq:trace-pencil`: for symmetric `M`, the sum of the squared
eigenvalues (the ordered roots of the characteristic polynomial) is `tr (M²)`. -/
theorem sum_sq_sortedRoots_charpoly {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    ∑ i, sortedRoots n M.charpoly i ^ 2 = (M * M).trace := by
  have hH : M.IsHermitian := isHermitian_iff_isSymm.2 hM
  rw [hH.trace_mul_self_eq_sum_sq_eigenvalues]
  have hc : M.charpoly.roots.card = n := by rw [hH.roots_charpoly_eq_eigenvalues]; simp
  have hroots := univ_val_map_sortedRoots hc
  rw [hH.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Function.id_comp] at hroots
  have e₁ : (fun i ↦ sortedRoots n M.charpoly i ^ 2) =
      (fun x : ℝ ↦ x ^ 2) ∘ sortedRoots n M.charpoly := rfl
  have e₂ : (fun i ↦ hH.eigenvalues i ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ hH.eigenvalues := rfl
  rw [sum_eq_multiset_sum, sum_eq_multiset_sum, e₁, e₂, ← Multiset.map_map, ← Multiset.map_map,
    hroots]

/-- The off-diagonal energy of `B` in the eigenbasis `U` of `A`: `∑_{i ≠ j} (Uᵀ B U)ᵢⱼ²`, the
right-hand side `‖off_{A}(B)‖²_F` of Theorem 1.1. -/
noncomputable def offDiagEnergy (U B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, (Uᵀ * B * U) i j ^ 2

/-- Book eq. `eq:diag-off`: the squared Frobenius norm of `Uᵀ B U` is the sum of its diagonal
squares and its off-diagonal energy. -/
theorem sum_sq_eq_diag_add_offDiagEnergy (U B : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, ∑ j, (Uᵀ * B * U) i j ^ 2 = ∑ i, (Uᵀ * B * U) i i ^ 2 + offDiagEnergy U B := by
  rw [offDiagEnergy, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ (add_sum_erase _ _ (mem_univ i)).symm

/-- The off-diagonal energy is nonnegative. -/
theorem offDiagEnergy_nonneg (U B : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ offDiagEnergy U B :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The off-diagonal energy vanishes iff `Uᵀ B U` is diagonal. -/
theorem offDiagEnergy_eq_zero_iff (U B : Matrix (Fin n) (Fin n) ℝ) :
    offDiagEnergy U B = 0 ↔ ∀ i j, i ≠ j → (Uᵀ * B * U) i j = 0 := by
  constructor
  · intro H i j hij
    have h1 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _).1 H i
      (mem_univ i)
    have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h1 j
      (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
    exact (pow_eq_zero_iff two_ne_zero).1 h2
  · intro H
    exact sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦ by
      rw [H i j (ne_of_mem_erase hj).symm, zero_pow two_ne_zero]

/-- Paper eq. (34): a pencil whose off-diagonal energy in an eigenbasis of `A` vanishes is
simultaneously diagonalised, so the form it represents is the product of the `n` real linear
forms `x - yγᵢ - tzᵢ`, with `z` the diagonal of `Uᵀ B U`. -/
theorem splitsIntoLines_of_offDiagEnergy_eq_zero (hrep : Represents A B h) (hU : Uᵀ * U = 1)
    (hdiag : Uᵀ * A * U = diagonal γ) (h0 : offDiagEnergy U B = 0) : SplitsIntoLines n h := by
  obtain ⟨z, hz⟩ : ∃ z : Fin n → ℝ, Uᵀ * B * U = diagonal z :=
    ⟨fun i ↦ (Uᵀ * B * U) i i, Matrix.ext fun i j ↦ by
      rcases eq_or_ne i j with rfl | hij
      · rw [diagonal_apply_eq]
      · rw [(offDiagEnergy_eq_zero_iff U B).1 h0 i j hij, diagonal_apply_ne _ hij]⟩
  refine ⟨γ, z, fun y t ↦ ?_⟩
  have hd : Uᵀ * (y • A + t • B) * U = diagonal (y • γ + t • z) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hdiag, hz,
      ← diagonal_smul, diagonal_add]
    rfl
  rw [← hrep, charpoly_eq_rootPoly_of_transpose_mul hU hd]

end FiniteFree
