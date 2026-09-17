module

public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import ToMathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

/-!
# Smoothness of the characteristic polynomial of a pencil

The coefficients of `(A + t • B).charpoly` are polynomial functions of `t`, hence analytic:
by `Matrix.charpoly_add_smul_eq_map` (`ToMathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`)
the pencil's characteristic polynomial is the specialisation at `t` of a single polynomial
over `𝕜[X]`, so each coefficient is `aeval t` of a fixed polynomial and `Polynomial.contDiff_aeval`
applies.

Mathlib has no `Mathlib/Analysis/Matrix/Charpoly.lean`; this is where the lemma would go, next to
`Mathlib/Analysis/Matrix/Spectrum.lean`, since it is the analytic statement about `charpoly` that
the perturbation theory of eigenvalues needs. Merging it into
`Mathlib/Analysis/Calculus/ContDiff/Polynomial.lean` instead would force a matrix import into a
file about polynomials, which is why a new file is the right home.

Used in `FiniteFreeCurves/Curve/Pencil.lean`, where it supplies the smoothness hypothesis of the
implicit function theorem for the ordered eigenvalues of `A + t • B`.
-/

open Polynomial

namespace Matrix

/-- The coefficients of the characteristic polynomial of the pencil `A + t • B` are analytic
functions of `t`. -/
theorem contDiff_coeff_charpoly_add_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : Type*}
    [Fintype n] [DecidableEq n] (A B : Matrix n n 𝕜) (m : ℕ) (k : WithTop ℕ∞) :
    ContDiff 𝕜 k (fun t : 𝕜 ↦ (A + t • B).charpoly.coeff m) := by
  have : (fun t : 𝕜 ↦ (A + t • B).charpoly.coeff m) =
      fun t ↦ aeval t ((A.map C + (X : 𝕜[X]) • B.map C).charpoly.coeff m) := by
    funext t
    rw [charpoly_add_smul_eq_map, coeff_map, coe_evalRingHom, coe_aeval_eq_eval]
  rw [this]
  exact contDiff_aeval _ k

end Matrix
