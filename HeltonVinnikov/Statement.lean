module

public import FiniteFreeCurves.Curve.TernaryForm
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-!
# The Helton–Vinnikov theorem (Lax conjecture in three variables)

The single statement of the Helton–Vinnikov subproject (book, chapter on the Helton–Vinnikov
theorem, §"The interface"): a ternary form of degree `n`, monic in `x` and hyperbolic in the
`x`-direction, is `det (xI - yA - tB)` for real symmetric matrices `A`, `B`. It is stated once,
here, in the namespace `FiniteFree` and in the main library's vocabulary
(`IsMonicTernaryForm`, `RealRooted`, `Represents`); the consumer in `FiniteFreeCurves/`
(`Curve/Defect.lean`, Theorem 1.1) refers to this declaration and to nothing else in
`HeltonVinnikov/`.

The conclusion is spelled with `Represents A B h`, not with its definition `∀ y t,
(y • A + t • B).charpoly = h y t`: that predicate is what the curve chapters state their side of
the interface in, so writing it out here would be the second copy of the statement that the
project's subproject rule forbids, and a later change to its shape would silently stop matching.
`Represents` therefore lives in `Curve/TernaryForm.lean`, the lowest layer both sides need.

The form is a family `h : ℝ → ℝ → ℝ[X]` (book §5.1.1 and the leannote of the interface
section); a proof will want the `MvPolynomial (Fin 3) ℝ` form internally, and the conversion
belongs to this subproject. Nothing is claimed about uniqueness of `(A, B)`, no smoothness of
the curve `V(h)` is assumed (the split forms of Theorem 1.1 are singular), and the matrices are
real symmetric, not merely Hermitian. Recommended route: Hanselka's algebraic proof (book, the
section "Proof strategies" of the same chapter).

The theorem is **taken as an assumption**: its proof is the documented `sorry` below, the only
one in the project. Discharging it must change nothing outside this directory.
-/

open Polynomial

namespace FiniteFree

/-- The Helton–Vinnikov theorem (Lax conjecture in three variables): a ternary form of degree
`n`, monic in `x` and hyperbolic in the `x`-direction, is `det (xI - yA - tB)` for real
symmetric `A`, `B`. Stated once, here; every consumer refers to this declaration. -/
theorem heltonVinnikov {n : ℕ} {h : ℝ → ℝ → ℝ[X]} (hform : IsMonicTernaryForm n h)
    (hhyp : ∀ y t, RealRooted (h y t)) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A.IsSymm ∧ B.IsSymm ∧ Represents A B h := by
  sorry -- the Helton–Vinnikov subproject; see the book, the chapter on the Helton–Vinnikov theorem

end FiniteFree
