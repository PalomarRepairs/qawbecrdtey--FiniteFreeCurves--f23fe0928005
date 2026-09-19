module

public import FiniteFreeCurves.Polynomial.RealRooted
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

/-!
# Real-rooted bivariate polynomials

Hanselka's theorem (arXiv:1610.06634, Theorem 1; book, the chapter on the Helton–Vinnikov
theorem, §"Proof strategies") is a statement about polynomials in two variables, one of which
is distinguished: `f ∈ ℝ[x][t]`, monic in `t`, such that every specialisation `x ↦ a` of the
coefficients gives a real-rooted polynomial in `t`. This file fixes that predicate and its
closure properties; the theorem itself is in `HeltonVinnikov/Hanselka.lean`, and the reduction
of the Helton–Vinnikov theorem to it is in `HeltonVinnikov/Reduction.lean`.

The type is `ℝ[X][X]`, i.e. `Polynomial (Polynomial ℝ)`: the *outer* variable is Hanselka's
`t`, the eigenvalue variable, and the inner one is his `x`, the parameter. `Monic` and
`natDegree` therefore refer to the outer variable, and `Polynomial.map (evalRingHom a)` is the
specialisation `x ↦ a`, which is exactly the fiber of the family in the main library's
vocabulary: `f.map (evalRingHom y) = h y 1` in `Reduction.lean`.

`RealRootedFamily` is the bivariate analogue of the main library's `HyperbolicFamily`
(`Curve/TernaryForm.lean`), without homogeneity: a hyperbolic ternary form dehomogenises to a
real-rooted bivariate polynomial and back. Keeping it a separate definition is deliberate —
Hanselka's theorem knows nothing about forms, and the two predicates live over different types.

The nontrivial direction of the theorem is the one that produces a matrix; the converse,
"the characteristic polynomial of a symmetric matrix over `ℝ[x]` is real rooted", is
`realRootedFamily_charpoly` and is the reason the hypothesis of Hanselka's theorem is the right
one.
-/

open Polynomial

namespace HeltonVinnikov

/-- Hanselka's real-rootedness for a bivariate polynomial `f ∈ ℝ[x][t]`, monic in the outer
variable `t`: every specialisation `x ↦ a` of the coefficients has only real roots. -/
def RealRootedFamily (f : ℝ[X][X]) : Prop :=
  ∀ a : ℝ, FiniteFree.RealRooted (f.map (Polynomial.evalRingHom a))

variable {f g : ℝ[X][X]}

/-- A product of real-rooted families is real rooted. -/
theorem RealRootedFamily.mul (hf : RealRootedFamily f) (hg : RealRootedFamily g) :
    RealRootedFamily (f * g) := fun a ↦ by
  rw [Polynomial.map_mul]
  exact (hf a).mul (hg a)

/-- The left factor of a real-rooted family is real rooted, as soon as the right one is monic
(so that no specialisation of it vanishes). -/
theorem RealRootedFamily.of_mul_left (h : RealRootedFamily (f * g)) (hg : g.Monic) :
    RealRootedFamily f := fun a ↦ by
  have := h a
  rw [Polynomial.map_mul] at this
  exact this.of_mul_left (hg.map _).ne_zero

/-- The right factor of a real-rooted family is real rooted, as soon as the left one is monic. -/
theorem RealRootedFamily.of_mul_right (h : RealRootedFamily (f * g)) (hf : f.Monic) :
    RealRootedFamily g := fun a ↦ by
  have := h a
  rw [Polynomial.map_mul] at this
  exact this.of_mul_right (hf.map _).ne_zero

/-- Substituting a polynomial for `x` preserves real rootedness of a family: the fiber of
`f (q (x), t)` over a real point `a` is the fiber of `f` over `q (a)`. -/
theorem RealRootedFamily.comp (hf : RealRootedFamily f) (q : ℝ[X]) :
    RealRootedFamily (f.map (Polynomial.compRingHom q)) := by
  intro a
  have hfiber : (f.map (Polynomial.compRingHom q)).map (evalRingHom a)
      = f.map (evalRingHom (q.eval a)) := by
    rw [Polynomial.map_map]
    exact congrArg (f.map ·)
      (RingHom.ext fun p ↦ by simp [Polynomial.eval_comp])
  rw [hfiber]
  exact hf _

/-- The easy direction of Hanselka's theorem: the characteristic polynomial of a symmetric
matrix over `ℝ[x]` is a real-rooted family, because every specialisation is the characteristic
polynomial of a real symmetric matrix. -/
theorem realRootedFamily_charpoly {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ[X]} (hM : M.IsSymm) :
    RealRootedFamily M.charpoly := fun a ↦ by
  have hH : (M.map (Polynomial.evalRingHom a) : Matrix (Fin n) (Fin n) ℝ).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.2 (hM.map _)
  rw [← Matrix.charpoly_map]
  exact hH.splits_charpoly

end HeltonVinnikov
