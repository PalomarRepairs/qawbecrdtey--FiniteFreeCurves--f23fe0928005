module

public import FiniteFreeCurves.Polynomial.RootVector
public import ToMathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Polynomial.ScaleRoots

@[expose] public section

/-!
# Ternary forms, monic in `x`, as families of univariate polynomials

The paper's ternary forms `h(x, y, t)` — the universal form `𝓕ₙ`, the curve polynomial `h_w`,
and the determinantal forms `det (xI - yA - tB)` — are all homogeneous of degree `n` and monic
in `x`. The project does not represent them as `MvPolynomial (Fin 3) ℝ` (book §5.1.1): every use
is through the univariate polynomial `x ↦ h(x, y, t)` at a real parameter `(y, t)`, so a form is
a *family* `h : ℝ → ℝ → ℝ[X]`, and this file fixes the three predicates on such families that
the curve chapters and the Helton–Vinnikov subproject share:

* `IsMonicTernaryForm n h`: `h y t` is monic of degree `n` for every `(y, t)`, and the
  coefficient of `Xᵐ` is a homogeneous polynomial of degree `n - m` in `(y, t)` — the
  homogeneity of the form. The witness is an `MvPolynomial (Fin 2) ℝ`, evaluated at `![y, t]`.
  It is asked for every `m`, not only `m ≤ n`: for `m > n` the coefficient vanishes and `0` is
  homogeneous of degree `0`, so the field is a total statement with no side condition, which is
  what its consumers want (they `choose` the witnesses).
* `HyperbolicFamily h`: monic and real-rooted at every `(y, t)`; this is hyperbolicity in the
  direction `(1, 0, 0)` (book §5.1.3, Gårding's definition specialised to that direction).
* `SplitsIntoLines n h`: `h y t = ∏ᵢ (X - C (y γᵢ + t zᵢ))`, i.e. `h` is a product of `n` real
  linear forms `x - yγᵢ - tzᵢ`, normalised to be monic in `x`. Written with `rootPoly`, so that
  "the output roots are `y γᵢ + t zᵢ`" is literally the definition.
* `Represents A B h`: `h y t = det (x I - y A - t B)`, i.e. the pair `(A, B)` is a determinantal
  representation of the form. This is the *conclusion* of the Helton–Vinnikov theorem and a
  *hypothesis* of everything the curve chapters deduce from it, so it belongs in the layer the
  two share rather than in either of them (it was written in `Curve/Pencil.lean` and moved down
  in `records/20260917_145632`, so that the subproject's statement names it instead of
  repeating its definition). Only the four lemmas that unfold it are here; everything that needs
  the spectral theorem — starting with "a *symmetric* pencil is a hyperbolic family" — is in
  `Curve/Pencil.lean`.

The Helton–Vinnikov theorem (`HeltonVinnikov/Statement.lean`) is stated with the first
predicate as hypothesis and the last as conclusion; this module is therefore the foundational
layer that the subproject imports, and it imports nothing about the convolution. The examples —
`h_w` is a monic ternary form and a hyperbolic family, a split family is both — are in
`Curve/Form.lean`.
-/

open Polynomial

namespace FiniteFree

variable {n : ℕ}

/-- A family `h : ℝ → ℝ → ℝ[X]` is a ternary form of degree `n` in `(x, y, t)`, monic in `x`:
each `h y t` is monic of degree `n`, and its coefficient of `Xᵐ` is a homogeneous polynomial of
degree `n - m` in `(y, t)`. -/
structure IsMonicTernaryForm (n : ℕ) (h : ℝ → ℝ → ℝ[X]) : Prop where
  /-- Every fiber is monic. -/
  monic : ∀ y t, (h y t).Monic
  /-- Every fiber has degree `n`. -/
  natDegree : ∀ y t, (h y t).natDegree = n
  /-- The coefficient of `Xᵐ` is a homogeneous polynomial of degree `n - m` in `(y, t)`. -/
  homogeneous : ∀ m, ∃ P : MvPolynomial (Fin 2) ℝ, P.IsHomogeneous (n - m) ∧
    ∀ y t, (h y t).coeff m = MvPolynomial.eval ![y, t] P

/-- Hyperbolicity in the `x`-direction of a family of polynomials indexed by `(y, t)`: every
fiber is monic and real-rooted (book Definition `def:hyperbolic`). -/
def HyperbolicFamily (h : ℝ → ℝ → ℝ[X]) : Prop :=
  (∀ y t, (h y t).Monic) ∧ (∀ y t, RealRooted (h y t))

/-- A family splits into `n` real lines when it is the product of the `n` forms
`x - yγᵢ - tzᵢ`, i.e. `h y t = P_{yγ + tz}` (paper: "`h_w` is a product of real linear forms",
Theorem 1.1). -/
def SplitsIntoLines (n : ℕ) (h : ℝ → ℝ → ℝ[X]) : Prop :=
  ∃ γ z : Fin n → ℝ, ∀ y t, h y t = rootPoly (y • γ + t • z)

/-- The fibers of a hyperbolic family are monic. -/
theorem HyperbolicFamily.monic {h : ℝ → ℝ → ℝ[X]} (hh : HyperbolicFamily h) (y t : ℝ) :
    (h y t).Monic :=
  hh.1 y t

/-- The fibers of a hyperbolic family are real-rooted. -/
theorem HyperbolicFamily.realRooted {h : ℝ → ℝ → ℝ[X]} (hh : HyperbolicFamily h) (y t : ℝ) :
    RealRooted (h y t) :=
  hh.2 y t

/-- A monic ternary form whose fibers are real-rooted is a hyperbolic family. -/
theorem IsMonicTernaryForm.hyperbolicFamily {h : ℝ → ℝ → ℝ[X]} (hform : IsMonicTernaryForm n h)
    (hhyp : ∀ y t, RealRooted (h y t)) : HyperbolicFamily h :=
  ⟨hform.monic, hhyp⟩

/-- The degree parameter of a monic ternary form is unique: it is read off from any one fiber. -/
theorem IsMonicTernaryForm.natDegree_eq {h : ℝ → ℝ → ℝ[X]} {m : ℕ}
    (hform : IsMonicTernaryForm n h) (hm : IsMonicTernaryForm m h) : n = m := by
  rw [← hform.natDegree 0 0, hm.natDegree 0 0]

/-- Homogeneity, in the form the rest of the project uses it: scaling the parameter `(y, t)`
by `c` scales the roots of the fiber by `c`, i.e. `h (cy) (ct) = (h y t).scaleRoots c`. The
statement holds for every `c`, `0` included, where both sides are `Xⁿ`. -/
theorem IsMonicTernaryForm.scaleRoots {h : ℝ → ℝ → ℝ[X]} (hform : IsMonicTernaryForm n h)
    (c y t : ℝ) : h (c * y) (c * t) = (h y t).scaleRoots c := by
  ext m
  obtain ⟨P, hP, hPe⟩ := hform.homogeneous m
  have hsmul : (![c * y, c * t] : Fin 2 → ℝ) = c • ![y, t] := by
    ext i; fin_cases i <;> simp
  rw [coeff_scaleRoots, hform.natDegree y t, hPe, hPe, hsmul, hP.eval_smul, mul_comm]

/-- The fibers of a monic ternary form are nonzero. -/
theorem IsMonicTernaryForm.ne_zero {h : ℝ → ℝ → ℝ[X]} (hform : IsMonicTernaryForm n h)
    (y t : ℝ) : h y t ≠ 0 :=
  (hform.monic y t).ne_zero

/-! ### Determinantal representations -/

variable {A B : Matrix (Fin n) (Fin n) ℝ} {h : ℝ → ℝ → ℝ[X]}

/-- `(A, B)` represents the family `h` when `h y t = det (X I - y A - t B)` for all `y`, `t`
(paper eq. (9), "`h_w = det (xI - yA_w - tB_w)`"). -/
def Represents (A B : Matrix (Fin n) (Fin n) ℝ) (h : ℝ → ℝ → ℝ[X]) : Prop :=
  ∀ y t, (y • A + t • B).charpoly = h y t

/-- The fiber of a pencil at `(1, 0)` is the characteristic polynomial of `A`. -/
theorem Represents.charpoly_left (hrep : Represents A B h) : A.charpoly = h 1 0 := by
  rw [← hrep, one_smul, zero_smul, add_zero]

/-- The fiber of a pencil at `(0, 1)` is the characteristic polynomial of `B`. -/
theorem Represents.charpoly_right (hrep : Represents A B h) : B.charpoly = h 0 1 := by
  rw [← hrep, zero_smul, one_smul, zero_add]

/-- The fibers of a pencil are monic. -/
theorem Represents.monic (hrep : Represents A B h) (y t : ℝ) : (h y t).Monic :=
  hrep y t ▸ Matrix.charpoly_monic _

/-- The fibers of a pencil have degree `n`. -/
theorem Represents.natDegree (hrep : Represents A B h) (y t : ℝ) : (h y t).natDegree = n := by
  rw [← hrep, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

end FiniteFree
