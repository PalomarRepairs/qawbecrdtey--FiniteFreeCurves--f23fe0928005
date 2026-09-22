module

public import FiniteFreeCurves.Curve.TernaryForm
public import ToMathlib.Algebra.MvPolynomial.Degrees
public import ToMathlib.Algebra.MvPolynomial.Eval
public import ToMathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import ToMathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section

/-!
# Dehomogenising a ternary form, and rehomogenising a pencil

Hanselka's theorem (`HeltonVinnikov/Hanselka.lean`) is a statement about a *bivariate*
polynomial `f ∈ ℝ[x][t]`; the Helton–Vinnikov theorem is a statement about a *ternary* form
`h(x, y, t)`, homogeneous of degree `n` and monic in `x`. This file is the dictionary between
the two, and it is the whole of the homogeneity bookkeeping in the subproject: nothing below
it (Hanselka's theorem, the degree argument of `HeltonVinnikov/Degree.lean`) ever mentions a
form again.

## Dehomogenising

`exists_bivariate` sets `t = 1`. The form is a family `h : ℝ → ℝ → ℝ[X]`, so the fiber at
`(y, 1)` is `h y 1`, and the coefficient of `Xᵐ` in it is `MvPolynomial.eval ![y, 1] Pₘ` for
the homogeneous witness `Pₘ` of degree `n - m` supplied by `IsMonicTernaryForm`. Substituting
`X` for the first variable and `1` for the second turns `Pₘ` into a univariate `pₘ ∈ ℝ[X]` of
degree at most `n - m` whose values are those coefficients, and `f := ∑ₘ pₘ Xᵐ ∈ ℝ[x][t]` is
the dehomogenisation: monic of degree `n`, with `f.map (evalRingHom y) = h y 1`.

The choice `t = 1` rather than `y = 1` is what makes the matrices come out in the order the
interface wants. A symmetric `M ∈ Symₙ ℝ[x]` with `M.charpoly = f` is `A.map C + X • B.map C`
for real symmetric `A`, `B` (`HeltonVinnikov/Degree.lean`), and specialising `x ↦ y` gives
`(y • B + A).charpoly = h y 1`: the coefficient `B` of the *inner* variable is the coefficient
of `y`, which is the first argument of `Represents`, so `Statement.lean` returns
`Represents B A h`.

## Rehomogenising

`representsOver_of_forall_charpoly` goes back, over any `ℝ`-algebra `R` that is a domain: the
real symmetric case `R = ℝ` (`represents_of_forall_charpoly`) and the Hermitian case `R = ℂ`
(`HeltonVinnikov/HermitianStatement.lean`) are its two instances, and nothing in the proof knows
which — the parameters `(y, t)` stay real and only the matrices move. Homogeneity is available as
`IsMonicTernaryForm.scaleRoots`: `h (cy) (ct) = (h y t).scaleRoots c`, matched on the matrix
side by `Matrix.charpoly_smul`: `(c • M).charpoly = M.charpoly.scaleRoots c`. Every
`(y, t)` with `t ≠ 0` is `t · (y / t, 1)`, and every `(y, 0)` is `y · (1, 0)`, so the two
scalings reduce the whole plane to the line `t = 1` **and the single point `(1, 0)`**, which
no scaling reaches from `t = 1` (scaling preserves the line `t = 0`).

That one point is settled by a density argument in `t`: for `t ≠ 0` the first case already
gives `h 1 t = (A + t • B).charpoly`, and both sides have coefficients that are *polynomial
functions* of `t` — on the left by the homogeneous witness `Pₘ`, on the right by
`Matrix.charpoly_add_smul_eq_map`. Two polynomials over the domain `R` agreeing on the infinitely
many points `algebraMap ℝ R t`, `t ≠ 0`, agree everywhere, so the identity extends to `t = 0`,
i.e. `A.charpoly = (h 1 0).map (algebraMap ℝ R)`. (`algebraMap ℝ R` is injective because `ℝ` is
a field and `R` is nontrivial, so no hypothesis beyond `IsDomain R` is needed.)
-/

open Polynomial FiniteFree

namespace HeltonVinnikov

variable {n : ℕ} {h : ℝ → ℝ → ℝ[X]}

/-- Dehomogenisation at `t = 1`: a monic ternary form of degree `n` gives a monic bivariate
polynomial of degree `n` whose specialisations are the fibers `h y 1`, with the coefficient of
`Xᵐ` of degree at most `n - m`. -/
theorem exists_bivariate (hform : IsMonicTernaryForm n h) :
    ∃ f : ℝ[X][X], f.Monic ∧ f.natDegree = n ∧ (∀ m, (f.coeff m).natDegree ≤ n - m) ∧
      ∀ y : ℝ, f.map (Polynomial.evalRingHom y) = h y 1 := by
  choose P hPhom hPeval using hform.homogeneous
  set p : ℕ → ℝ[X] := fun m ↦ MvPolynomial.aeval ![Polynomial.X, 1] (P m) with hpdef
  have hpeval : ∀ (m : ℕ) (y : ℝ), (p m).eval y = (h y 1).coeff m := by
    intro m y
    have harg : (fun i ↦ Polynomial.eval y ((![Polynomial.X, 1] : Fin 2 → ℝ[X]) i)) = ![y, 1] := by
      funext i
      fin_cases i <;> simp
    rw [hpdef]
    simp only
    rw [MvPolynomial.eval_aeval, harg, hPeval m y 1]
  have hpdeg : ∀ m, (p m).natDegree ≤ n - m := fun m ↦
    (MvPolynomial.natDegree_aeval_le (fun i ↦ by fin_cases i <;> simp) (P m)).trans
      (hPhom m).totalDegree_le
  have hpn : p n = 1 := by
    refine Polynomial.funext fun y ↦ ?_
    rw [hpeval n y, Polynomial.eval_one]
    have hmo := (hform.monic y 1).coeff_natDegree
    rwa [hform.natDegree y 1] at hmo
  have hpzero : ∀ m, n < m → p m = 0 := by
    intro m hm
    refine Polynomial.funext fun y ↦ ?_
    rw [hpeval m y, Polynomial.eval_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hform.natDegree y 1]; exact hm)
  set f : ℝ[X][X] := ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (p m) with hfdef
  have hfcoeff : ∀ m, f.coeff m = p m := by
    intro m
    rw [hfdef, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq' (Finset.range (n + 1)) m p,
      Finset.mem_range]
    by_cases hm : m < n + 1
    · simp [hm]
    · simp [hm, hpzero m (by lia)]
  have hfle : f.natDegree ≤ n := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by rw [Finset.mem_range] at hm; lia)
  refine ⟨f, Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hfle (by rw [hfcoeff, hpn]),
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hfle (by rw [hfcoeff, hpn]; exact one_ne_zero),
    fun m ↦ by rw [hfcoeff]; exact hpdeg m, fun y ↦ ?_⟩
  ext m
  rw [Polynomial.coeff_map, hfcoeff, Polynomial.coe_evalRingHom, hpeval m y]

/-- **Rehomogenisation**, over an `ℝ`-algebra that is a domain: a pencil over `R` whose fiber at
`t = 1` is the image of `h y 1` for every `y` represents the whole form. The real symmetric case
(`represents_of_forall_charpoly`) and the Hermitian case `R = ℂ` are its two instances; nothing
in the proof knows which. -/
theorem representsOver_of_forall_charpoly {R : Type*} [CommRing R] [IsDomain R] [Algebra ℝ R]
    (hform : IsMonicTernaryForm n h) {A B : Matrix (Fin n) (Fin n) R}
    (hAB : ∀ y : ℝ, (y • A + B).charpoly = (h y 1).map (algebraMap ℝ R)) :
    RepresentsOver R A B h := by
  have hinj : Function.Injective (algebraMap ℝ R) := (algebraMap ℝ R).injective
  have hlc : ∀ y t : ℝ, algebraMap ℝ R (h y t).leadingCoeff ≠ 0 := fun y t ↦ by
    rw [(hform.monic y t).leadingCoeff, map_one]
    exact one_ne_zero
  have key : ∀ y t : ℝ, t ≠ 0 → (y • A + t • B).charpoly = (h y t).map (algebraMap ℝ R) := by
    intro y t ht
    have hyt : t * (y / t) = y := by field_simp
    have hscale : h y t = (h (y / t) 1).scaleRoots t := by
      have hs := hform.scaleRoots t (y / t) 1
      rwa [hyt, mul_one] at hs
    rw [hscale, Polynomial.map_scaleRoots _ _ _ (hlc (y / t) 1), ← hAB (y / t),
      ← Matrix.charpoly_smul, algebraMap_smul, smul_add, smul_smul, hyt]
  have hA0 : A.charpoly = (h 1 0).map (algebraMap ℝ R) := by
    choose P _ hPeval using hform.homogeneous
    ext m
    set q₁ : R[X] := (A.map C + (X : R[X]) • B.map C).charpoly.coeff m with hq₁
    set q₂ : R[X] := (MvPolynomial.aeval ![1, Polynomial.X] (P m) : ℝ[X]).map (algebraMap ℝ R)
      with hq₂
    have he₁ : ∀ t : R, q₁.eval t = ((A + t • B).charpoly).coeff m := by
      intro t
      rw [hq₁, Matrix.charpoly_add_smul_eq_map A B t, Polynomial.coeff_map,
        Polynomial.coe_evalRingHom]
    have he₂ : ∀ t : ℝ, q₂.eval (algebraMap ℝ R t) = algebraMap ℝ R ((h 1 t).coeff m) := by
      intro t
      have harg :
          (fun i ↦ Polynomial.eval t ((![1, Polynomial.X] : Fin 2 → ℝ[X]) i)) = ![1, t] := by
        funext i
        fin_cases i <;> simp
      rw [hq₂, Polynomial.eval_map, Polynomial.eval₂_at_apply, MvPolynomial.eval_aeval, harg,
        hPeval m 1 t]
    have hq : q₁ = q₂ := by
      refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
        ((Set.infinite_image_iff hinj.injOn).2 ((Set.finite_singleton (0 : ℝ)).infinite_compl)))
      rintro _ ⟨t, ht, rfl⟩
      change Polynomial.eval _ q₁ = Polynomial.eval _ q₂
      rw [he₁ (algebraMap ℝ R t), he₂ t, algebraMap_smul]
      have hkey := key 1 t (by simpa using ht)
      rw [one_smul] at hkey
      rw [hkey, Polynomial.coeff_map]
    have e₁ : A.charpoly.coeff m = q₁.eval 0 := by rw [he₁ 0]; simp
    have e₂ : q₂.eval 0 = algebraMap ℝ R ((h 1 0).coeff m) := by
      have h0 := he₂ 0
      rwa [map_zero] at h0
    rw [Polynomial.coeff_map, e₁, hq, e₂]
  intro y t
  rcases eq_or_ne t 0 with rfl | ht
  · have h1 : h y 0 = (h 1 0).scaleRoots y := by
      have hs := hform.scaleRoots y 1 0
      rwa [mul_one, mul_zero] at hs
    rw [zero_smul, add_zero, h1, Polynomial.map_scaleRoots _ _ _ (hlc 1 0), ← hA0,
      ← Matrix.charpoly_smul, algebraMap_smul]
  · exact key y t ht

/-- Rehomogenisation: a symmetric pencil whose fiber at `t = 1` is `h y 1` for every `y`
represents the whole form. This is `representsOver_of_forall_charpoly` at `R = ℝ`. -/
theorem represents_of_forall_charpoly (hform : IsMonicTernaryForm n h)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hAB : ∀ y : ℝ, (y • A + B).charpoly = h y 1) :
    Represents A B h :=
  representsOver_real_iff.1 (representsOver_of_forall_charpoly hform fun y ↦ by
    rw [hAB y, Algebra.algebraMap_self, Polynomial.map_id])

end HeltonVinnikov
