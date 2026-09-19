module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

/-!
# Taylor shifts and derivatives

Destined for `Mathlib/Algebra/Polynomial/Taylor.lean`, which already imports everything these
proofs use.

`Polynomial.coeff_taylor_natDegree_sub_one` is the Tschirnhaus transformation: it says by how
much a Taylor shift moves the second coefficient, so that the shift killing it can be read off.
It sits next to `Polynomial.coeff_taylor_natDegree`, which is the same computation one degree up.

That `taylor s` commutes with `∂` is what makes the finite free convolution translation
covariant; both lemmas were written inside `FiniteFreeCurves/Convolution/Covariance.lean` and
moved here in `records/20260917_053415`. The third `taylor` lemma of that group,
`Polynomial.rootMultiplicity_taylor`, is in `ToMathlib/Algebra/Polynomial/RingDivision.lean`
instead, because its proof needs `rootMultiplicity`.
-/

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- `taylor s` commutes with `derivative`. -/
theorem derivative_taylor (s : R) (p : R[X]) :
    (p.taylor s).derivative = p.derivative.taylor s := by
  rw [taylor_apply, taylor_apply, derivative_comp, derivative_X_add_C, one_mul]

/-- `taylor s` commutes with iterated derivatives. -/
theorem iterate_derivative_taylor (s : R) (p : R[X]) (k : ℕ) :
    derivative^[k] (p.taylor s) = (derivative^[k] p).taylor s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_taylor,
      ← Function.iterate_succ_apply' derivative]

/-- The Taylor shift by `r` adds `n * leadingCoeff * r` to the coefficient of `X ^ (n - 1)`,
where `n` is the degree. This is the **Tschirnhaus transformation**: over a ring in which `n` is
invertible, shifting a monic polynomial of degree `n` by `-f.coeff (n - 1) / n` makes its second
coefficient vanish. Compare `Polynomial.coeff_taylor_natDegree`. -/
theorem coeff_taylor_natDegree_sub_one (r : R) (f : R[X]) :
    (taylor r f).coeff (f.natDegree - 1)
      = f.coeff (f.natDegree - 1) + f.natDegree * f.leadingCoeff * r := by
  rcases Nat.eq_zero_or_pos f.natDegree with hd | hd
  · rw [hd, Nat.zero_sub, taylor_coeff_zero, eq_C_of_natDegree_eq_zero hd]
    simp
  have hsub : 1 + (f.natDegree - 1) = f.natDegree := by lia
  have key : hasseDeriv (f.natDegree - 1) f
      = C (f.coeff (f.natDegree - 1)) + C ((f.natDegree : R) * f.leadingCoeff) * X := by
    ext i
    rw [hasseDeriv_coeff]
    match i with
    | 0 => simp
    | 1 =>
      rw [hsub, Nat.choose_symm (by lia), Nat.choose_one_right]
      simp [coeff_natDegree]
    | (k + 2) =>
      rw [coeff_eq_zero_of_natDegree_lt (by lia)]
      simp
  rw [taylor_coeff, key]
  simp [mul_assoc]

/-- A root of a Taylor shift of `f`, pushed along a ring homomorphism, gives a root of `f`. -/
theorem isRoot_map_of_taylor {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {f : R[X]} {c : R} {y : S} (hy : ((taylor c f).map φ).IsRoot y) :
    (f.map φ).IsRoot (y + φ c) := by
  rwa [IsRoot, ← taylor_eval, ← map_taylor]

end Polynomial
