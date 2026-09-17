module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

/-!
# Root multiplicity

Destined for `Mathlib/Algebra/Polynomial/RingDivision.lean`, which is where
`Polynomial.rootMultiplicity_eq_rootMultiplicity` and the rest of the `rootMultiplicity` theory
over a commutative ring live. Upstreaming `rootMultiplicity_taylor` there would make that file
import `Mathlib/Algebra/Polynomial/Taylor.lean`, which at present it does not; the two are
related only through `p.comp (X + C t)`, which is what `taylor t` is.

`rootMultiplicity_taylor` was written inside `FiniteFreeCurves/Convolution/Multiplicity.lean` and
`rootMultiplicity_le_natDegree` — over `ℝ` — inside `Fujie/Span.lean`; both were moved here in
`records/20260917_053415`.
-/

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Translating a polynomial translates the multiplicities of its roots. -/
theorem rootMultiplicity_taylor (s t : R) (p : R[X]) :
    (p.taylor s).rootMultiplicity t = p.rootMultiplicity (t + s) := by
  rw [rootMultiplicity_eq_rootMultiplicity, ← taylor_apply, taylor_taylor,
    rootMultiplicity_eq_rootMultiplicity (t := t + s), ← taylor_apply, add_comm]

/-- The multiplicity of a root is at most the degree. -/
theorem rootMultiplicity_le_natDegree [NoZeroDivisors R] [Nontrivial R] {p : R[X]} (hp : p ≠ 0)
    (a : R) : p.rootMultiplicity a ≤ p.natDegree := by
  have := natDegree_le_of_dvd (p.pow_rootMultiplicity_dvd a) hp
  rwa [(monic_X_sub_C a).natDegree_pow, natDegree_X_sub_C, mul_one] at this

end Polynomial
