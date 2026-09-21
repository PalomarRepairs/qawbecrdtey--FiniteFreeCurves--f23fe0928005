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

`rootMultiplicity_smul` says that a nonzero scalar does not move any multiplicity; it is what
lets a *normalized* derivative be read for multiplicities as the derivative itself
(`FiniteFreeCurves/Convolution/Derivative.lean`).

`eq_pow_X_sub_C_of_natDegree_le_rootMultiplicity` is the converse extreme of
`rootMultiplicity_le_natDegree`: a monic polynomial whose multiplicity at one point is as large
as its degree is the corresponding power of `X - C a`. It is how "not a point mass" bounds every
multiplicity of a monic polynomial in `FiniteFreeCurves/Contraction/Frozen.lean`.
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

/-- Scaling by a nonzero constant does not change any root multiplicity. -/
theorem rootMultiplicity_smul [IsDomain R] {c : R} (hc : c ≠ 0) (p : R[X]) (a : R) :
    (c • p).rootMultiplicity a = p.rootMultiplicity a := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [smul_eq_C_mul, rootMultiplicity_mul (mul_ne_zero (by simpa using hc) hp),
      rootMultiplicity_C, zero_add]

/-- A monic polynomial with a root of multiplicity at least its degree is the corresponding
power of a single linear factor. -/
theorem eq_pow_X_sub_C_of_natDegree_le_rootMultiplicity [IsDomain R] {p : R[X]} (hp : p.Monic)
    {a : R} (h : p.natDegree ≤ p.rootMultiplicity a) : p = (X - C a) ^ p.natDegree := by
  obtain ⟨u, hu⟩ := p.pow_rootMultiplicity_dvd a
  have hm : p.rootMultiplicity a ≤ p.natDegree := rootMultiplicity_le_natDegree hp.ne_zero a
  have hu0 : u ≠ 0 := fun h0 ↦ hp.ne_zero (by rw [hu, h0, mul_zero])
  have hmon : ((X - C a) ^ p.rootMultiplicity a * u).Monic := by rw [← hu]; exact hp
  have hdeg : p.natDegree = p.rootMultiplicity a + u.natDegree := by
    conv_lhs => rw [hu]
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hu0, (monic_X_sub_C a).natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have hu1 : u = 1 :=
    (Monic.of_mul_monic_left ((monic_X_sub_C a).pow _) hmon).natDegree_eq_zero.1 (by lia)
  rw [le_antisymm hm h, hu1, mul_one] at hu
  exact hu

end Polynomial
