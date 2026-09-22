module

public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Complex.Module
public import ToMathlib.Algebra.Polynomial.BigOperators
public import ToMathlib.Algebra.Polynomial.Derivative
public import ToMathlib.Algebra.Star.Basic
public import ToMathlib.RingTheory.DedekindDomain.Different

@[expose] public section

/-!
# The complex line over the real one: `ℂ[x] | ℝ[x]` and `ℂ(x) | ℝ(x)`

The quadratic extension obtained by adjoining `i` to the polynomial ring and to the field of
rational functions in one variable over `ℝ`. Everything here is elementary, and all of it comes
from one decomposition: a complex polynomial is `a + i b` with `a` and `b` real
(`Polynomial.exists_map_add_mul_map_of_complex`, an induction over monomials), and `a` and `b`
are then unique (`Polynomial.eq_zero_of_map_add_mul_map_eq_zero`).

* `Algebra ℝ[X] ℂ[X]` and `Algebra (RatFunc ℝ) (RatFunc ℂ)`: the coefficientwise inclusions,
  with their scalar towers. Mathlib has neither; the generic `Algebra R[X] S[X]` is not an
  instance there because for `S = R` it would compete with `Algebra.id R[X]` without being
  definitionally equal to it (`Polynomial.map_id` is a theorem, not `rfl`), but the instance for
  this one pair of rings has no competitor.
* `Polynomial.complexConj`, `RatFunc.complexConj`: coefficientwise conjugation, involutive and
  fixing the real subring pointwise; `Polynomial.complexConjEnd` is its `RingHom` form and
  `Polynomial.degree_complexConj` says it preserves degrees. `Polynomial.eval_complexConj`
  intertwines it with conjugation of the argument, and
  `Polynomial.natDegree_sum_mul_complexConj` is the Hermitian analogue of
  `Polynomial.natDegree_sum_sq`: the degree of `∑ pᵢ p̄ᵢ` is twice the largest degree of its
  summands, because the top coefficient is `∑ ‖(pᵢ)_d‖²`.
* `Polynomial.basisComplex`, `RatFunc.basisComplex`: `1` and `i` as a basis, whence
  `RatFunc.finrank_complex : [ℂ(x) : ℝ(x)] = 2`.
* `RatFunc.not_isSquare_neg_one`, `RatFunc.irreducible_X_sq_add_one`: `ℝ(x)` is formally real.
* `RatFunc.complexConj_complexI_ne`: the conjugation is not the identity.
* `Polynomial.differentIdeal_real_complex_eq_top`: `ℂ[x] | ℝ[x]` is everywhere unramified, since
  the derivative of `X² + 1` at `i` is the unit `2i`.

Destined for a **new** file `Mathlib/FieldTheory/RatFunc/Complex.lean`. It is a leaf, importing
`Mathlib/FieldTheory/RatFunc/AsPolynomial.lean`, `Mathlib/LinearAlgebra/Complex/Module.lean`
(for `Algebra ℝ ℂ` and `Complex.algHom_ext`), `Mathlib/FieldTheory/KummerExtension.lean` (for
`X_pow_sub_C_irreducible_of_prime`) and `Mathlib/RingTheory/DedekindDomain/Different.lean` (for
`differentIdeal`, and for the two lemmas of `ToMathlib/RingTheory/DedekindDomain/Different.lean`
that the last result uses). Nothing imports it, so the merge costs no import anywhere else and
no import direction has to be chosen. The `ToMathlib` import of
`Algebra/Polynomial/BigOperators.lean` costs the merge nothing either: the only lemma taken from
there, `Polynomial.coeff_mul_two_mul`, is destined for
`Mathlib/Algebra/Polynomial/BigOperators.lean`, which
`Mathlib/FieldTheory/RatFunc/AsPolynomial.lean` already reaches, and the same holds of
`Algebra/Star/Basic.lean`.
-/

open Polynomial Module
open scoped nonZeroDivisors

/-- `ℝ[x] ⊆ ℂ[x]`, coefficientwise. -/
noncomputable instance : Algebra ℝ[X] ℂ[X] :=
  (Polynomial.mapRingHom (algebraMap ℝ ℂ)).toAlgebra

theorem Polynomial.algebraMap_real_complex (p : ℝ[X]) :
    algebraMap ℝ[X] ℂ[X] p = p.map (algebraMap ℝ ℂ) := rfl

theorem Polynomial.algebraMap_real_complex_injective :
    Function.Injective (algebraMap ℝ[X] ℂ[X]) :=
  Polynomial.map_injective _ (algebraMap ℝ ℂ).injective

instance : FaithfulSMul ℝ[X] ℂ[X] :=
  (faithfulSMul_iff_algebraMap_injective ℝ[X] ℂ[X]).2 Polynomial.algebraMap_real_complex_injective

theorem RatFunc.algebraMap_real_complex_injective :
    Function.Injective (algebraMap ℝ[X] (RatFunc ℂ)) := by
  rw [IsScalarTower.algebraMap_eq ℝ[X] ℂ[X] (RatFunc ℂ)]
  exact (IsFractionRing.injective ℂ[X] (RatFunc ℂ)).comp
    Polynomial.algebraMap_real_complex_injective

/-- `ℝ(x) ⊆ ℂ(x)`. -/
noncomputable instance : Algebra (RatFunc ℝ) (RatFunc ℂ) :=
  (IsFractionRing.lift RatFunc.algebraMap_real_complex_injective).toAlgebra

instance : IsScalarTower ℝ[X] (RatFunc ℝ) (RatFunc ℂ) :=
  IsScalarTower.of_algebraMap_eq fun p ↦
    (IsFractionRing.lift_algebraMap RatFunc.algebraMap_real_complex_injective p).symm

section Conjugation

/-- Coefficientwise conjugation of `ℂ[x]`. -/
noncomputable def Polynomial.complexConj : ℂ[X] ≃+* ℂ[X] :=
  Polynomial.mapEquiv (starRingAut (R := ℂ))

-- not `@[simp]`: it would unfold `complexConj` before `complexConj_algebraMap` could fire
theorem Polynomial.complexConj_apply (p : ℂ[X]) :
    Polynomial.complexConj p = p.map (starRingEnd ℂ) := rfl

/-- Coefficientwise conjugation of `ℂ[x]` as a ring homomorphism, in the pattern of
`starRingEnd` beside `starRingAut`. It is the semilinearity of a Hermitian form over `ℂ[x]`,
where a `RingHom` and not a `RingEquiv` is what `M →ₛₗ[σ] N` asks for. -/
noncomputable def Polynomial.complexConjEnd : ℂ[X] →+* ℂ[X] :=
  (Polynomial.complexConj : ℂ[X] ≃+* ℂ[X]).toRingHom

@[simp] theorem Polynomial.complexConjEnd_apply (p : ℂ[X]) :
    Polynomial.complexConjEnd p = Polynomial.complexConj p := rfl

/-- Coefficientwise conjugation is `Polynomial.map` of the conjugation of `ℂ`, as a ring
homomorphism. This is the form the matrix lemmas stated for a bare ring endomorphism ask for
(`Matrix.exists_transpose_map_map_C_add_X_smul`). -/
theorem Polynomial.complexConjEnd_eq_mapRingHom :
    Polynomial.complexConjEnd = Polynomial.mapRingHom (starRingEnd ℂ) := rfl

theorem Polynomial.complexConj_involutive :
    Function.Involutive Polynomial.complexConj := fun p ↦ by
  simp only [Polynomial.complexConj_apply, Polynomial.map_map]
  simp

/-- Conjugation preserves degrees: the hypothesis Djoković's reduction asks of its involution. -/
@[simp] theorem Polynomial.degree_complexConj (p : ℂ[X]) :
    (Polynomial.complexConj p).degree = p.degree := by
  rw [Polynomial.complexConj_apply]
  exact Polynomial.degree_map_eq_of_injective (starRingEnd ℂ).injective p

theorem Polynomial.complexConj_algebraMap (p : ℝ[X]) :
    Polynomial.complexConj (algebraMap ℝ[X] ℂ[X] p) = algebraMap ℝ[X] ℂ[X] p := by
  simp only [Polynomial.complexConj_apply, Polynomial.algebraMap_real_complex,
    Polynomial.map_map, show (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ from
      RingHom.ext fun r ↦ Complex.conj_ofReal r]

/-- The simp-normal form of `Polynomial.complexConj_algebraMap`: `algebraMap ℝ[X] ℂ[X]` is
`RingHom.toAlgebra` of `Polynomial.map`, and `simp` unfolds it to the latter. -/
@[simp] theorem Polynomial.complexConj_map_ofReal (p : ℝ[X]) :
    Polynomial.complexConj (p.map (algebraMap ℝ ℂ)) = p.map (algebraMap ℝ ℂ) :=
  Polynomial.complexConj_algebraMap p

theorem Polynomial.coeff_complexConj (p : ℂ[X]) (n : ℕ) :
    (Polynomial.complexConj p).coeff n = starRingEnd ℂ (p.coeff n) := by
  rw [Polynomial.complexConj_apply, Polynomial.coeff_map]

theorem Polynomial.natDegree_complexConj (p : ℂ[X]) :
    (Polynomial.complexConj p).natDegree = p.natDegree :=
  Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_complexConj p)

/-- Conjugation intertwines evaluation with conjugation of the argument. -/
theorem Polynomial.eval_complexConj (p : ℂ[X]) (z : ℂ) :
    (Polynomial.complexConj p).eval (starRingEnd ℂ z) = starRingEnd ℂ (p.eval z) := by
  rw [Polynomial.complexConj_apply, Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- At a *real* point conjugation is conjugation of the value, the argument being fixed. -/
theorem Polynomial.eval_complexConj_ofReal (p : ℂ[X]) (a : ℝ) :
    (Polynomial.complexConj p).eval (a : ℂ) = starRingEnd ℂ (p.eval (a : ℂ)) := by
  have h := Polynomial.eval_complexConj p (a : ℂ)
  rwa [Complex.conj_ofReal] at h

/-- **The degree of a Hermitian sum of squares** `∑ pᵢ p̄ᵢ` over `ℂ[x]` is twice the largest
degree of its summands: the coefficient of `X ^ (2 d)` is `∑ ‖(pᵢ)_d‖²`, a sum of nonnegative
reals, so no cancellation at the top is possible. This is the Hermitian analogue of
`Polynomial.natDegree_sum_sq`, and it is what says that a nonzero Hermitian matrix over `ℂ[x]`
is not nilpotent (`HeltonVinnikov/HermitianDegree.lean`). -/
theorem Polynomial.natDegree_sum_mul_complexConj {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    (∑ i ∈ s, f i * Polynomial.complexConj (f i)).natDegree
      = 2 * s.sup fun i ↦ (f i).natDegree := by
  set d := s.sup fun i ↦ (f i).natDegree with hd
  have hle : ∀ i ∈ s, (f i).natDegree ≤ d := fun i hi ↦
    Finset.le_sup (f := fun i ↦ (f i).natDegree) hi
  refine le_antisymm (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_) ?_
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_complexConj]
    have := hle i hi
    lia
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · simp [h0]
  have hne : s.Nonempty := by
    rcases Finset.eq_empty_or_nonempty s with rfl | h
    · simp [hd] at hpos
    · exact h
  obtain ⟨k, hk, hkd⟩ := Finset.exists_mem_eq_sup s hne fun i ↦ (f i).natDegree
  have hcoeff : (∑ i ∈ s, f i * Polynomial.complexConj (f i)).coeff (2 * d)
      = ((∑ i ∈ s, Complex.normSq ((f i).coeff d) : ℝ) : ℂ) := by
    rw [Polynomial.finsetSum_coeff, ← Complex.ofRealHom_eq_coe, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Polynomial.coeff_mul_two_mul (hle i hi)
        (by rw [Polynomial.natDegree_complexConj]; exact hle i hi),
      Polynomial.coeff_complexConj, Complex.mul_conj, Complex.ofRealHom_eq_coe]
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [hcoeff, Ne, Complex.ofReal_eq_zero]
  refine ne_of_gt (Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _) ⟨k, hk, ?_⟩)
  have hdk : d = (f k).natDegree := hd.trans hkd
  have hfk : f k ≠ 0 := fun h ↦ by
    rw [hdk, h, Polynomial.natDegree_zero] at hpos
    exact hpos.false
  refine Complex.normSq_pos.2 ?_
  rw [hdk]
  exact mt Polynomial.leadingCoeff_eq_zero.1 hfk

/-- Coefficientwise conjugation of `ℂ(x)`. -/
noncomputable def RatFunc.complexConj : RatFunc ℂ ≃+* RatFunc ℂ :=
  IsFractionRing.ringEquivOfRingEquiv Polynomial.complexConj

@[simp] theorem RatFunc.complexConj_algebraMap (p : ℂ[X]) :
    RatFunc.complexConj (algebraMap ℂ[X] (RatFunc ℂ) p)
      = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.complexConj p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap Polynomial.complexConj p

theorem RatFunc.complexConj_involutive :
    Function.Involutive RatFunc.complexConj := fun z ↦ by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) z
  rw [map_div₀, map_div₀, RatFunc.complexConj_algebraMap, RatFunc.complexConj_algebraMap,
    RatFunc.complexConj_algebraMap, RatFunc.complexConj_algebraMap,
    Polynomial.complexConj_involutive p, Polynomial.complexConj_involutive q]

@[simp] theorem RatFunc.complexConj_algebraMap_ratFunc (z : RatFunc ℝ) :
    RatFunc.complexConj (algebraMap (RatFunc ℝ) (RatFunc ℂ) z)
      = algebraMap (RatFunc ℝ) (RatFunc ℂ) z := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := ℝ[X]) z
  rw [map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply ℝ[X] ℂ[X] (RatFunc ℂ),
    IsScalarTower.algebraMap_apply ℝ[X] ℂ[X] (RatFunc ℂ), RatFunc.complexConj_algebraMap,
    RatFunc.complexConj_algebraMap, Polynomial.complexConj_algebraMap,
    Polynomial.complexConj_algebraMap]

end Conjugation

section Decomposition

/-- Every complex polynomial is `a + i b` with `a` and `b` real. -/
theorem Polynomial.exists_map_add_mul_map_of_complex (p : ℂ[X]) :
    ∃ a b : ℝ[X], p = a.map (algebraMap ℝ ℂ) + C Complex.I * b.map (algebraMap ℝ ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a + c, b + d, by rw [Polynomial.map_add, Polynomial.map_add]; ring⟩
  | monomial n z =>
    refine ⟨C z.re * X ^ n, C z.im * X ^ n, ?_⟩
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    conv_lhs => rw [← Complex.re_add_im z]
    simp only [Polynomial.C_add, Polynomial.C_mul, Complex.coe_algebraMap]
    ring

/-- The real and imaginary parts of a complex polynomial are unique. -/
theorem Polynomial.eq_zero_of_map_add_mul_map_eq_zero {a b : ℝ[X]}
    (h : a.map (algebraMap ℝ ℂ) + C Complex.I * b.map (algebraMap ℝ ℂ) = 0) : a = 0 ∧ b = 0 := by
  have key : ∀ n, a.coeff n = 0 ∧ b.coeff n = 0 := fun n ↦ by
    have hn := congrArg (fun q ↦ Polynomial.coeff q n) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C_mul,
      Polynomial.coeff_zero] at hn
    simpa [Complex.ext_iff] using hn
  exact ⟨Polynomial.ext fun n ↦ by simpa using (key n).1,
    Polynomial.ext fun n ↦ by simpa using (key n).2⟩

/-- A complex polynomial fixed by coefficientwise conjugation has real coefficients. -/
theorem Polynomial.exists_map_of_conj_eq {p : ℂ[X]} (hp : p.map (starRingEnd ℂ) = p) :
    ∃ q : ℝ[X], q.map (algebraMap ℝ ℂ) = p :=
  Polynomial.lifts_iff_coeff_lifts p |>.2 fun n ↦ by
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1
      (by rw [← Polynomial.coeff_map, hp] : (starRingEnd ℂ) (p.coeff n) = p.coeff n)
    exact ⟨r, hr.symm⟩

theorem Polynomial.linearIndependent_one_C_I :
    LinearIndependent ℝ[X] ![(1 : ℂ[X]), C Complex.I] :=
  LinearIndependent.pair_iff.2 fun s t hst ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, Polynomial.algebraMap_real_complex,
      Polynomial.algebraMap_real_complex, mul_comm] at hst
    exact Polynomial.eq_zero_of_map_add_mul_map_eq_zero hst

/-- `1` and `i` are an `ℝ[x]`-basis of `ℂ[x]`. -/
noncomputable def Polynomial.basisComplex : Basis (Fin 2) ℝ[X] ℂ[X] :=
  Basis.mk Polynomial.linearIndependent_one_C_I fun p _ ↦ by
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    obtain ⟨a, b, rfl⟩ := Polynomial.exists_map_add_mul_map_of_complex p
    exact ⟨a, b, by
      rw [Algebra.smul_def, Algebra.smul_def, mul_one, Polynomial.algebraMap_real_complex,
        Polynomial.algebraMap_real_complex, mul_comm]⟩

instance : Module.Finite ℝ[X] ℂ[X] := .of_basis Polynomial.basisComplex
instance : Module.Free ℝ[X] ℂ[X] := .of_basis Polynomial.basisComplex

/-- `i`, as an element of `ℂ(x)`. -/
noncomputable def RatFunc.complexI : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C Complex.I)

theorem RatFunc.complexI_mul_self : RatFunc.complexI * RatFunc.complexI = -1 := by
  rw [RatFunc.complexI, ← map_mul, ← Polynomial.C_mul, Complex.I_mul_I, map_neg, map_one,
    map_neg, map_one]

theorem RatFunc.complexI_ne_zero : RatFunc.complexI ≠ 0 := fun h ↦ by
  have hm := RatFunc.complexI_mul_self
  rw [h, mul_zero, eq_comm, neg_eq_zero] at hm
  exact one_ne_zero hm

@[simp] theorem RatFunc.complexConj_complexI :
    RatFunc.complexConj RatFunc.complexI = -RatFunc.complexI := by
  rw [RatFunc.complexI, RatFunc.complexConj_algebraMap, Polynomial.complexConj_apply,
    Polynomial.map_C, ← map_neg, ← Polynomial.C_neg]
  norm_num

/-- **The conjugation of `ℂ(x)` is not the identity**: `i* = -i ≠ i`. Without this the
conjugate-linear statements below would degenerate into bilinear ones. -/
theorem RatFunc.complexConj_complexI_ne :
    RatFunc.complexConj RatFunc.complexI ≠ RatFunc.complexI := by
  rw [RatFunc.complexConj_complexI]
  intro hc
  refine RatFunc.complexI_ne_zero ?_
  have h2 : (2 : RatFunc ℂ) * RatFunc.complexI = 0 := by linear_combination -hc
  exact (mul_eq_zero.1 h2).resolve_left (by norm_num)

/-- `ℂ(x) = ℝ(x) + i ℝ(x)`: clear the denominator with its conjugate. -/
theorem RatFunc.exists_eq_add_complexI_mul (z : RatFunc ℂ) : ∃ a b : RatFunc ℝ,
    z = algebraMap (RatFunc ℝ) (RatFunc ℂ) a
      + RatFunc.complexI * algebraMap (RatFunc ℝ) (RatFunc ℂ) b := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) z
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hcq0 : Polynomial.complexConj q ≠ 0 := fun h ↦ hq0 (by
    have hi := Polynomial.complexConj_involutive q
    rw [h, map_zero] at hi
    exact hi.symm)
  obtain ⟨r, hr⟩ := Polynomial.exists_map_of_conj_eq (p := q * Polynomial.complexConj q) (by
    simp only [Polynomial.complexConj_apply, Polynomial.map_mul, Polynomial.map_map]
    rw [starRingEnd_comp_starRingEnd, Polynomial.map_id, mul_comm])
  obtain ⟨a, b, hab⟩ :=
    Polynomial.exists_map_add_mul_map_of_complex (p * Polynomial.complexConj q)
  refine ⟨algebraMap ℝ[X] (RatFunc ℝ) a / algebraMap ℝ[X] (RatFunc ℝ) r,
    algebraMap ℝ[X] (RatFunc ℝ) b / algebraMap ℝ[X] (RatFunc ℝ) r, ?_⟩
  have hcq : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.complexConj q) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).2 hcq0
  rw [show algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q
      = algebraMap ℂ[X] (RatFunc ℂ) (p * Polynomial.complexConj q)
        / algebraMap ℂ[X] (RatFunc ℂ) (q * Polynomial.complexConj q) by
    rw [map_mul, map_mul, mul_div_mul_right _ _ hcq], hab, ← hr]
  rw [map_add, map_mul, map_div₀, map_div₀,
    show (a.map (algebraMap ℝ ℂ)) = algebraMap ℝ[X] ℂ[X] a from rfl,
    show (b.map (algebraMap ℝ ℂ)) = algebraMap ℝ[X] ℂ[X] b from rfl,
    show (r.map (algebraMap ℝ ℂ)) = algebraMap ℝ[X] ℂ[X] r from rfl,
    ← IsScalarTower.algebraMap_apply ℝ[X] ℂ[X] (RatFunc ℂ),
    ← IsScalarTower.algebraMap_apply ℝ[X] ℂ[X] (RatFunc ℂ),
    ← IsScalarTower.algebraMap_apply ℝ[X] ℂ[X] (RatFunc ℂ),
    ← IsScalarTower.algebraMap_apply ℝ[X] (RatFunc ℝ) (RatFunc ℂ),
    ← IsScalarTower.algebraMap_apply ℝ[X] (RatFunc ℝ) (RatFunc ℂ),
    ← IsScalarTower.algebraMap_apply ℝ[X] (RatFunc ℝ) (RatFunc ℂ), add_div, mul_div_assoc,
    ← RatFunc.complexI]

theorem RatFunc.linearIndependent_one_complexI :
    LinearIndependent (RatFunc ℝ) ![(1 : RatFunc ℂ), RatFunc.complexI] := by
  refine LinearIndependent.pair_iff.2 fun s t hst ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
  have hconj := congrArg RatFunc.complexConj hst
  rw [map_add, map_mul, RatFunc.complexConj_algebraMap_ratFunc,
    RatFunc.complexConj_algebraMap_ratFunc, RatFunc.complexConj_complexI, map_zero] at hconj
  have ht : algebraMap (RatFunc ℝ) (RatFunc ℂ) t = 0 := by
    have h2 : (2 : RatFunc ℂ)
        * (RatFunc.complexI * algebraMap (RatFunc ℝ) (RatFunc ℂ) t) = 0 := by
      rw [← sub_eq_zero.2 (hst.trans hconj.symm)]; ring
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (by norm_num)
    · exact (mul_eq_zero.1 h).resolve_left RatFunc.complexI_ne_zero
  refine ⟨?_, (map_eq_zero_iff _ (algebraMap (RatFunc ℝ) (RatFunc ℂ)).injective).1 ht⟩
  rw [ht, zero_mul, add_zero] at hst
  exact (map_eq_zero_iff _ (algebraMap (RatFunc ℝ) (RatFunc ℂ)).injective).1 hst

/-- `1` and `i` are an `ℝ(x)`-basis of `ℂ(x)`. -/
noncomputable def RatFunc.basisComplex : Basis (Fin 2) (RatFunc ℝ) (RatFunc ℂ) :=
  Basis.mk RatFunc.linearIndependent_one_complexI fun z _ ↦ by
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair]
    obtain ⟨a, b, rfl⟩ := RatFunc.exists_eq_add_complexI_mul z
    exact ⟨a, b, by rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm]⟩

instance : FiniteDimensional (RatFunc ℝ) (RatFunc ℂ) := .of_basis RatFunc.basisComplex

/-- `[ℂ(x) : ℝ(x)] = 2`. -/
theorem RatFunc.finrank_complex : finrank (RatFunc ℝ) (RatFunc ℂ) = 2 := by
  rw [finrank_eq_card_basis RatFunc.basisComplex, Fintype.card_fin]

end Decomposition

section Unramified

/-- `ℝ(x)` is formally real. -/
theorem RatFunc.not_isSquare_neg_one : ¬ IsSquare (-1 : RatFunc ℝ) := by
  rintro ⟨c, hc⟩
  have h0 : (RatFunc.complexI - algebraMap (RatFunc ℝ) (RatFunc ℂ) c)
      * (RatFunc.complexI + algebraMap (RatFunc ℝ) (RatFunc ℂ) c) = 0 := by
    rw [show (RatFunc.complexI - algebraMap (RatFunc ℝ) (RatFunc ℂ) c)
        * (RatFunc.complexI + algebraMap (RatFunc ℝ) (RatFunc ℂ) c)
        = RatFunc.complexI * RatFunc.complexI
          - algebraMap (RatFunc ℝ) (RatFunc ℂ) (c * c) by rw [map_mul]; ring,
      RatFunc.complexI_mul_self, ← hc, map_neg, map_one, sub_neg_eq_add, neg_add_cancel]
  have key : ∀ s : RatFunc ℝ, RatFunc.complexI = algebraMap (RatFunc ℝ) (RatFunc ℂ) s → False :=
    fun s hs ↦ one_ne_zero (neg_eq_zero.1
      (LinearIndependent.pair_iff.1 RatFunc.linearIndependent_one_complexI s (-1) (by
        rw [Algebra.smul_def, Algebra.smul_def, mul_one, ← hs, map_neg, map_one, neg_one_mul,
          add_neg_cancel])).2)
  rcases mul_eq_zero.1 h0 with h | h
  · exact key c (by linear_combination h)
  · exact key (-c) (by rw [map_neg]; linear_combination h)

/-- `X² + 1` is irreducible over `ℝ(x)`. -/
theorem RatFunc.irreducible_X_sq_add_one :
    Irreducible (Polynomial.X ^ 2 + 1 : (RatFunc ℝ)[X]) := by
  have hirr := X_pow_sub_C_irreducible_of_prime (K := RatFunc ℝ) Nat.prime_two
    (a := -1) fun b hb ↦ RatFunc.not_isSquare_neg_one ⟨b, by rw [← hb]; ring⟩
  rwa [map_neg, map_one, sub_neg_eq_add] at hirr

theorem RatFunc.adjoin_complexI_eq_top :
    Algebra.adjoin (RatFunc ℝ) {RatFunc.complexI} = ⊤ := by
  refine Algebra.eq_top_iff.2 fun z ↦ ?_
  obtain ⟨a, b, rfl⟩ := RatFunc.exists_eq_add_complexI_mul z
  exact add_mem (Subalgebra.algebraMap_mem _ a)
    (mul_mem (Algebra.subset_adjoin rfl) (Subalgebra.algebraMap_mem _ b))

theorem Polynomial.minpoly_C_I : minpoly ℝ[X] (C Complex.I : ℂ[X]) = X ^ 2 + 1 := by
  have hs : IsIntegral ℝ[X] (C Complex.I : ℂ[X]) := Algebra.IsIntegral.isIntegral _
  have h := minpoly.isIntegrallyClosed_eq_field_fractions (R := ℝ[X]) (RatFunc ℝ) (RatFunc ℂ) hs
  have hmin : minpoly (RatFunc ℝ) RatFunc.complexI = X ^ 2 + 1 :=
    (minpoly.eq_of_irreducible_of_monic RatFunc.irreducible_X_sq_add_one
      (by rw [map_add, map_pow, Polynomial.aeval_one, Polynomial.aeval_X, pow_two,
        RatFunc.complexI_mul_self]; ring)
      (monic_X_pow_add_C 1 two_ne_zero)).symm
  rw [show algebraMap ℂ[X] (RatFunc ℂ) (C Complex.I) = RatFunc.complexI from rfl, hmin] at h
  refine Polynomial.map_injective (algebraMap ℝ[X] (RatFunc ℝ))
    (IsFractionRing.injective ℝ[X] (RatFunc ℝ)) ?_
  rw [← h]
  simp

/-- **`ℂ[x] | ℝ[x]` is everywhere unramified**: the derivative of `X² + 1` at `i` is `2i`, a
unit of `ℂ[x]`. -/
theorem Polynomial.differentIdeal_real_complex_eq_top : differentIdeal ℝ[X] ℂ[X] = ⊤ := by
  refine differentIdeal_eq_top_of_isUnit_aeval_derivative ℝ[X] (RatFunc ℝ) (L := RatFunc ℂ)
    (C Complex.I) ?_ ?_
  · rw [show algebraMap ℂ[X] (RatFunc ℂ) (C Complex.I) = RatFunc.complexI from rfl]
    exact RatFunc.adjoin_complexI_eq_top
  · rw [Polynomial.minpoly_C_I, Polynomial.aeval_derivative_X_pow_add_one,
      show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
    have h2 : IsUnit (2 : ℂ[X]) := by
      rw [show (2 : ℂ[X]) = C 2 from (map_ofNat C 2).symm]
      exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 two_ne_zero)
    exact h2.mul (Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 Complex.I_ne_zero))

end Unramified
