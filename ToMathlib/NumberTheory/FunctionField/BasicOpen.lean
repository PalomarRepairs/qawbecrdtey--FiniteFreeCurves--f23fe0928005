module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import ToMathlib.NumberTheory.FunctionField.Holomorphy
public import ToMathlib.NumberTheory.FunctionField.SectionRing
public import ToMathlib.RingTheory.Kaehler.DedekindDomain
public import ToMathlib.RingTheory.KrullDimension.Zero

@[expose] public section

/-!
# The basic open charts of the curve of a divisor

Destined for a new file `Mathlib/NumberTheory/FunctionField/BasicOpen.lean`, above
`Mathlib/NumberTheory/FunctionField/Holomorphy.lean`, `.../SectionRing.lean` and
`Mathlib/RingTheory/Kaehler/DedekindDomain.lean`. Being a new file it costs no import of an
existing one.

For a divisor `A` and a section `s ∈ L(A)`, the chart `D₊(s)` of the curve `Proj R(A)` is where
the homogeneous element `s X` of degree one does not vanish. Its coordinate ring is Mathlib's
`HomogeneousLocalization.Away (sectionGrading k A) (s X)`, the degree-zero fractions `a / (s X)ʲ`,
and this file identifies it with a ring of functions.

* `FunctionField.regularAway k A s`: **the functions regular wherever the section `s` does not
  vanish**, that is, at every place `p` with `ord_p s + A p = 0`; a holomorphy ring
  (`FunctionField.holomorphyRing`), which makes it a subalgebra with no work.
* `FunctionField.mem_regularAway_iff_exists`: for `s` a nonzero section of `A`, its elements are
  the ratios `a / sʲ` with `a ∈ L(jA)` — the degree-zero part of the section ring localized at
  `s`.
* `FunctionField.isDedekindDomain_regularAway`, `isFractionRing_regularAway`,
  `finiteType_regularAway`, `not_isField_regularAway`, `ringKrullDim_regularAway`: as soon as
  `deg A > 0` it is a Dedekind domain of finite type over `k` and of dimension one, not a field,
  with fraction field `F` — the section `s` has
  zeros, and a holomorphy ring with finite nonempty complement is a chart
  (`FunctionField.exists_holomorphyRing_compl_eq_chart`). These need no hypothesis on `s`.
* `FunctionField.regularAway_le_toSubalgebra_iff` and `heightOneSpectrumRegularAwayEquiv`: its
  points are the places at which `s` does not vanish.
* `FunctionField.projective_kaehler_regularAway` and
  `FunctionField.free_kaehler_localization_regularAway`: **its Kähler differentials are
  projective, free of rank one at every point** — the chart is a smooth affine curve.
* `FunctionField.awayEquivRegularAway`: **`D₊(s) = Spec (regularAway k A s)`**, the isomorphism
  `a / (s X)ʲ ↦ a / sʲ` from Mathlib's homogeneous localization, for `s ≠ 0`; with
  `FunctionField.awayEquivRegularAway_algebraMap`, its compatibility with the constants.

The hypothesis `s ≠ 0` matters only for the last item and for the ratio form — the Kähler
statements, like the Dedekind ones, need only `deg A > 0`: for `s = 0` the set of places where
"`s` does not vanish" is `{p | A p = 0}`, whose ring of functions is still a smooth affine curve
but has nothing to do with the chart `D₊(0) = ∅`.
-/

open Polynomial

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

variable (k) in
/-- **The coordinate ring of the chart `D₊(s)`**: the functions regular at every place where the
section `s` of `A` does not vanish, that is, where `ord_p s + A p = 0`. -/
def regularAway (A : Divisor k F) (s : F) : Subalgebra k F :=
  holomorphyRing k {p | p.ord s + A p = 0}

theorem mem_regularAway {A : Divisor k F} {s z : F} :
    z ∈ regularAway k A s ↔ ∀ p : Place k F, p.ord s + A p = 0 → z ∈ p :=
  Iff.rfl

/-- The places where the section `s` does not vanish form the complement of the finite support of
`div s + A`. -/
theorem setOf_ord_add_eq_zero (A : Divisor k F) (s : F) :
    {p : Place k F | p.ord s + A p = 0} = ((divisor k s + A).support : Set (Place k F))ᶜ := by
  ext p
  simp [divisor_apply]

theorem regularAway_eq_holomorphyRing (A : Divisor k F) (s : F) :
    regularAway k A s = holomorphyRing k ((divisor k s + A).support : Set (Place k F))ᶜ := by
  rw [regularAway, setOf_ord_add_eq_zero]

/-- **The chart ring in ratio form**: for a nonzero section `s` of `A`, the functions regular
wherever `s` does not vanish are the ratios `a / sʲ` of a section of `jA` by a power of `s`. -/
theorem mem_regularAway_iff_exists {A : Divisor k F} {s : F} (hs : s ∈ riemannRochSpace k A)
    (hs0 : s ≠ 0) {z : F} :
    z ∈ regularAway k A s ↔ ∃ j : ℕ, ∃ a ∈ riemannRochSpace k (j • A), z = a / s ^ j := by
  have hsA := (mem_riemannRochSpace_iff_of_ne_zero hs0).1 hs
  constructor
  · intro hz
    rcases eq_or_ne z 0 with rfl | hz0
    · exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
    -- a power of `s` large enough to cancel every pole of `z`
    set j : ℕ := (divisor k z).support.sup fun p ↦ (-p.ord z).toNat
    refine ⟨j, z * s ^ j, (mem_riemannRochSpace_iff_of_ne_zero
      (mul_ne_zero hz0 (pow_ne_zero _ hs0))).2 fun p ↦ ?_, (mul_div_cancel_right₀ _
        (pow_ne_zero _ hs0)).symm⟩
    rw [p.ord_mul hz0 (pow_ne_zero _ hs0), p.ord_pow, Finsupp.smul_apply, nsmul_eq_mul]
    have hsp := hsA p
    rcases eq_or_ne (p.ord s + A p) 0 with hp | hp
    · have := (p.ord_nonneg_iff).2 (hz p hp)
      have hj : (j : ℤ) * p.ord s + j * A p = 0 := by rw [← mul_add, hp, mul_zero]
      lia
    · rcases le_or_gt 0 (p.ord z) with hzp | hzp
      · have : 0 ≤ (j : ℤ) * (p.ord s + A p) := mul_nonneg (Nat.cast_nonneg _) hsp
        rw [mul_add] at this
        lia
      · have hmem : p ∈ (divisor k z).support := by
          rw [Finsupp.mem_support_iff, divisor_apply]; lia
        have hle : (-p.ord z).toNat ≤ j := Finset.le_sup (f := fun p ↦ (-p.ord z).toNat) hmem
        have h1 : (j : ℤ) ≤ j * (p.ord s + A p) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (by lia)
        rw [mul_add] at h1
        lia
  · rintro ⟨j, a, ha, rfl⟩ p hp
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    rw [← p.ord_nonneg_iff, div_eq_mul_inv, p.ord_mul ha0 (inv_ne_zero (pow_ne_zero _ hs0)),
      p.ord_inv, p.ord_pow]
    have := (mem_riemannRochSpace_iff_of_ne_zero ha0).1 ha p
    rw [Finsupp.smul_apply, nsmul_eq_mul] at this
    have hs' : p.ord s = -A p := by have hp' : p.ord s + A p = 0 := hp; lia
    rw [hs']
    lia

/-! ### The chart `D₊(s)` of `Proj R(A)` -/

section Away

variable (k) in
/-- Evaluation of the section ring at `X = 1`: the homogeneous element `c Xᵐ` goes to `c`. On the
fractions of degree zero it identifies `D₊(s)` with a ring of functions. -/
noncomputable def sectionEval (A : Divisor k F) : ↥(sectionAlgebra k A) →+* F :=
  (Polynomial.evalRingHom 1).comp (sectionAlgebra k A).val.toRingHom

@[simp]
theorem sectionEval_sectionMonomial {A : Divisor k F} {m : ℕ} {c : F}
    (hc : c ∈ riemannRochSpace k (m • A)) : sectionEval k A (sectionMonomial k A m hc) = c := by
  simp [sectionEval]

variable {A : Divisor k F} {s : F}

/-- The fraction `a / (s X)ʲ` of the chart `D₊(s)`, read as the function `a(1) / sʲ`. -/
noncomputable def awayToField (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) :
    HomogeneousLocalization.Away (sectionGrading k A)
        (sectionMonomial k A 1 ((riemannRochSpace_one_smul A).ge hs)) →+* F :=
  (Localization.awayLift (sectionEval k A) (sectionMonomial k A 1
    ((riemannRochSpace_one_smul A).ge hs))
    (by rw [sectionEval_sectionMonomial]; exact hs0.isUnit)).comp (algebraMap _ _)

theorem awayToField_mk (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) (n : ℕ)
    (a : ↥(sectionAlgebra k A)) (ha : a ∈ sectionGrading k A (n • 1)) :
    awayToField hs hs0 (HomogeneousLocalization.Away.mk _
      (sectionMonomial_mem_sectionGrading ((riemannRochSpace_one_smul A).ge hs)) n a ha) =
      sectionEval k A a / s ^ n := by
  have hv : sectionEval k A (sectionMonomial k A 1 ((riemannRochSpace_one_smul A).ge hs)) * s⁻¹
      = 1 := by
    rw [sectionEval_sectionMonomial, mul_inv_cancel₀ hs0]
  simp only [awayToField, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  rw [Localization.awayLift_mk _ _ _ _ hv, div_eq_mul_inv, inv_pow]

/-- A homogeneous element of degree `n` evaluates to its `n`-th coefficient, a section of
`nA`. -/
private theorem sectionEval_eq_coeff {n : ℕ} {a : ↥(sectionAlgebra k A)}
    (ha : a ∈ sectionGrading k A n) :
    sectionEval k A a = (a : F[X]).coeff n := by
  conv_lhs => rw [eq_sectionMonomial_of_mem ha]
  rw [sectionEval_sectionMonomial]

theorem awayToField_mem (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0)
    (z : HomogeneousLocalization.Away (sectionGrading k A)
      (sectionMonomial k A 1 ((riemannRochSpace_one_smul A).ge hs))) :
    awayToField hs hs0 z ∈ regularAway k A s := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _
    (sectionMonomial_mem_sectionGrading ((riemannRochSpace_one_smul A).ge hs)) z
  have ha' : a ∈ sectionGrading k A n := by simpa using ha
  rw [awayToField_mk, sectionEval_eq_coeff ha', mem_regularAway_iff_exists hs hs0]
  exact ⟨n, _, coeff_mem_riemannRochSpace a.2 n, rfl⟩

theorem awayToField_injective (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) :
    Function.Injective (awayToField hs hs0) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _
    (sectionMonomial_mem_sectionGrading ((riemannRochSpace_one_smul A).ge hs)) z
  have ha' : a ∈ sectionGrading k A n := by simpa using ha
  rw [awayToField_mk, sectionEval_eq_coeff ha', div_eq_zero_iff,
    or_iff_left (pow_ne_zero _ hs0)] at hz
  have ha0 : a = 0 := by
    rw [eq_sectionMonomial_of_mem ha', sectionMonomial_eq_zero_iff]
    exact hz
  subst ha0
  exact HomogeneousLocalization.mk_eq_zero_of_num _ rfl

theorem awayToField_surjective (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0)
    (z : regularAway k A s) : ∃ w, awayToField hs hs0 w = z := by
  obtain ⟨j, a, ha, hz⟩ := (mem_regularAway_iff_exists hs hs0).1 z.2
  have ha' : sectionMonomial k A j ha ∈ sectionGrading k A (j • 1) := by
    simpa using sectionMonomial_mem_sectionGrading ha
  exact ⟨_, by rw [awayToField_mk hs hs0 j _ ha', sectionEval_sectionMonomial, hz]⟩

/-- **The chart `D₊(s)` of the curve is `Spec` of the functions regular wherever `s` does not
vanish**: for a nonzero section `s` of `A`, the degree-zero fractions `a / (s X)ʲ` of the section
ring are the functions `a / sʲ`, and these are exactly `regularAway k A s`. -/
noncomputable def awayEquivRegularAway (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) :
    HomogeneousLocalization.Away (sectionGrading k A)
        (sectionMonomial k A 1 ((riemannRochSpace_one_smul A).ge hs)) ≃+* regularAway k A s :=
  RingEquiv.ofBijective ((awayToField hs hs0).codRestrict (regularAway k A s)
      (awayToField_mem hs hs0))
    ⟨fun _ _ h ↦ awayToField_injective hs hs0 (congrArg Subtype.val h),
      fun z ↦ (awayToField_surjective hs hs0 z).imp fun _ h ↦ Subtype.ext h⟩

@[simp]
theorem coe_awayEquivRegularAway (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) (z) :
    (awayEquivRegularAway hs hs0 z : F) = awayToField hs hs0 z :=
  rfl

/-- **The identification `D₊(s) = Spec (regularAway k A s)` is one over `k`**: the constants of the
section ring, `R(A)₀ = k`, go to the constants of `F`. -/
theorem awayEquivRegularAway_algebraMap (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) (c : k) :
    awayEquivRegularAway hs hs0
      (algebraMap ↥(sectionGrading k A 0) _ (algebraMap k ↥(sectionGrading k A 0) c)) =
      algebraMap k (regularAway k A s) c := by
  refine Subtype.ext ?_
  rw [coe_awayEquivRegularAway, HomogeneousLocalization.algebraMap_eq]
  have hval : (HomogeneousLocalization.fromZeroRingHom (sectionGrading k A)
      (Submonoid.powers (sectionMonomial k A 1 ((riemannRochSpace_one_smul A).ge hs)))
      (algebraMap k ↥(sectionGrading k A 0) c)).val =
      algebraMap ↥(sectionAlgebra k A) _ (algebraMap k ↥(sectionGrading k A 0) c : _) :=
    -- `fromZeroRingHom` is `x ↦ x / 1` on the nose
    Localization.mk_one_eq_algebraMap _
  rw [awayToField, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, hval]
  simp [sectionEval]

end Away

variable [CharZero k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- A divisor of positive degree has a zero as a section `s`, for every `s`: `div s + A` has the
degree of `A`, a principal divisor having degree zero. -/
theorem support_divisor_add_nonempty {A : Divisor k F} (hA : 0 < Divisor.deg A) (s : F) :
    (divisor k s + A).support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  intro h
  have := congrArg Divisor.deg h
  rw [map_add, deg_divisor, zero_add, map_zero] at this
  lia

variable {A : Divisor k F} (hA : 0 < Divisor.deg A) (s : F)
include hA

/-- The chart ring of a divisor of positive degree is a Dedekind domain. -/
theorem isDedekindDomain_regularAway : IsDedekindDomain (regularAway k A s) := by
  rw [regularAway_eq_holomorphyRing]
  exact isDedekindDomain_holomorphyRing_compl (support_divisor_add_nonempty hA s)

/-- The chart ring of a divisor of positive degree has fraction field `F`. -/
theorem isFractionRing_regularAway : IsFractionRing (regularAway k A s) F := by
  rw [regularAway_eq_holomorphyRing]
  exact isFractionRing_holomorphyRing_compl (support_divisor_add_nonempty hA s)

/-- The chart ring of a divisor of positive degree is a finitely generated `k`-algebra. -/
theorem finiteType_regularAway : Algebra.FiniteType k (regularAway k A s) := by
  rw [regularAway_eq_holomorphyRing]
  exact finiteType_holomorphyRing_compl (support_divisor_add_nonempty hA s)

/-- The chart ring of a divisor of positive degree is not a field. -/
theorem not_isField_regularAway : ¬ IsField (regularAway k A s) := by
  rw [regularAway_eq_holomorphyRing]
  exact not_isField_holomorphyRing_compl (support_divisor_add_nonempty hA s)

/-- The chart ring of a divisor of positive degree has dimension one: it is the coordinate ring
of an affine curve. -/
theorem ringKrullDim_regularAway : ringKrullDim (regularAway k A s) = 1 :=
  have := isDedekindDomain_regularAway hA s
  Ring.KrullDimLE.ringKrullDim_eq_one (not_isField_regularAway hA s)

omit hA in
/-- **The points of the chart are the places where `s` does not vanish.** -/
theorem regularAway_le_toSubalgebra_iff {p : Place k F} :
    regularAway k A s ≤ p.toSubalgebra ↔ p.ord s + A p = 0 := by
  rw [regularAway_eq_holomorphyRing, holomorphyRing_compl_le_toSubalgebra_iff,
    Finsupp.mem_support_iff, not_not, Finsupp.add_apply, divisor_apply]

/-- The height-one primes of the chart ring are the places where the section `s` does not
vanish. -/
noncomputable def heightOneSpectrumRegularAwayEquiv :
    IsDedekindDomain.HeightOneSpectrum (regularAway k A s) ≃
      {p : Place k F // p.ord s + A p = 0} :=
  have := isDedekindDomain_regularAway hA s
  have := isFractionRing_regularAway hA s
  Place.equivHeightOneSpectrum.trans
    (Equiv.subtypeEquivRight fun _ ↦ regularAway_le_toSubalgebra_iff s)

/-- **The chart is a smooth affine curve**: the Kähler differentials of its coordinate ring are a
projective module. -/
theorem projective_kaehler_regularAway :
    Module.Projective (regularAway k A s) Ω[regularAway k A s⁄k] :=
  have := isDedekindDomain_regularAway hA s
  have := finiteType_regularAway hA s
  KaehlerDifferential.projective_of_isDedekindDomain k _ (not_isField_regularAway hA s)

/-- The Kähler differentials of the chart ring are free of rank one at every point. -/
theorem free_kaehler_localization_regularAway (m : Ideal (regularAway k A s)) [m.IsMaximal] :
    Module.Free (Localization.AtPrime m) Ω[Localization.AtPrime m⁄k] ∧
      Module.finrank (Localization.AtPrime m) Ω[Localization.AtPrime m⁄k] = 1 :=
  have := isDedekindDomain_regularAway hA s
  have := finiteType_regularAway hA s
  ⟨KaehlerDifferential.free_localization_of_isDedekindDomain k _ (not_isField_regularAway hA s) m,
    KaehlerDifferential.finrank_localization_of_isDedekindDomain k _
      (not_isField_regularAway hA s) m⟩

end FunctionField
