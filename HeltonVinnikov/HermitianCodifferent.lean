module

public import HeltonVinnikov.ComplexCodifferent

@[expose] public section

/-!
# The Hermitian trace form, and Bender's lemma for it

The Hermitian counterpart of `HeltonVinnikov/Codifferent.lean`. For `f ∈ ℝ[x][t]` monic,
irreducible over `ℝ(x)` and real rooted, `HeltonVinnikov/HermitianSquare.lean` produces a
nonzero fractional ideal `I` of `B[i]` with `I* I = Δ·B[i]`, and
`HeltonVinnikov/ComplexCodifferent.lean` identifies `Δ·B[i]` with the codifferent of
`B[i] | ℂ[x]`. What is proved here is that the *Hermitian* trace form

  `h(a, b) = Tr_{L(i)|ℂ(x)}(a* b)`

then takes its values in `ℂ[x]` on `I` and is unimodular there — the input of a Hermitian
Harder–Djoković theorem, exactly as `bijective_scaledTraceForm` is the input of the real one.

* `conjField_complexEmbedding`, `conjField_algebraMap_complexPolynomial`,
  `conjField_algebraMap_ratFuncComplex`: the conjugation `i ↦ -i` of `L(i)` restricts to
  coefficientwise conjugation of `ℂ`, of `ℂ[x]` and of `ℂ(x)`; and `complexConj_trace`: the
  trace of `L(i) | ℂ(x)` commutes with it.
* `dual_eq_conjIdeal`: **`I` is its own Hermitian dual** — the trace dual of `I` is `I*`. This
  is Bender's lemma in fractional ideals, and it is one line of ideal arithmetic
  (`FractionalIdeal.dual_eq_iff_mul_eq_dual_one` in `ToMathlib/`).
* `hermTraceForm`, `algebraMap_hermTraceForm`: the form, with values in `ℂ[x]`, characterized by
  its image in `ℂ(x)`. `complexConj_hermTraceForm` says it is Hermitian,
  `hermTraceForm_smul_left` and `hermTraceForm_smul_right` that it is conjugate-linear in the
  first argument and `ℂ[x]`-linear in the second, and `hermTraceForm_smul_conj_eq` that
  multiplication by a point of `B[i]` fixed by the conjugation — an element of `B`, and in
  particular `t̄` — is self-adjoint for it.
* `bijective_hermTraceFormToDual`: **the form is unimodular on `I`.** It factors as conjugation,
  which carries `I` bijectively onto its trace dual, followed by the perfect pairing of a
  lattice with its dual (`LinearMap.BilinForm.dualSubmoduleToDual_bijective` in `ToMathlib/`).
* `finrank_complexLattice`: `I` is a free `ℂ[x]`-module of rank `deg_t f` — with
  `Module.Free ℂ[X] (complexLattice I)` and `Module.Finite ℂ[X] (complexLattice I)` as instances,
  the shape a Harder–Djoković theorem asks for.

Nothing here is conditional: `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.

Instance search through the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` costs several
seconds per query, so every declaration here raises the heartbeat limits, and the fractional
ideal `I` is a binder of each statement rather than a section variable — as a section variable
its type is re-elaborated often enough to dominate the build.
-/

namespace HeltonVinnikov

open Polynomial Module FractionalIdeal IsDedekindDomain
open scoped nonZeroDivisors

variable (f : ℝ[X][X]) [Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]
  [Fact (Irreducible (X ^ 2 + 1 : (CurveField f)[X]))]

section Conjugation

/-- Conjugation of `L(i)` restricts to conjugation of `ℂ`. -/
theorem conjField_complexEmbedding (z : ℂ) :
    conjField f (complexEmbedding f z) = complexEmbedding f (starRingEnd ℂ z) := by
  have h : ((conjField f).restrictScalars ℝ).toAlgHom.comp (complexEmbedding f)
      = (complexEmbedding f).comp Complex.conjAe.toAlgHom :=
    Complex.algHom_ext (by simp [complexEmbedding])
  exact DFunLike.congr_fun h z

@[simp] theorem conjField_algebraMap_curveField (a : CurveField f) :
    conjField f (algebraMap (CurveField f) (ComplexCurveField f) a)
      = algebraMap (CurveField f) (ComplexCurveField f) a :=
  (conjField f).commutes a

theorem conjField_algebraMap_realPolynomial (p : ℝ[X]) :
    conjField f (algebraMap ℝ[X] (ComplexCurveField f) p)
      = algebraMap ℝ[X] (ComplexCurveField f) p := by
  rw [IsScalarTower.algebraMap_apply ℝ[X] (CurveField f) (ComplexCurveField f),
    conjField_algebraMap_curveField]

/-- Conjugation of `L(i)` restricts to coefficientwise conjugation of `ℂ[x]`. -/
theorem conjField_algebraMap_complexPolynomial (p : ℂ[X]) :
    conjField f (algebraMap ℂ[X] (ComplexCurveField f) p)
      = algebraMap ℂ[X] (ComplexCurveField f) (Polynomial.complexConj p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, ← map_add, ← map_add]
  | monomial n z =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.complexConj_apply, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, map_mul, map_pow, map_pow,
      map_mul, map_pow,
      show algebraMap ℂ[X] (ComplexCurveField f) (C z) = complexEmbedding f z from
        Polynomial.eval₂_C _ _,
      show algebraMap ℂ[X] (ComplexCurveField f) (C ((starRingEnd ℂ) z))
        = complexEmbedding f ((starRingEnd ℂ) z) from Polynomial.eval₂_C _ _,
      show algebraMap ℂ[X] (ComplexCurveField f) X = algebraMap ℝ[X] (ComplexCurveField f) X from
        Polynomial.eval₂_X _ _,
      conjField_complexEmbedding, conjField_algebraMap_realPolynomial]

/-- Conjugation of `L(i)` restricts to coefficientwise conjugation of `ℂ(x)`. -/
theorem conjField_algebraMap_ratFuncComplex (z : RatFunc ℂ) :
    conjField f (algebraMap (RatFunc ℂ) (ComplexCurveField f) z)
      = algebraMap (RatFunc ℂ) (ComplexCurveField f) (RatFunc.complexConj z) := by
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := ℂ[X]) z
  rw [map_div₀, map_div₀, map_div₀,
    ← IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) (ComplexCurveField f),
    ← IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) (ComplexCurveField f),
    conjField_algebraMap_complexPolynomial, conjField_algebraMap_complexPolynomial,
    RatFunc.complexConj_algebraMap, RatFunc.complexConj_algebraMap,
    map_div₀, ← IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) (ComplexCurveField f),
    ← IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) (ComplexCurveField f)]

/-- The trace of `L(i) | ℂ(x)` commutes with conjugation. -/
theorem complexConj_trace (z : ComplexCurveField f) :
    RatFunc.complexConj (Algebra.trace (RatFunc ℂ) (ComplexCurveField f) z)
      = Algebra.trace (RatFunc ℂ) (ComplexCurveField f) (conjField f z) := by
  have h := Algebra.trace_eq_of_equiv_equiv (A₁ := RatFunc ℂ) (B₁ := ComplexCurveField f)
    RatFunc.complexConj (conjField f).toRingEquiv
    (RingHom.ext fun w ↦ (conjField_algebraMap_ratFuncComplex f w).symm) z
  rw [h, RingEquiv.apply_symm_apply]
  rfl

/-- The conjugation of `L(i)` that `conj` induces on the fraction field is `conjField`. -/
theorem isFractionRing_ringEquivOfRingEquiv_conj (z : ComplexCurveField f) :
    IsFractionRing.ringEquivOfRingEquiv (conj f) z = conjField f z := by
  obtain ⟨b, c, _, rfl⟩ := IsFractionRing.div_surjective (A := ComplexNormalization f) z
  rw [map_div₀, map_div₀, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact congrArg₂ (· / ·) (coe_conj f b) (coe_conj f c)

end Conjugation

section HermitianForm

variable {f}

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- A fractional ideal of `B[i]`, seen as a `ℂ[x]`-lattice in `L(i)`. -/
noncomputable abbrev complexLattice
    (I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)) :
    Submodule ℂ[X] (ComplexCurveField f) :=
  (I : Submodule (ComplexNormalization f) (ComplexCurveField f)).restrictScalars ℂ[X]

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
instance (I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)) :
    Module.Finite ℂ[X] (complexLattice I) :=
  FractionalIdeal.module_finite ℂ[X] I

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
instance (I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)) :
    Module.Free ℂ[X] (complexLattice I) :=
  FractionalIdeal.module_free ℂ[X] I

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
theorem ne_zero_of_conj_mul_eq
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) : I ≠ 0 := by
  rintro rfl
  exact complexCodifferent_ne_zero f (by rw [← h, mul_zero])

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- **`I` is its own Hermitian dual**: the trace dual of `I` is `I*`. -/
theorem dual_eq_conjIdeal
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) :
    dual ℂ[X] (RatFunc ℂ) I = conjIdeal f I :=
  (dual_eq_iff_mul_eq_dual_one ℂ[X] (RatFunc ℂ) (ne_zero_of_conj_mul_eq h)).2
    (h.trans (complexCodifferent_eq_dual f))

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- The trace dual of the `ℂ[x]`-lattice `I` consists of the conjugates of the elements
of `I`. -/
theorem mem_dualSubmodule_iff
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f)
    {z : ComplexCurveField f} :
    z ∈ (Algebra.traceForm (RatFunc ℂ) (ComplexCurveField f)).dualSubmodule (complexLattice I)
      ↔ z ∈ conjIdeal f I := by
  rw [← dual_eq_conjIdeal h, mem_dual (ne_zero_of_conj_mul_eq h)]
  exact ⟨fun H y hy ↦ Submodule.mem_one.1 (H y hy), fun H y hy ↦ Submodule.mem_one.2 (H y hy)⟩

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
theorem conjField_mem_dualSubmodule
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f)
    (a : complexLattice I) :
    conjField f (a : ComplexCurveField f) ∈
      (Algebra.traceForm (RatFunc ℂ) (ComplexCurveField f)).dualSubmodule (complexLattice I) :=
  (mem_dualSubmodule_iff h).2 (mem_ringEquivOfRingEquiv _ _ |>.2
    ⟨a, a.2, isFractionRing_ringEquivOfRingEquiv_conj f a⟩)

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- Conjugation carries `I` bijectively onto its trace dual. -/
noncomputable def conjToDualSubmodule
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) (a : complexLattice I) :
    ((Algebra.traceForm (RatFunc ℂ) (ComplexCurveField f)).dualSubmodule (complexLattice I)) :=
  ⟨conjField f (a : ComplexCurveField f), conjField_mem_dualSubmodule h a⟩

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
theorem bijective_conjToDualSubmodule
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) :
    Function.Bijective (conjToDualSubmodule h) := by
  constructor
  · exact fun a a' haa ↦ Subtype.ext ((conjField f).injective (congrArg Subtype.val haa))
  · rintro ⟨z, hz⟩
    obtain ⟨y, hy, hyz⟩ := mem_ringEquivOfRingEquiv _ _ |>.1 ((mem_dualSubmodule_iff h).1 hz)
    exact ⟨⟨y, hy⟩,
      Subtype.ext ((isFractionRing_ringEquivOfRingEquiv_conj f y).symm.trans hyz)⟩

/-- **Hanselka's Hermitian trace form** `(a, b) ↦ Tr_{L(i)|ℂ(x)}(a* b)` on `I`, as the map
to the `ℂ[x]`-dual of `I` that its second argument defines. -/
noncomputable def hermTraceFormToDual
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f)
    (a : complexLattice I) : Module.Dual ℂ[X] (complexLattice I) :=
  (Algebra.traceForm (RatFunc ℂ) (ComplexCurveField f)).dualSubmoduleToDual (complexLattice I)
    (conjToDualSubmodule h a)

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- The Hermitian trace form `(a, b) ↦ Tr_{L(i)|ℂ(x)}(a* b)` on `I`, with values in `ℂ[x]`.
It is additive in each argument, `ℂ[x]`-linear in the second (`map_smul` on the dual) and
conjugate-linear in the first (`hermTraceForm_smul_left`). -/
noncomputable abbrev hermTraceForm
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f)
    (a b : complexLattice I) : ℂ[X] := hermTraceFormToDual h a b

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- The defining equation: read in `ℂ(x)`, the Hermitian trace form is `Tr(a* b)`. -/
theorem algebraMap_hermTraceForm
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f)
    (a b : complexLattice I) :
    algebraMap ℂ[X] (RatFunc ℂ) (hermTraceForm h a b)
      = Algebra.trace (RatFunc ℂ) (ComplexCurveField f)
        (conjField f (a : ComplexCurveField f) * b) := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.dualSubmoduleParing_spec _ _ _

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- **The form is Hermitian**: conjugating it swaps its arguments. -/
theorem complexConj_hermTraceForm
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f)
    (a b : complexLattice I) :
    Polynomial.complexConj (hermTraceForm h a b) = hermTraceForm h b a := by
  refine IsFractionRing.injective ℂ[X] (RatFunc ℂ) ?_
  rw [← RatFunc.complexConj_algebraMap, algebraMap_hermTraceForm, algebraMap_hermTraceForm,
    complexConj_trace, map_mul, conjField_involutive f, mul_comm]

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- The form is conjugate-linear in its first argument. -/
theorem hermTraceForm_smul_left
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) (c : ℂ[X])
    (a b : complexLattice I) :
    hermTraceForm h (c • a) b = Polynomial.complexConj c * hermTraceForm h a b := by
  refine IsFractionRing.injective ℂ[X] (RatFunc ℂ) ?_
  have hconj : conjField f ((c • a : complexLattice I) : ComplexCurveField f)
      * (b : ComplexCurveField f)
      = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.complexConj c) •
        (conjField f (a : ComplexCurveField f) * (b : ComplexCurveField f)) := by
    rw [show ((c • a : complexLattice I) : ComplexCurveField f)
        = algebraMap ℂ[X] (ComplexCurveField f) c * (a : ComplexCurveField f) from
      Algebra.smul_def c _, map_mul, conjField_algebraMap_complexPolynomial, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) (ComplexCurveField f), mul_assoc]
  rw [map_mul, algebraMap_hermTraceForm, algebraMap_hermTraceForm, hconj, map_smul, smul_eq_mul]

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- Multiplication by a point of `B[i]` fixed by the conjugation — that is, by an element of
`B` — is self-adjoint for the Hermitian trace form. -/
theorem hermTraceForm_smul_conj_eq
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f)
    {x : ComplexNormalization f} (hx : conj f x = x) (a b : complexLattice I) :
    hermTraceForm h (x • a) b = hermTraceForm h a (x • b) := by
  refine IsFractionRing.injective ℂ[X] (RatFunc ℂ) ?_
  have hfix : conjField f (algebraMap (ComplexNormalization f) (ComplexCurveField f) x)
      = algebraMap (ComplexNormalization f) (ComplexCurveField f) x := by
    have hc := coe_conj f x
    rw [hx] at hc
    exact hc.symm
  have hkey : conjField f ((x • a : complexLattice I) : ComplexCurveField f)
        * (b : ComplexCurveField f)
      = conjField f (a : ComplexCurveField f)
        * ((x • b : complexLattice I) : ComplexCurveField f) := by
    rw [show ((x • a : complexLattice I) : ComplexCurveField f)
        = algebraMap (ComplexNormalization f) (ComplexCurveField f) x
          * (a : ComplexCurveField f) from Algebra.smul_def x _,
      show ((x • b : complexLattice I) : ComplexCurveField f)
        = algebraMap (ComplexNormalization f) (ComplexCurveField f) x
          * (b : ComplexCurveField f) from Algebra.smul_def x _,
      map_mul (conjField f), hfix]
    ring
  rw [algebraMap_hermTraceForm, algebraMap_hermTraceForm, hkey]

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- The form is `ℂ[x]`-linear in its second argument. -/
theorem hermTraceForm_smul_right
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) (c : ℂ[X]) (a b : complexLattice I) :
    hermTraceForm h a (c • b) = c * hermTraceForm h a b :=
  map_smul (hermTraceFormToDual h a) c b

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- **Hermitian Bender's lemma.** If `I* I = Δ(B[i]|ℂ[x])` then the Hermitian trace form is
unimodular on `I`: it identifies `I` with its `ℂ[x]`-dual. -/
theorem bijective_hermTraceFormToDual
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) :
    Function.Bijective (hermTraceFormToDual h) :=
  Function.Bijective.comp
    (LinearMap.BilinForm.dualSubmoduleToDual_bijective
      (Algebra.traceForm (RatFunc ℂ) (ComplexCurveField f))
      (traceForm_nondegenerate (RatFunc ℂ) (ComplexCurveField f)) (complexLattice I)
      (FractionalIdeal.span_eq_top ℂ[X] (RatFunc ℂ) (ne_zero_of_conj_mul_eq h)))
    (bijective_conjToDualSubmodule h)

/-- A nonzero fractional ideal of `B[i]` is a free `ℂ[x]`-module of rank `deg_t f`. -/
theorem finrank_complexLattice
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (hI : I ≠ 0) :
    finrank ℂ[X] (complexLattice I) = f.natDegree := by
  rw [FractionalIdeal.finrank_eq ℂ[X] (RatFunc ℂ) hI, finrank_complexCurveField_complex]

end HermitianForm

end HeltonVinnikov
