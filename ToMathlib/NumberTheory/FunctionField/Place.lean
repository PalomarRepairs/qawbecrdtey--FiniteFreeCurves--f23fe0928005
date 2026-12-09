module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import ToMathlib.NumberTheory.FunctionField.Chart
public import ToMathlib.NumberTheory.FunctionField.Defs
public import ToMathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import ToMathlib.RingTheory.OrderOfVanishing.Noetherian

@[expose] public section

/-!
# The places of a function field of one variable

Destined for a new file `Mathlib/NumberTheory/FunctionField/Place.lean`, above
`Mathlib/NumberTheory/FunctionField/Chart.lean`. Being a new file it costs no import of an
existing one; it needs `Chart.lean` and `Defs.lean`,
`Mathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean` for
`IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime`,
`Mathlib/RingTheory/OrderOfVanishing/Noetherian.lean` for the order of vanishing, and
`Mathlib/RingTheory/Valuation/LocalSubring.lean` for the integral closedness of a valuation
subring.

A **place** of `F` over `k` is a valuation subring of `F` that contains the constants and is not
all of `F`. When `F/k` is a function field of one variable these are the points of its smooth
projective model; Mathlib has no such model, and the point of this file is that one is not
needed, because the places can be read off two affine charts.

* `FunctionField.Place`: the definition, with its `SetLike` instance and its packaging
  `FunctionField.Place.toSubalgebra` as a `k`-subalgebra of `F`.
* `FunctionField.Place.exists_valuationSubringAtPrime_eq`: a place containing a Dedekind subring
  `B` of `F` with fraction field `F` is the localization of `B` at a height-one prime. This is
  `IsDedekindDomain.HeightOneSpectrum.exists_valuationSubringAtPrime_eq`, and it says that the
  places containing `B` *are* the points of `Spec B`.
* `FunctionField.Place.equivHeightOneSpectrum`: the resulting bijection between the height-one
  primes of `B` and the places containing `B`; and
  `FunctionField.Place.mem_of_forall_mem_ofHeightOneSpectrum`: `B` is the intersection of those
  places.
* `FunctionField.Place.chart_le_or_chart_inv_le`: every place contains the chart of `t` or the
  chart of `t⁻¹`, for every `t : F`, because a valuation subring contains `t` or `t⁻¹` and both
  charts are integrally closed. Together with the previous item this is the two-chart cover:
* `FunctionField.Place.exists_isDedekindDomain_le_of_transcendental`: for `t` transcendental with
  `F` finite and separable over `k(t)`, every place of `F/k` contains one of the two charts,
  which is then a Dedekind domain with fraction field `F`;
* `FunctionField.Place.isDiscreteValuationRing`: consequently, over a function field
  (`Algebra.IsFunctionField`), every place is a discrete valuation ring, and so carries an order
  function `FunctionField.Place.ord` on `F`;
* `FunctionField.Place.degree`: the degree of a place, the degree of its residue field over `k`.
* `FunctionField.Place.poleSpace`: the `k`-subspace of functions with a pole of order at most
  `n` at `p`, the local condition a Riemann–Roch space and an adele are cut out by;
* `FunctionField.Place.residueMap`: **the residue map**, from the functions with a pole of order
  at most `n + 1` at `p` onto the residue field, with the functions of pole order at most `n` as
  kernel. It measures the one step by which a local condition may be relaxed, and is what both
  `ℓ(D + p) ≤ ℓ(D) + deg p` and the adelic index of speciality are computed with.
* `FunctionField.Place.equivOfSurjective`: **the places do not see the presentation of the
  constants** — when `k'` is the image of `k`, the places over `k` and over `k'` are the same
  valuation subrings, with the same order functions and the same degrees. Applied to the copy
  `⊥` of `k` inside `F`, this transports a statement proved with `k` and `F` in one universe to
  a base field of another; `FunctionField.Place.restrictScalars` is the half that needs no
  surjectivity.

The hypotheses on `t` are stated for `t` only, not for `t⁻¹`, because `k⟮t⁻¹⟯ = k⟮t⟯`
(`IntermediateField.adjoin_simple_inv`); the transport to the chart of `t⁻¹` is done once, in
`Chart.lean`, as `FunctionField.isDedekindDomain_chart_inv` and
`FunctionField.isFractionRing_chart_inv`.
-/

open IntermediateField IsDedekindDomain WithZero

namespace FunctionField

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- A place of `F` over `k`: a valuation subring of `F` that contains the constants and is not
all of `F`. For a function field of one variable these are the points of the smooth projective
model of the curve.

The usual definition (Stichtenoth, I.1.1) asks for `k ⊊ O ⊊ F`; the strictness on the left is
automatic as soon as `k ≠ F`, since for `x : F` outside `k` neither `x` nor `x⁻¹` lies in `k`
(the image of `k` being a subfield), so `k` is not a valuation subring. -/
@[ext]
structure Place where
  /-- The valuation subring of `F` underlying the place. -/
  asValuationSubring : ValuationSubring F
  /-- A place contains the constants. -/
  algebraMap_mem : ∀ a : k, algebraMap k F a ∈ asValuationSubring
  /-- A place is a proper subring of `F`. -/
  ne_top : asValuationSubring ≠ ⊤

namespace Place

variable {k F}

instance : SetLike (Place k F) F where
  coe p := p.asValuationSubring
  coe_injective := fun p q h ↦ by
    cases p
    cases q
    congr 1
    exact SetLike.coe_injective h

instance : SubringClass (Place k F) F where
  add_mem {p} hx hy := p.asValuationSubring.add_mem hx hy
  zero_mem p := p.asValuationSubring.zero_mem
  mul_mem {p} hx hy := p.asValuationSubring.mul_mem hx hy
  one_mem p := p.asValuationSubring.one_mem
  neg_mem {p} hx := p.asValuationSubring.neg_mem hx

@[simp]
theorem mem_asValuationSubring {p : Place k F} {x : F} : x ∈ p.asValuationSubring ↔ x ∈ p :=
  Iff.rfl

/-- A place, seen as a `k`-subalgebra of `F`. -/
def toSubalgebra (p : Place k F) : Subalgebra k F :=
  { p.asValuationSubring.toSubring with algebraMap_mem' := p.algebraMap_mem }

@[simp]
theorem mem_toSubalgebra {p : Place k F} {x : F} : x ∈ p.toSubalgebra ↔ x ∈ p := Iff.rfl

/-- The constants act on a place. The instance is taken from `FunctionField.Place.toSubalgebra`
rather than built from `RingHom.codRestrict`, so that the scalar action is the restriction of
the action on `F` and not `algebraMap · * ·`; the two are equal but not definitionally, and the
restriction is what makes a `k`-submodule of `F` contained in `p` a `k`-submodule of `p`. -/
instance instAlgebra (p : Place k F) : Algebra k ↥p.asValuationSubring :=
  inferInstanceAs (Algebra k ↥p.toSubalgebra)

instance instIsScalarTower (p : Place k F) : IsScalarTower k ↥p.asValuationSubring F :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

theorem mem_range_algebraMap_iff {p : Place k F} {x : F} :
    x ∈ (algebraMap (↥p.asValuationSubring) F).range ↔ x ∈ p :=
  ⟨by rintro ⟨a, rfl⟩; exact a.2, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩

/-- The degree of a place: the degree of its residue field over `k`. Note that this is `k` and
not the field of constants `IntermediateField.algebraicClosure k F`, which may be larger; the
two differ by the constant factor `[algebraicClosure k F : k]`. For a function field over an
algebraically closed field every place has degree one. -/
noncomputable def degree (p : Place k F) : ℕ :=
  Module.finrank k (IsLocalRing.ResidueField ↥p.asValuationSubring)

/-- A place is integrally closed in `F`: it is a valuation subring, and `F` is its fraction
field. -/
theorem mem_of_isIntegral (p : Place k F) (y : F) (hy : IsIntegral p.toSubalgebra y) : y ∈ p := by
  have hy' : IsIntegral (↥p.asValuationSubring) y := hy
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hy'
  exact z.2

/-- A place containing a Dedekind subring `B` of `F` with fraction field `F` is the localization
of `B` at one of its height-one primes: the places containing `B` are the points of `Spec B`. -/
theorem exists_valuationSubringAtPrime_eq (p : Place k F) {B : Type*} [CommRing B]
    [IsDedekindDomain B] [Algebra B F] [IsFractionRing B F] (hB : ∀ b : B, algebraMap B F b ∈ p) :
    ∃ v : HeightOneSpectrum B, v.valuationSubringAtPrime F = p.asValuationSubring :=
  HeightOneSpectrum.exists_valuationSubringAtPrime_eq hB p.ne_top

/-! ### Change of constants -/

section ChangeOfConstants

variable {k' : Type*} [Field k'] [Algebra k' F] [Algebra k k'] [IsScalarTower k k' F]

/-- A place over `k'` is a place over any field `k` below it. -/
def restrictScalars (q : Place k' F) : Place k F where
  asValuationSubring := q.asValuationSubring
  algebraMap_mem a := by
    rw [IsScalarTower.algebraMap_apply k k' F]
    exact q.algebraMap_mem _
  ne_top := q.ne_top

@[simp]
theorem asValuationSubring_restrictScalars (q : Place k' F) :
    (q.restrictScalars (k := k)).asValuationSubring = q.asValuationSubring := rfl

/-- **The places do not see the presentation of the constants**: when `k'` is the image of `k`,
the places of `F` over `k` and over `k'` are the same valuation subrings. The case `k' = ⊥` is
how a statement about the places of `F` over `k`, proved with `k` and `F` in one universe, is
transported to a base field of another universe. -/
def equivOfSurjective (hk : Function.Surjective (algebraMap k k')) : Place k F ≃ Place k' F where
  toFun p :=
    { asValuationSubring := p.asValuationSubring
      algebraMap_mem := fun a' ↦ by
        obtain ⟨a, rfl⟩ := hk a'
        rw [← IsScalarTower.algebraMap_apply k k' F]
        exact p.algebraMap_mem a
      ne_top := p.ne_top }
  invFun q := q.restrictScalars
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem asValuationSubring_equivOfSurjective (hk : Function.Surjective (algebraMap k k'))
    (p : Place k F) : (equivOfSurjective hk p).asValuationSubring = p.asValuationSubring := rfl

@[simp]
theorem asValuationSubring_equivOfSurjective_symm (hk : Function.Surjective (algebraMap k k'))
    (q : Place k' F) : ((equivOfSurjective hk).symm q).asValuationSubring = q.asValuationSubring :=
  rfl

/-- **The degree of a place does not see the presentation of the constants either**: a ring map
out of a field is injective, so when `k'` is the image of `k` the map `k → k'` is bijective, and
the residue field has the same dimension over both. No hypothesis on the constants is needed. -/
@[simp]
theorem degree_equivOfSurjective (hk : Function.Surjective (algebraMap k k')) (p : Place k F) :
    (equivOfSurjective hk p).degree = p.degree := by
  -- the identity of the residue field is typed first, with each side at its own spelling: a
  -- bare `RingEquiv.refl _` would hand the target the `Semiring` instance of the source
  -- spelling `↥p.asValuationSubring`, at which no `k'`-algebra structure can be found
  let j : IsLocalRing.ResidueField ↥p.asValuationSubring ≃+*
      IsLocalRing.ResidueField ↥(equivOfSurjective hk p).asValuationSubring := RingEquiv.refl _
  refine (Algebra.finrank_eq_of_equiv_equiv
    (RingEquiv.ofBijective (algebraMap k k') ⟨(algebraMap k k').injective, hk⟩) j ?_).symm
  ext a
  exact congrArg (IsLocalRing.residue _)
    (Subtype.ext (IsScalarTower.algebraMap_apply k k' F a).symm)

end ChangeOfConstants

section OfHeightOneSpectrum

variable {B : Subalgebra k F} [IsDedekindDomain B] [IsFractionRing B F]

/-- The place of `F/k` attached to a height-one prime of a Dedekind `k`-subalgebra `B` of `F`
whose fraction field is `F`: the localization of `B` there. -/
noncomputable def ofHeightOneSpectrum (v : HeightOneSpectrum B) : Place k F where
  asValuationSubring := v.valuationSubringAtPrime F
  algebraMap_mem a := v.algebraMap_mem_valuationSubringAtPrime ⟨_, B.algebraMap_mem a⟩
  ne_top := v.valuationSubringAtPrime_ne_top

@[simp]
theorem asValuationSubring_ofHeightOneSpectrum (v : HeightOneSpectrum B) :
    (ofHeightOneSpectrum v).asValuationSubring = v.valuationSubringAtPrime F :=
  rfl

theorem le_toSubalgebra_ofHeightOneSpectrum (v : HeightOneSpectrum B) :
    B ≤ (ofHeightOneSpectrum v).toSubalgebra :=
  fun _ hx ↦ v.algebraMap_mem_valuationSubringAtPrime ⟨_, hx⟩

theorem ofHeightOneSpectrum_injective :
    Function.Injective (ofHeightOneSpectrum (k := k) (B := B)) := fun _ _ h ↦
  HeightOneSpectrum.valuationSubringAtPrime_injective F congr(($h).asValuationSubring)

/-- The height-one primes of a Dedekind `k`-subalgebra `B` of `F` with fraction field `F` are
exactly the places of `F/k` that contain `B`. For `B` a chart this says that the points of the
affine curve `Spec B` are the places at which its coordinates are regular. -/
noncomputable def equivHeightOneSpectrum :
    HeightOneSpectrum B ≃ {p : Place k F // B ≤ p.toSubalgebra} :=
  Equiv.ofBijective (fun v ↦ ⟨ofHeightOneSpectrum v, le_toSubalgebra_ofHeightOneSpectrum v⟩)
    ⟨fun _ _ h ↦ ofHeightOneSpectrum_injective congr(($h).1),
      fun p ↦ (p.1.exists_valuationSubringAtPrime_eq fun b ↦ p.2 b.2).imp fun _ hv ↦ by
        ext1
        exact Place.ext hv⟩

@[simp]
theorem equivHeightOneSpectrum_apply (v : HeightOneSpectrum B) :
    (equivHeightOneSpectrum v : Place k F) = ofHeightOneSpectrum v :=
  rfl

/-- **A Dedekind subring of `F` is the intersection of the places that contain it**: an element
of `F` lying in the place of every height-one prime of `B` lies in `B`
(`IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one`). -/
theorem mem_of_forall_mem_ofHeightOneSpectrum {z : F}
    (hz : ∀ v : HeightOneSpectrum B, z ∈ ofHeightOneSpectrum (k := k) v) : z ∈ B := by
  obtain ⟨b, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F z
    fun v ↦ (v.mem_valuationSubringAtPrime_iff z).1 (hz v)
  exact b.2

/-- The residue field of the place of a height-one prime `v` is the residue field of `v`:
localizing does not change a residue field. -/
noncomputable def residueFieldAlgEquiv (v : HeightOneSpectrum B) :
    (B ⧸ v.asIdeal) ≃ₐ[k]
      IsLocalRing.ResidueField ↥(ofHeightOneSpectrum (k := k) v).asValuationSubring :=
  { v.residueFieldEquivQuotient (K := F) with commutes' := fun _ ↦ rfl }

/-- The degree of the place of a height-one prime `v` is the degree of the residue field of `v`
over the constants. -/
theorem degree_ofHeightOneSpectrum (v : HeightOneSpectrum B) :
    (ofHeightOneSpectrum (k := k) v).degree = Module.finrank k (B ⧸ v.asIdeal) :=
  ((residueFieldAlgEquiv (k := k) v).toLinearEquiv.finrank_eq).symm

attribute [local instance] Ideal.Quotient.field in
/-- **Zariski's lemma** bounds a residue field: if the Dedekind subring `B` is a finitely
generated `k`-algebra then the residue field of each of its points is finite over `k`. -/
theorem finiteDimensional_residueField_ofHeightOneSpectrum [Algebra.FiniteType k B]
    (v : HeightOneSpectrum B) :
    FiniteDimensional k
      (IsLocalRing.ResidueField ↥(ofHeightOneSpectrum (k := k) v).asValuationSubring) := by
  have := v.isMaximal
  have : Algebra.FiniteType k (B ⧸ v.asIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k v.asIdeal) Ideal.Quotient.mk_surjective
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ v.asIdeal)
  exact Module.Finite.equiv (residueFieldAlgEquiv (k := k) v).toLinearEquiv

end OfHeightOneSpectrum

/-- Every place contains the chart of `t` or the chart of `t⁻¹`. -/
theorem chart_le_or_chart_inv_le (p : Place k F) (t : F) :
    chart k t ≤ p.toSubalgebra ∨ chart k t⁻¹ ≤ p.toSubalgebra := by
  rcases p.asValuationSubring.mem_or_inv_mem t with h | h
  · exact Or.inl (chart_le h p.mem_of_isIntegral)
  · exact Or.inr (chart_le h p.mem_of_isIntegral)

section Curve

variable {t : F} (ht : Transcendental k t)

include ht in
/-- Every place of a function field of one variable contains a Dedekind subring of `F` whose
fraction field is `F`: one of the two charts of any transcendental element will do. Combined
with `FunctionField.Place.exists_valuationSubringAtPrime_eq`, this says that the places of `F/k`
are covered by the points of two affine curves. -/
theorem exists_isDedekindDomain_le_of_transcendental (p : Place k F)
    [FiniteDimensional (↥k⟮t⟯) F] [Algebra.IsSeparable (↥k⟮t⟯) F] :
    ∃ B : Subalgebra k F, IsDedekindDomain B ∧ IsFractionRing B F ∧ Algebra.FiniteType k B ∧
      B ≤ p.toSubalgebra := by
  rcases p.chart_le_or_chart_inv_le t with h | h
  · exact ⟨chart k t, isDedekindDomain_chart ht, isFractionRing_chart, finiteType_chart ht, h⟩
  · exact ⟨chart k t⁻¹, isDedekindDomain_chart_inv ht, isFractionRing_chart_inv,
      finiteType_chart_inv ht, h⟩

include ht in
/-- Every place of a function field of one variable is a discrete valuation ring; this is what
gives it an order function on `F`. -/
theorem isDiscreteValuationRing_of_transcendental (p : Place k F) [FiniteDimensional (↥k⟮t⟯) F]
    [Algebra.IsSeparable (↥k⟮t⟯) F] : IsDiscreteValuationRing p.asValuationSubring := by
  obtain ⟨B, hB, hBF, -, hle⟩ := p.exists_isDedekindDomain_le_of_transcendental ht
  obtain ⟨v, hv⟩ := p.exists_valuationSubringAtPrime_eq (B := B) fun b ↦ hle b.2
  exact hv ▸ inferInstance

end Curve

section IsFunctionField

variable [Algebra.IsFunctionField k F]

theorem exists_isDedekindDomain_le (p : Place k F) :
    ∃ B : Subalgebra k F, IsDedekindDomain B ∧ IsFractionRing B F ∧ Algebra.FiniteType k B ∧
      B ≤ p.toSubalgebra := by
  obtain ⟨t, ht, hfin, hsep⟩ := Algebra.IsFunctionField.exists_separatingElement (k := k) (F := F)
  -- `hfin` and `hsep` are re-`have`d so that instance search picks them up as local instances.
  have := hfin
  have := hsep
  exact p.exists_isDedekindDomain_le_of_transcendental ht

instance isDiscreteValuationRing (p : Place k F) :
    IsDiscreteValuationRing ↥p.asValuationSubring := by
  obtain ⟨B, hB, hBF, -, hle⟩ := p.exists_isDedekindDomain_le
  obtain ⟨v, hv⟩ := p.exists_valuationSubringAtPrime_eq (B := B) fun b ↦ hle b.2
  exact hv ▸ inferInstance

/-- **Every place of a function field of one variable has finite degree**: its residue field is
a field finitely generated as a `k`-algebra, so Zariski's lemma applies. -/
theorem finiteDimensional_residueField (p : Place k F) :
    FiniteDimensional k (IsLocalRing.ResidueField ↥p.asValuationSubring) := by
  obtain ⟨B, hB, hBF, hFT, hle⟩ := p.exists_isDedekindDomain_le
  obtain ⟨v, hv⟩ := p.exists_valuationSubringAtPrime_eq (B := B) fun b ↦ hle b.2
  have hpv : ofHeightOneSpectrum (k := k) v = p := Place.ext hv
  exact hpv ▸ finiteDimensional_residueField_ofHeightOneSpectrum (k := k) v

/-- The degree of a place is positive: its residue field is a nonzero finite extension of the
constants. -/
theorem degree_pos (p : Place k F) : 0 < p.degree :=
  have := p.finiteDimensional_residueField
  Module.finrank_pos

theorem degree_ne_zero (p : Place k F) : p.degree ≠ 0 :=
  p.degree_pos.ne'

/-- **Over an algebraically closed field the residue field of a place is the field of
constants**: the residue field is finite over `k`, hence integral, hence `k` itself. -/
noncomputable def residueEquiv [IsAlgClosed k] (p : Place k F) :
    k ≃ₐ[k] IsLocalRing.ResidueField ↥p.asValuationSubring :=
  have := p.finiteDimensional_residueField
  have : Algebra.IsIntegral k (IsLocalRing.ResidueField ↥p.asValuationSubring) :=
    Algebra.IsIntegral.of_finite k _
  AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- **Over an algebraically closed field of constants every place has degree one**: its residue
field is a finite extension of `k`, hence `k` itself. -/
theorem degree_eq_one [IsAlgClosed k] (p : Place k F) : p.degree = 1 := by
  rw [Place.degree, ← p.residueEquiv.toLinearEquiv.finrank_eq, Module.finrank_self]

/-- The order of `x : F` at the place `p`: the exponent of a uniformizer of `p` in `x`, negative
at a pole. As for `Ring.ordFracInt`, which it unfolds to, `p.ord 0 = 0`. -/
noncomputable def ord (p : Place k F) (x : F) : ℤ :=
  Ring.ordFracInt (↥p.asValuationSubring) x

section ChangeOfConstants

variable {k' : Type*} [Field k'] [Algebra k' F] [Algebra k k'] [IsScalarTower k k' F]
  [Algebra.IsFunctionField k' F]

/-- The order function of a place does not depend on the presentation of the constants. -/
@[simp]
theorem ord_equivOfSurjective (hk : Function.Surjective (algebraMap k k')) (p : Place k F)
    (x : F) : (equivOfSurjective hk p).ord x = p.ord x := rfl

@[simp]
theorem ord_equivOfSurjective_symm (hk : Function.Surjective (algebraMap k k')) (q : Place k' F)
    (x : F) : ((equivOfSurjective hk).symm q).ord x = q.ord x := rfl

end ChangeOfConstants

variable (p : Place k F)

@[simp] theorem ord_zero : p.ord 0 = 0 := Ring.ordFracInt_zero _

@[simp] theorem ord_one : p.ord 1 = 0 := Ring.ordFracInt_one _

theorem ord_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : p.ord (x * y) = p.ord x + p.ord y :=
  Ring.ordFracInt_mul _ hx hy

@[simp] theorem ord_inv (x : F) : p.ord x⁻¹ = -p.ord x := Ring.ordFracInt_inv _ x

@[simp] theorem ord_neg (x : F) : p.ord (-x) = p.ord x := Ring.ordFracInt_neg _ x

theorem ord_zpow (x : F) (n : ℤ) : p.ord (x ^ n) = n * p.ord x :=
  Ring.ordFracInt_zpow _ x n

theorem ord_pow (x : F) (n : ℕ) : p.ord (x ^ n) = n * p.ord x := by
  simpa using p.ord_zpow x n

/-- The order of vanishing is ultrametric. -/
theorem ord_add {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (p.ord x) (p.ord y) ≤ p.ord (x + y) :=
  Ring.ordFracInt_add _ hx hy hxy

/-- The ultrametric equality: when the orders differ, the order of a sum is the smaller one. -/
theorem ord_add_eq_of_lt {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : p.ord x < p.ord y) :
    p.ord (x + y) = p.ord x :=
  Ring.ordFracInt_add_eq_of_lt _ hx hy h

theorem ord_nonneg_iff {x : F} : 0 ≤ p.ord x ↔ x ∈ p :=
  (Ring.ordFracInt_nonneg_iff _).trans mem_range_algebraMap_iff

theorem ord_neg_iff {x : F} : p.ord x < 0 ↔ x ∉ p :=
  (Ring.ordFracInt_neg_iff _).trans mem_range_algebraMap_iff.not

theorem ord_pos_iff {x : F} : 0 < p.ord x ↔ x⁻¹ ∉ p :=
  (Ring.ordFracInt_pos_iff _).trans mem_range_algebraMap_iff.not

theorem ord_eq_zero_iff {x : F} : p.ord x = 0 ↔ x ∈ p ∧ x⁻¹ ∈ p :=
  (Ring.ordFracInt_eq_zero_iff _).trans
    (and_congr mem_range_algebraMap_iff mem_range_algebraMap_iff)

/-- The constants have order zero at every place. -/
@[simp]
theorem ord_algebraMap (a : k) : p.ord (algebraMap k F a) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact p.ord_eq_zero_iff.2 ⟨p.algebraMap_mem a, by
      rw [← map_inv₀]; exact p.algebraMap_mem a⁻¹⟩

/-- More generally, an element algebraic over `k` has order zero at every place: it and its
inverse are integral over `k`, hence lie in every place. -/
theorem ord_eq_zero_of_isAlgebraic {x : F} (hx : IsAlgebraic k x) : p.ord x = 0 := by
  have hmem : ∀ {y : F}, IsAlgebraic k y → y ∈ p := fun hy ↦
    p.mem_of_isIntegral _ (hy.isIntegral.tower_top (A := ↥p.toSubalgebra))
  exact p.ord_eq_zero_iff.2 ⟨hmem hx, hmem hx.inv⟩

/-- The order at a place takes every integer value: the powers of a uniformizer. -/
theorem exists_ord_eq (n : ℤ) : ∃ x : F, x ≠ 0 ∧ p.ord x = n :=
  Ring.exists_ordFracInt_eq _ n

/-- An element of a place has residue zero exactly when it vanishes there. -/
theorem residue_eq_zero_iff (y : ↥p.asValuationSubring) :
    IsLocalRing.residue ↥p.asValuationSubring y = 0 ↔ (y : F) = 0 ∨ 0 < p.ord (y : F) := by
  rw [IsLocalRing.residue_eq_zero_iff]
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : (y : F) ≠ 0 := fun h ↦ hy (Subtype.ext h)
  rw [or_iff_right hy', ord]
  exact (Ring.ordFracInt_algebraMap_pos_iff (K := F) _ hy).symm

/-! ### The local spaces at a place, and the residue map -/

/-- The `k`-subspace of functions with a pole of order at most `n` at `p`, nothing being asked
at the other places. As in `FunctionField.riemannRochSpace`, `0` is a member by fiat: the
condition `-n ≤ ord 0` would fail for `n < 0`. -/
def poleSpace (n : ℤ) : Submodule k F where
  carrier := {x : F | x = 0 ∨ -n ≤ p.ord x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl | hx) (rfl | hy)
    · simp
    · simpa using Or.inr hy
    · simpa using Or.inr hx
    · rcases eq_or_ne x 0 with rfl | hx0
      · exact Or.inr (by simpa using hy)
      rcases eq_or_ne y 0 with rfl | hy0
      · exact Or.inr (by simpa using hx)
      rcases eq_or_ne (x + y) 0 with h | h
      · exact Or.inl h
      refine Or.inr ?_
      have hmin := p.ord_add hx0 hy0 h
      rcases min_cases (p.ord x) (p.ord y) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hmin <;> lia
  smul_mem' := by
    rintro c x (rfl | hx)
    · simp
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl (by simp)
    refine Or.inr ?_
    rw [Algebra.smul_def, p.ord_mul (by simpa using hc) hx0, p.ord_algebraMap]
    simpa using hx

@[simp]
theorem mem_poleSpace_iff {n : ℤ} {x : F} : x ∈ p.poleSpace n ↔ x = 0 ∨ -n ≤ p.ord x := Iff.rfl

theorem mem_poleSpace_iff_of_ne_zero {n : ℤ} {x : F} (hx : x ≠ 0) :
    x ∈ p.poleSpace n ↔ -n ≤ p.ord x := by simp [hx]

theorem poleSpace_mono {m n : ℤ} (h : m ≤ n) : p.poleSpace m ≤ p.poleSpace n := by
  rintro x (rfl | hx)
  · exact Submodule.zero_mem _
  exact Or.inr (by lia)

/-- Multiplying by a function of order `n + 1` at `p` carries the functions with a pole of order
at most `n + 1` there into the valuation ring of `p`. -/
theorem mul_mem_toSubalgebra_of_mem_poleSpace {n : ℤ} {u : F} (hu0 : u ≠ 0)
    (hu : p.ord u = n + 1) (x : F) (hx : x ∈ p.poleSpace (n + 1)) :
    (LinearMap.mulLeft k u) x ∈ Subalgebra.toSubmodule p.toSubalgebra := by
  rw [LinearMap.mulLeft_apply, Subalgebra.mem_toSubmodule, mem_toSubalgebra]
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [mul_zero]
    exact p.asValuationSubring.zero_mem
  rw [← p.ord_nonneg_iff, p.ord_mul hu0 hx0, hu]
  have := (p.mem_poleSpace_iff_of_ne_zero hx0).1 hx
  lia

/-- **The residue map at `p`**: on the functions with a pole of order at most `n + 1` at `p`,
multiply by a function `u` of order `n + 1` — which makes the product regular at `p` — and read
the residue. It is surjective and its kernel is the space of functions with a pole of order at
most `n` (`FunctionField.Place.ker_residueMap`), so it measures the one step by which a local
condition may be relaxed. -/
noncomputable def residueMap {n : ℤ} {u : F} (hu0 : u ≠ 0) (hu : p.ord u = n + 1) :
    ↥(p.poleSpace (n + 1)) →ₗ[k] IsLocalRing.ResidueField ↥p.asValuationSubring :=
  (Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal ↥p.asValuationSubring)).toLinearMap ∘ₗ
    (LinearMap.mulLeft k u).restrict (p.mul_mem_toSubalgebra_of_mem_poleSpace hu0 hu)

theorem residueMap_apply {n : ℤ} {u : F} (hu0 : u ≠ 0) (hu : p.ord u = n + 1)
    (x : ↥(p.poleSpace (n + 1))) :
    p.residueMap hu0 hu x = IsLocalRing.residue ↥p.asValuationSubring
      ⟨u * (x : F), p.mul_mem_toSubalgebra_of_mem_poleSpace hu0 hu x x.2⟩ :=
  rfl

theorem ker_residueMap {n : ℤ} {u : F} (hu0 : u ≠ 0) (hu : p.ord u = n + 1) :
    LinearMap.ker (p.residueMap hu0 hu)
      = (p.poleSpace n).comap (p.poleSpace (n + 1)).subtype := by
  ext x
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply, residueMap_apply,
    p.residue_eq_zero_iff]
  rcases eq_or_ne (x : F) 0 with hx0 | hx0
  · simp [hx0]
  have hux : u * (x : F) ≠ 0 := mul_ne_zero hu0 hx0
  rw [p.mem_poleSpace_iff_of_ne_zero hx0, or_iff_right hux, p.ord_mul hu0 hx0, hu]
  constructor <;> intro <;> lia

theorem surjective_residueMap {n : ℤ} {u : F} (hu0 : u ≠ 0) (hu : p.ord u = n + 1) :
    Function.Surjective (p.residueMap hu0 hu) := by
  intro c
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal
    ↥p.asValuationSubring) c
  have hmem : u⁻¹ * (y : F) ∈ p.poleSpace (n + 1) := by
    rcases eq_or_ne (y : F) 0 with hy | hy
    · exact Or.inl (by rw [hy, mul_zero])
    refine Or.inr ?_
    have hy' : 0 ≤ p.ord (y : F) := p.ord_nonneg_iff.2 y.2
    rw [p.ord_mul (inv_ne_zero hu0) hy, p.ord_inv, hu]
    lia
  refine ⟨⟨u⁻¹ * (y : F), hmem⟩, ?_⟩
  rw [residueMap_apply]
  congr 1
  exact Subtype.ext (by field_simp)

section OfHeightOneSpectrum

variable {B : Subalgebra k F} [IsDedekindDomain B] [IsFractionRing B F]

/-- At the place of a height-one prime `v`, the order of vanishing is the `v`-adic valuation,
read additively. -/
theorem ord_ofHeightOneSpectrum (v : HeightOneSpectrum B) (x : F) :
    (ofHeightOneSpectrum (k := k) v).ord x = -(v.valuation F x).log :=
  Ring.ordFracInt_valuationSubringAtPrime v x

/-- At the place of a height-one prime `v`, the order of vanishing of an element of the ring is
the multiplicity of `v` in the ideal it generates. -/
theorem ord_ofHeightOneSpectrum_algebraMap (v : HeightOneSpectrum B) {b : B} (hb : b ≠ 0) :
    (ofHeightOneSpectrum (k := k) v).ord (algebraMap B F b)
      = multiplicity v.asIdeal (Ideal.span {b}) := by
  rw [ord_ofHeightOneSpectrum, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_eq_exp_neg_multiplicity hb, log_exp, neg_neg]

/-- An element of the ring has a zero at the place of `v` exactly when it lies in `v`. -/
theorem ord_pos_iff_mem_asIdeal (v : HeightOneSpectrum B) {b : B} (hb : b ≠ 0) :
    0 < (ofHeightOneSpectrum (k := k) v).ord (algebraMap B F b) ↔ b ∈ v.asIdeal := by
  rw [ord_pos_iff, ← not_iff_not, not_not]
  exact HeightOneSpectrum.inv_algebraMap_mem_valuationSubringAtPrime_iff v hb

/-- An element of the ring vanishes to order at least `n` at the place of `v` exactly when it lies
in `v ^ n`. -/
theorem mem_asIdeal_pow_iff (v : HeightOneSpectrum B) {b : B} (hb : b ≠ 0) (n : ℕ) :
    b ∈ v.asIdeal ^ n ↔ (n : ℤ) ≤ (ofHeightOneSpectrum (k := k) v).ord (algebraMap B F b) := by
  rw [ord_ofHeightOneSpectrum_algebraMap v hb, ← Ideal.dvd_span_singleton,
    ← v.intValuation_le_pow_iff_dvd, v.intValuation_eq_exp_neg_multiplicity hb, exp_le_exp,
    neg_le_neg_iff]

end OfHeightOneSpectrum

end IsFunctionField

end Place

end FunctionField
