module

public import ToMathlib.AlgebraicGeometry.Group.Affine
public import ToMathlib.Algebra.Category.CommAlgCat.TensorPow
public import ToMathlib.AlgebraicGeometry.FiberPower
public import ToMathlib.NumberTheory.FunctionField.BasicOpen
public import ToMathlib.NumberTheory.FunctionField.Proj

@[expose] public section

/-!
# The powers of the curve of a divisor, and their affine charts

Destined for a new file `Mathlib/NumberTheory/FunctionField/CurvePower.lean`, above
`Mathlib/AlgebraicGeometry/FiberPower.lean`, `Mathlib/AlgebraicGeometry/Group/Affine.lean` (for
`AlgebraicGeometry.algSpec`, `Spec` as a monoidal functor from `k`-algebras to `k`-schemes),
`Mathlib/Algebra/Category/CommAlgCat/TensorPow.lean` and
`Mathlib/NumberTheory/FunctionField/{BasicOpen,Proj}.lean`. Being a new file it costs no import
of an existing one.

**The chart `D₊(s)`.**
* `FunctionField.curveOver k A`: the curve `Proj R(A)` as an object of `Over (Spec k)`; proper and
  of finite type for `deg A ≥ 2g + 1`.
* `FunctionField.chartι hs hs0`: the chart `D₊(s) = Spec (regularAway k A s) ⟶ curve` for a
  nonzero section `s` of `A`, a morphism of `k`-schemes (`awayEquivRegularAway` followed by
  Mathlib's `AlgebraicGeometry.Proj.awayι`) and an open immersion onto `D₊(s X)`
  (`opensRange_chartιLeft`).
* `FunctionField.chartιLeft_apply`: **the chart sends the point of a place to the point of the
  same place**: the height-one prime of `regularAway k A s` at a place `p` goes to
  `toProjectiveSpectrum p`. The two points of `Proj R(A)` are compared on the homogeneous
  elements of positive degree (`FunctionField.eq_of_forall_sectionMonomial_mem_iff`), where
  Mathlib's `Proj.awayι_preimage_basicOpen` reads the chart off `c Xᵐ ↦ c / sᵐ`.

**The powers `Xⁿ` of the curve**, the tensor powers of `curveOver k A` in `Over (Spec k)`.
* `FunctionField.closedPointsCurvePowEquiv`: **the closed points of `Xⁿ` are the `n`-tuples of
  places**, the `i`-th being the place of the `i`-th projection
  (`toProjectiveSpectrum_closedPointsCurvePowEquiv_apply`).
* `FunctionField.chartPow hs hs0 n`: **the chart `D₊(s)ⁿ = Spec (O^{⊗n})`**, `O` the coordinate ring
  of `D₊(s)`, an open immersion into `Xⁿ` whose `i`-th coordinate is `D₊(s)` after `Spec` of the
  `i`-th inclusion `O ⟶ O^{⊗n}` (`chartPow_tensorPowProj`); its coordinate ring is a domain of
  finite type and dimension `n` (`ringKrullDim_unop_tensorPow_regularAway`).
* `FunctionField.mem_range_chartPow_of_forall_ord` and `exists_mem_range_chartPow`: **the charts
  `D₊(s)ⁿ` cover the closed points of `Xⁿ`**: a `k`-point whose coordinates lie in `D₊(s)` factors
  through `D₊(s)ⁿ`, and `n` places are avoided by the zeros of one section of `A`
  (`FunctionField.exists_forall_ord_eq_neg`).
* `FunctionField.chartPow_tensorPowProjMap`: the charts are compatible with the projections
  `Xⁿ ⟶ Xᵐ` along an index map, through the algebra map `O^{⊗m} → O^{⊗n}` of the index map.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

namespace FunctionField

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

variable (k) in
/-- The curve of a divisor `A`, as a scheme over `k`. -/
noncomputable def curveOver (A : Divisor k F) : Over (Spec (.of k)) :=
  Over.mk (curveToSpec k A)

theorem isProper_curveOver_hom [CharZero k] [IsAlgClosed k] {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) : IsProper (curveOver k A).hom :=
  isProper_curveToSpec hA

theorem locallyOfFiniteType_curveOver_hom [CharZero k] [IsAlgClosed k] {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) : LocallyOfFiniteType (curveOver k A).hom :=
  have := isProper_curveOver_hom hA
  inferInstance

/-! ### The chart `D₊(s)` -/

section Chart

variable {A : Divisor k F} {s : F}

/-- The chart `D₊(s)` as a morphism of schemes: `Spec (regularAway k A s)` identified with
`Spec` of the homogeneous localization (`awayEquivRegularAway`), then Mathlib's `Proj.awayι`. -/
noncomputable def chartιLeft (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) :
    Spec (.of (regularAway k A s)) ⟶ curve k A :=
  Spec.map (awayEquivRegularAway hs hs0).toCommRingCatIso.hom ≫
    Proj.awayι (sectionGrading k A) _ (sectionMonomial_mem_sectionGrading _) one_pos

instance (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) : IsOpenImmersion (chartιLeft hs hs0) := by
  rw [chartιLeft]; infer_instance

theorem chartιLeft_comp_curveToSpec (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) :
    chartιLeft hs hs0 ≫ curveToSpec k A =
      Spec.map (CommRingCat.ofHom (algebraMap k (regularAway k A s))) := by
  rw [chartιLeft, curveToSpec, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext c
  exact congrArg Subtype.val (awayEquivRegularAway_algebraMap hs hs0 c)

/-- **The chart `D₊(s)` of the curve**, for a nonzero section `s` of `A`, as a morphism of
`k`-schemes out of `Spec` of the functions regular wherever `s` does not vanish. -/
noncomputable def chartι (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) :
    (algSpec (.of k)).obj (op (CommAlgCat.of k (regularAway k A s))) ⟶ curveOver k A :=
  Over.homMk (chartιLeft hs hs0) (chartιLeft_comp_curveToSpec hs hs0)

@[simp]
theorem chartι_left (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) :
    (chartι hs hs0).left = chartιLeft hs hs0 :=
  rfl

instance (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) : IsOpenImmersion (chartι hs hs0).left :=
  inferInstanceAs (IsOpenImmersion (chartιLeft hs hs0))

/-- The chart `D₊(s)` is the open subset where the homogeneous element `s X` does not vanish. -/
theorem opensRange_chartιLeft (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) :
    (chartιLeft hs hs0).opensRange = Proj.basicOpen (sectionGrading k A)
      (sectionMonomial k A 1 ((riemannRochSpace_one_smul A).ge hs)) := by
  unfold chartιLeft
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

variable [CharZero k] [IsAlgClosed k]

/-- **The chart sends the point of a place to the point of the same place**: the height-one prime
of `regularAway k A s` at a place `p` where `s` does not vanish goes to the homogeneous prime of
the sections vanishing at `p`. -/
theorem chartιLeft_apply (hA : 2 * genus k F + 1 ≤ Divisor.deg A) (hs : s ∈ riemannRochSpace k A)
    (hs0 : s ≠ 0) (v : IsDedekindDomain.HeightOneSpectrum (regularAway k A s)) :
    chartιLeft hs hs0 (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (regularAway k A s)) =
      toProjectiveSpectrum k (by lia)
        (heightOneSpectrumRegularAwayEquiv (A := A) (by have := genus_nonneg (k := k) (F := F); lia)
          s v : Place k F) := by
  have hA0 : 0 < Divisor.deg A := by have := genus_nonneg (k := k) (F := F); lia
  have := isDedekindDomain_regularAway hA0 s
  have := isFractionRing_regularAway hA0 s
  set p := (heightOneSpectrumRegularAwayEquiv hA0 s v : Place k F) with hpdef
  have hp : p.ord s + A p = 0 := (heightOneSpectrumRegularAwayEquiv hA0 s v).2
  have hpv : p = Place.ofHeightOneSpectrum v := rfl
  refine eq_of_forall_sectionMonomial_mem_iff fun m hm c hc ↦ ?_
  set z := awayEquivRegularAway hs hs0 (HomogeneousLocalization.Away.isLocalizationElem
      (sectionMonomial_mem_sectionGrading ((riemannRochSpace_one_smul A).ge hs))
      (sectionMonomial_mem_sectionGrading hc)) with hzdef
  -- membership in the image of the chart is read off the basic open of `c Xᵐ`
  have h1 : sectionMonomial k A m hc ∈
      (chartιLeft hs hs0 (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum _)).asHomogeneousIdeal ↔
        z ∈ v.asIdeal := by
    have h := SetLike.ext_iff.1 (Proj.awayι_preimage_basicOpen (sectionGrading k A)
        (sectionMonomial_mem_sectionGrading ((riemannRochSpace_one_smul A).ge hs)) one_pos
        (sectionMonomial_mem_sectionGrading hc) hm)
      (Spec.map (awayEquivRegularAway hs hs0).toCommRingCatIso.hom ⟨v.asIdeal, v.isPrime⟩)
    rw [← not_iff_not]
    exact h
  change _ ↔ sectionMonomial k A m hc ∈ vanishingIdeal k A p
  rw [h1, sectionMonomial_mem_vanishingIdeal hc]
  -- the function `c / sᵐ` vanishes at `p` exactly when `c ∈ L(mA - p)`
  have hz : (z : F) = c / s ^ m := by
    rw [hzdef, coe_awayEquivRegularAway, awayToField_mk, pow_one, sectionEval_sectionMonomial]
  rcases eq_or_ne c 0 with rfl | hc0
  · have : z = 0 := Subtype.ext (by rw [hz, zero_div]; rfl)
    rw [this]
    exact iff_of_true v.asIdeal.zero_mem (Submodule.zero_mem _)
  have hz0 : z ≠ 0 := fun h ↦ div_ne_zero hc0 (pow_ne_zero m hs0)
    (hz.symm.trans (congrArg Subtype.val h))
  rw [← Place.ord_pos_iff_mem_asIdeal v hz0, ← hpv]
  change 0 < p.ord (z : F) ↔ _
  rw [hz, div_eq_mul_inv, p.ord_mul hc0 (inv_ne_zero (pow_ne_zero _ hs0)), p.ord_inv, p.ord_pow]
  have hcA := (mem_riemannRochSpace_iff_of_ne_zero hc0).1 hc p
  rw [Finsupp.smul_apply, nsmul_eq_mul] at hcA
  have hs' : (m : ℤ) * p.ord s = -(m * A p) := by rw [show p.ord s = -A p by lia]; ring
  rw [← not_iff_not, notMem_riemannRochSpace_sub_single_iff hc, Finsupp.smul_apply,
    nsmul_eq_mul]
  constructor
  · intro h; exact ⟨hc0, by lia⟩
  · rintro ⟨-, h⟩; lia

end Chart

/-! ### The powers of the curve -/

section Power

variable {A : Divisor k F} {s : F}

/-- **The chart `D₊(s)ⁿ` of the `n`-th power of the curve**: `Spec` of the `n`-th tensor power of
the coordinate ring of `D₊(s)`, mapped in through the `n`-th power of `FunctionField.chartι`; the
identification of `Spec` of a tensor power with a fibre power is that `Spec` is monoidal
(`AlgebraicGeometry.algSpec`, whose `μ` is `pullbackSpecIso`). -/
noncomputable def chartPow (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) (n : ℕ) :
    (algSpec (.of k)).obj (tensorPow (op (CommAlgCat.of k (regularAway k A s))) n) ⟶
      tensorPow (curveOver k A) n :=
  (Functor.Monoidal.tensorPowIso (algSpec (.of k)) _ n).inv ≫ tensorPowMap (chartι hs hs0) n

instance (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) (n : ℕ) :
    IsOpenImmersion (chartPow hs hs0 n).left := by
  -- instance search does not see through `Over.Hom.left` to find `IsIso` of an iso's `left`
  have : IsIso (Functor.Monoidal.tensorPowIso (algSpec (.of k))
      (op (CommAlgCat.of k (regularAway k A s))) n).inv.left := (Over.forget _).map_isIso _
  rw [chartPow, Over.comp_left]
  infer_instance

/-- **The coordinates of the chart `D₊(s)ⁿ`**: its `i`-th coordinate is the chart `D₊(s)` after
the `i`-th projection of `Spec` of the tensor power. -/
@[reassoc]
theorem chartPow_tensorPowProj (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) (n : ℕ)
    (i : Fin n) :
    chartPow hs hs0 n ≫ tensorPowProj (curveOver k A) n i =
      (algSpec (.of k)).map (tensorPowProj _ n i) ≫ chartι hs hs0 := by
  rw [chartPow, Category.assoc, tensorPowMap_tensorPowProj, Iso.inv_comp_eq,
    Functor.Monoidal.tensorPowIso_hom_map_tensorPowProj_assoc]

/-- **The charts are compatible with the projections along an index map**: the chart `D₊(s)ⁿ`
followed by `tensorPowProjMap ι : Xⁿ ⟶ Xᵐ` is `Spec` of the algebra map `O^{⊗m} → O^{⊗n}` of `ι`
followed by the chart `D₊(s)ᵐ`. -/
@[reassoc]
theorem chartPow_tensorPowProjMap (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) {m n : ℕ}
    (ι : Fin m → Fin n) :
    chartPow hs hs0 n ≫ tensorPowProjMap (curveOver k A) ι =
      (algSpec (.of k)).map (tensorPowProjMap (op (CommAlgCat.of k (regularAway k A s))) ι) ≫
        chartPow hs hs0 m := by
  refine tensorPow_hom_ext fun l ↦ ?_
  rw [Category.assoc, Category.assoc, tensorPowProjMap_tensorPowProj, chartPow_tensorPowProj,
    chartPow_tensorPowProj, ← Category.assoc, ← Functor.map_comp, tensorPowProjMap_tensorPowProj]

variable [CharZero k] [IsAlgClosed k]

/-- **The coordinate ring of `D₊(s)ⁿ` has dimension `n`**: it is the `n`-th tensor power of the
coordinate ring of `D₊(s)`, a domain of finite type of dimension one
(`CommAlgCat.ringKrullDim_unop_tensorPow`). -/
theorem ringKrullDim_unop_tensorPow_regularAway (hA : 0 < Divisor.deg A) (s : F) (n : ℕ) :
    ringKrullDim (tensorPow (op (CommAlgCat.of k (regularAway k A s))) n).unop = n := by
  have := finiteType_regularAway hA s
  rw [CommAlgCat.ringKrullDim_unop_tensorPow,
    show ringKrullDim (CommAlgCat.of k (regularAway k A s)) = 1 from ringKrullDim_regularAway hA s,
    nsmul_one]

/-- **The closed points of the `n`-th power of the curve are the `n`-tuples of places**, for
`deg A ≥ 2g + 1`. -/
noncomputable def closedPointsCurvePowEquiv (hA : 2 * genus k F + 1 ≤ Divisor.deg A) (n : ℕ) :
    closedPoints (tensorPow (curveOver k A) n).left ≃ (Fin n → Place k F) :=
  have := locallyOfFiniteType_curveOver_hom hA
  (closedPointsTensorPowEquiv (curveOver k A) n).trans
    (Equiv.piCongrRight fun _ ↦ (placeEquivClosedPoints hA).symm)

/-- The `i`-th place of a closed point of the `n`-th power of the curve is the place of its image
under the `i`-th projection. -/
theorem toProjectiveSpectrum_closedPointsCurvePowEquiv_apply
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) {n : ℕ}
    (z : closedPoints (tensorPow (curveOver k A) n).left) (i : Fin n) :
    (toProjectiveSpectrum k (by lia) (closedPointsCurvePowEquiv hA n z i) : curve k A) =
      (tensorPowProj (curveOver k A) n i).left z := by
  have := locallyOfFiniteType_curveOver_hom hA
  change ((placeEquivClosedPoints hA) ((placeEquivClosedPoints hA).symm
    (closedPointsTensorPowEquiv (curveOver k A) n z i)) : curve k A) = _
  exact (congrArg Subtype.val ((placeEquivClosedPoints hA).apply_symm_apply _)).trans
    (coe_closedPointsTensorPowEquiv_apply (curveOver k A) n z i)

/-- A place lies in the chart `D₊(s)` exactly when the section `s` does not vanish there. -/
theorem toProjectiveSpectrum_mem_range_chartιLeft_iff (hA : 2 * genus k F ≤ Divisor.deg A)
    (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) (p : Place k F) :
    (toProjectiveSpectrum k hA p : curve k A) ∈ Set.range (chartιLeft hs hs0) ↔
      p.ord s = -A p := by
  have hs1 := (riemannRochSpace_one_smul A).ge hs
  change _ ∈ ((chartιLeft hs hs0).opensRange : Set (curve k A)) ↔ _
  rw [opensRange_chartιLeft]
  change sectionMonomial k A 1 hs1 ∉ vanishingIdeal k A p ↔ _
  rw [sectionMonomial_mem_vanishingIdeal, notMem_riemannRochSpace_sub_single_iff hs1, one_smul]
  exact and_iff_right hs0

/-- **The charts `D₊(s)ⁿ` reach every `k`-point whose coordinates lie in `D₊(s)`**: a closed point
of `Xⁿ` at none of whose places the section `s` vanishes factors through `D₊(s)ⁿ`. -/
theorem mem_range_chartPow_of_forall_ord (hA : 2 * genus k F + 1 ≤ Divisor.deg A)
    (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) {n : ℕ}
    (z : closedPoints (tensorPow (curveOver k A) n).left)
    (hord : ∀ i, (closedPointsCurvePowEquiv hA n z i).ord s =
      -A (closedPointsCurvePowEquiv hA n z i)) :
    (z : (tensorPow (curveOver k A) n).left) ∈ Set.range (chartPow hs hs0 n).left := by
  have := locallyOfFiniteType_curveOver_hom hA
  -- the `k`-point of `z`
  obtain ⟨t, ht⟩ : ∃ t : 𝟙_ (Over (Spec (.of k))) ⟶ tensorPow (curveOver k A) n,
      t.left (IsLocalRing.closedPoint k) = z :=
    ⟨_, closedPointsEquivHomUnit_apply_left_apply _ z⟩
  -- each of its coordinates lies in the chart, hence factors through it
  have hrange : ∀ i, Set.range (t ≫ tensorPowProj (curveOver k A) n i).left ⊆
      Set.range (chartι hs hs0).left := by
    intro i _ ⟨a, ha⟩
    rw [← ha, @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Spec (.of k)))) a
      (IsLocalRing.closedPoint k)]
    change (tensorPowProj (curveOver k A) n i).left (t.left (IsLocalRing.closedPoint k)) ∈ _
    rw [ht, ← toProjectiveSpectrum_closedPointsCurvePowEquiv_apply hA z i, chartι_left]
    exact (toProjectiveSpectrum_mem_range_chartιLeft_iff _ hs hs0 _).2 (hord i)
  let u : Fin n → (𝟙_ (Over (Spec (.of k))) ⟶
      (algSpec (.of k)).obj (op (CommAlgCat.of k (regularAway k A s)))) := fun i ↦
    Over.homMk (IsOpenImmersion.lift _ _ (hrange i)) (by
      have h := congrArg (· ≫ (curveOver k A).hom) (IsOpenImmersion.lift_fac _ _ (hrange i))
      simp only [Category.assoc, Over.w] at h
      exact h)
  have hu : ∀ i, u i ≫ chartι hs hs0 = t ≫ tensorPowProj (curveOver k A) n i := fun i ↦
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ (hrange i))
  -- so the whole `k`-point factors through the chart
  have hfac : t = (tensorPowLift u ≫ (Functor.Monoidal.tensorPowIso (algSpec (.of k)) _ n).hom) ≫
      chartPow hs hs0 n := by
    rw [chartPow, Category.assoc, Iso.hom_inv_id_assoc, tensorPowLift_comp_tensorPowMap]
    exact tensorPow_hom_ext fun i ↦ by simp [hu]
  refine ⟨(tensorPowLift u ≫ (Functor.Monoidal.tensorPowIso (algSpec (.of k)) _ n).hom).left
    (IsLocalRing.closedPoint k), ?_⟩
  rw [← ht, hfac]
  rfl

/-- **The charts `D₊(s)ⁿ` cover the closed points of the `n`-th power of the curve**: given `n`
places, some nonzero section of `A` vanishes at none of them (`L(A)` avoids finitely many base
points, `FunctionField.exists_forall_ord_eq_neg`), and a `k`-point all of whose coordinates lie in
`D₊(s)` factors through `D₊(s)ⁿ`. -/
theorem exists_mem_range_chartPow (hA : 2 * genus k F + 1 ≤ Divisor.deg A) {n : ℕ}
    (z : closedPoints (tensorPow (curveOver k A) n).left) :
    ∃ (s : F) (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0),
      (z : (tensorPow (curveOver k A) n).left) ∈ Set.range (chartPow hs hs0 n).left := by
  classical
  obtain ⟨s, hs, hs0, hord⟩ := exists_forall_ord_eq_neg (D := A) (by lia)
    (Finset.univ.image (closedPointsCurvePowEquiv hA n z))
  exact ⟨s, hs, hs0, mem_range_chartPow_of_forall_ord hA hs hs0 z fun i ↦
    hord _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

end Power

end FunctionField
