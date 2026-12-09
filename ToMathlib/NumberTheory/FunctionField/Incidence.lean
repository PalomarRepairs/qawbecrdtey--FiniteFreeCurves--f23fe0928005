module

public import ToMathlib.NumberTheory.FunctionField.CurvePower
public import ToMathlib.NumberTheory.FunctionField.Picard
public import ToMathlib.RingTheory.DedekindDomain.PointIdeal
public import ToMathlib.Topology.JacobsonSpace

@[expose] public section

/-!
# The incidence of the count: a closed set of tuples of places

Destined for a new file `Mathlib/NumberTheory/FunctionField/Incidence.lean`, above
`Mathlib/NumberTheory/FunctionField/{CurvePower,Picard}.lean`,
`Mathlib/RingTheory/DedekindDomain/PointIdeal.lean` and `Mathlib/Topology/JacobsonSpace.lean`.
Being a new file it costs no import of an existing one.

Let `X = Proj R(A)` be the curve of a divisor `A` of degree at least `2g + 1`, whose closed points
are the places of `F` and whose `N`-th power has the `N`-tuples of places as closed points
(`FunctionField.closedPointsCurvePowEquiv`). A tuple `z` and multiplicities `e` give the
effective divisor `∑ eᵢ [zᵢ]`, and the condition "some nonzero section of `A` vanishes on it",
`L(A - ∑ eᵢ [zᵢ]) ≠ 0`, is **closed** in `Xᴺ`: this file proves it and packages the incidence of
the divisibility count, `nB + R ∼ A ∼ R + D`, as the intersection of two such conditions.

**The chart-wise description.** On the chart `D₊(s)ᴺ = Spec (O^{⊗N})`, `O` the coordinate ring
of `D₊(s)`, a `k`-point of the chart is an `N`-tuple of `k`-points of `O`, i.e. of places where
the section `s` does not vanish (`FunctionField.pointPlace`), and the divisor `∑ eᵢ [zᵢ]` moves
with the point: it is the universal divisor `∏ (pointIdeal xᵢ) ^ eᵢ` of the coordinate points
`xᵢ : O → O^{⊗N}`. A section `h` of `A` is the function `h / s` on the chart
(`FunctionField.sectionToRegularAway`), and it vanishes on `∑ eᵢ [zᵢ]` exactly when `h / s` lies in
the product of the powers of the maximal ideals of the points
(`FunctionField.sectionToRegularAway_mem_prod_pow_ker_iff`, through
`IsDedekindDomain.HeightOneSpectrum.mem_prod_pow_iff`). So the condition is the degeneracy locus
of the evaluation `L(A) → (R ⊗[k] O) ⧸ ∏ (pointIdeal xᵢ) ^ eᵢ`, closed by
`Algebra.TensorProduct.isClosed_setOf_not_injective_evalDivisor_baseChange`, with the closed points
identified by the fibre criterion `Algebra.TensorProduct.injective_evalDivisor_baseChange_iff`.

* `FunctionField.pointAt` and `FunctionField.mem_prod_pow_ker_iff_ord`: the `k`-point of the chart
  at a place where `s` does not vanish (a section of `pointPlace`), and membership of a function of
  the chart in a product of powers of the maximal ideals of `k`-points read as order conditions
  at their places.
* `FunctionField.IsChartwiseClosed`: a set of `N`-tuples of places is chart-wise closed when on
  every chart `D₊(s)ᴺ` it is the set of `k`-points of a closed subset. Intersections of such sets
  are such sets.
* `FunctionField.vanishingLocus A e`: the tuples on which some nonzero section of `A` vanishes
  with multiplicities `e`; **it is chart-wise closed** (`isChartwiseClosed_vanishingLocus`).
* `FunctionField.tuplePoints`: the closed points of `Xᴺ` whose tuple lies in a given set, and
  `FunctionField.chartPowLeft_ker_mem_closedPoints`: the point of `Xᴺ` at a `k`-point of a chart
  is one of them;
  `FunctionField.closure_tuplePoints_inter_closedPoints`: **for a chart-wise closed set, the closed
  points of the closure are the set itself** — the closure is the closed subset of `Xᴺ` the set
  describes (the topological lemma `closure_inter_closedPoints_eq_self`, the charts being open and
  reaching every closed point).
* `FunctionField.IsIncidence` and `FunctionField.incidenceLocus`: the incidence
  `nB + R ∼ A ∼ R + D` of the count, as a predicate on `(b, r, d)` and as the chart-wise closed
  set of tuples in `X^{g+g+ng}` it is when `deg A = ng + g`
  (`FunctionField.append_mem_incidenceLocus_iff`).
* `FunctionField.exists_mem_tuplePoints_of_mem_image_closure`: **the projection of the closure of
  a chart-wise closed set is closed, and a closed point in it is the image of a point of the
  set** — the fibre over it is a nonempty closed subset of the compact space `Xᴺ`, so it contains
  a closed point, which lies in the set. With `pr : X^{g+g+ng} → X^{ng}` proper, this is how the
  divisibility of `Pic⁰` is read off a dominance statement.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  TensorProduct

namespace FunctionField

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]
  [CharZero k] [IsAlgClosed k]

/-! ### The `k`-points of a chart are places -/

section Chart

variable {A : Divisor k F} (hA : 0 < Divisor.deg A) (s : F)

include hA in
/-- The kernel of a `k`-point `w` of the chart ring is a nonzero prime: the ring is not a field. -/
theorem ker_ne_bot (w : regularAway k A s →ₐ[k] k) : RingHom.ker w ≠ ⊥ := fun h ↦
  not_isField_regularAway hA s ((RingEquiv.ofBijective w ⟨(RingHom.injective_iff_ker_eq_bot w).2 h,
    fun c ↦ ⟨algebraMap k _ c, w.commutes c⟩⟩).toMulEquiv.isField (Field.toIsField k))

/-- The height-one prime of the chart ring at a `k`-point `w`: its kernel. -/
noncomputable def kerHeightOneSpectrum (w : regularAway k A s →ₐ[k] k) :
    IsDedekindDomain.HeightOneSpectrum (regularAway k A s) :=
  ⟨RingHom.ker w, RingHom.ker_isPrime w, ker_ne_bot hA s w⟩

/-- **The place of a `k`-point of the chart**: the place of the height-one prime `ker w`. -/
noncomputable def pointPlace (w : regularAway k A s →ₐ[k] k) : Place k F :=
  have := isDedekindDomain_regularAway hA s
  have := isFractionRing_regularAway hA s
  Place.ofHeightOneSpectrum (kerHeightOneSpectrum hA s w)

/-- The section `s` does not vanish at the place of a `k`-point of its chart. -/
theorem pointPlace_ord_add (w : regularAway k A s →ₐ[k] k) :
    (pointPlace hA s w).ord s + A (pointPlace hA s w) = 0 :=
  have := isDedekindDomain_regularAway hA s
  have := isFractionRing_regularAway hA s
  (regularAway_le_toSubalgebra_iff s).1 (Place.le_toSubalgebra_ofHeightOneSpectrum _)

theorem pointPlace_injective : Function.Injective (pointPlace hA s) := fun w w' h ↦ by
  have := isDedekindDomain_regularAway hA s
  have := isFractionRing_regularAway hA s
  have h := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
    (Place.ofHeightOneSpectrum_injective h)
  -- two `k`-points with the same kernel agree
  refine AlgHom.ext fun a ↦ ?_
  have ha : a - algebraMap k _ (w a) ∈ RingHom.ker w' := by
    change _ ∈ (kerHeightOneSpectrum hA s w').asIdeal
    rw [← h]
    exact w.sub_algebraMap_mem_ker a
  rw [RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero, Algebra.algebraMap_self_apply] at ha
  exact ha.symm

/-- The inclusion of the chart ring into the valuation ring of a place where `s` does not
vanish. -/
def toPlace {p : Place k F} (hp : p.ord s + A p = 0) :
    regularAway k A s →ₐ[k] ↥p.asValuationSubring where
  toFun b := ⟨b, (regularAway_le_toSubalgebra_iff s).2 hp b.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- **The `k`-point of the chart at a place where `s` does not vanish**: evaluation of a function
in the residue field of the place, which is `k` (`FunctionField.Place.residueEquiv`). -/
noncomputable def pointAt {p : Place k F} (hp : p.ord s + A p = 0) : regularAway k A s →ₐ[k] k :=
  p.residueEquiv.symm.toAlgHom.comp
    ((Ideal.Quotient.mkₐ k (IsLocalRing.maximalIdeal ↥p.asValuationSubring)).comp (toPlace s hp))

/-- A function of the chart vanishes at the `k`-point of a place exactly when it vanishes at the
place. -/
theorem pointAt_eq_zero_iff {p : Place k F} (hp : p.ord s + A p = 0) (b : regularAway k A s) :
    pointAt s hp b = 0 ↔ (b : F) = 0 ∨ 0 < p.ord (b : F) := by
  change p.residueEquiv.symm (IsLocalRing.residue _ (toPlace s hp b)) = 0 ↔ _
  rw [map_eq_zero_iff _ p.residueEquiv.symm.injective]
  exact p.residue_eq_zero_iff (toPlace s hp b)

/-- The place of the `k`-point at a place is that place: `pointAt` is a section of
`pointPlace`. -/
theorem pointPlace_pointAt {p : Place k F} (hp : p.ord s + A p = 0) :
    pointPlace hA s (pointAt s hp) = p := by
  have := isDedekindDomain_regularAway hA s
  have := isFractionRing_regularAway hA s
  obtain ⟨v, hv⟩ : ∃ v, Place.ofHeightOneSpectrum v = p :=
    ⟨(heightOneSpectrumRegularAwayEquiv hA s).symm ⟨p, hp⟩,
      congrArg Subtype.val ((heightOneSpectrumRegularAwayEquiv hA s).apply_symm_apply ⟨p, hp⟩)⟩
  have hker : kerHeightOneSpectrum hA s (pointAt s hp) = v := by
    refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun b ↦ ?_)
    change pointAt s hp b = 0 ↔ b ∈ v.asIdeal
    rw [pointAt_eq_zero_iff]
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [← hv]
      exact (or_iff_right (Subtype.val_injective.ne hb)).trans
        (Place.ord_pos_iff_mem_asIdeal v hb)
  rw [pointPlace, hker, hv]

omit [Algebra.IsFunctionField k F] [CharZero k] [IsAlgClosed k] in
/-- The divisor `∑ eᵢ [zᵢ]` of a tuple of places with multiplicities, evaluated at a place: the
total multiplicity of the coordinates equal to it. -/
theorem sum_single_apply [DecidableEq (Place k F)] {N : ℕ} (z : Fin N → Place k F) (e : Fin N → ℕ)
    (p : Place k F) :
    (∑ i, Finsupp.single (z i) (e i : ℤ)) p = ∑ i with z i = p, (e i : ℤ) := by
  rw [Finsupp.finsetSum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.single_apply]

/-- **Membership in a product of powers of the maximal ideals of `k`-points of the chart, in terms
of orders**: a nonzero function `b` of the chart lies in `∏ (ker wᵢ) ^ eᵢ` exactly when at every
place `p` of the chart its order is at least the multiplicity of `p` in `∑ eᵢ [pointPlace wᵢ]`. -/
theorem mem_prod_pow_ker_iff_ord {N : ℕ} (w : Fin N → (regularAway k A s →ₐ[k] k)) (e : Fin N → ℕ)
    {b : regularAway k A s} (hb : b ≠ 0) :
    b ∈ ∏ i, RingHom.ker (w i) ^ e i ↔ ∀ p : Place k F, p.ord s + A p = 0 →
      (∑ i, Finsupp.single (pointPlace hA s (w i)) (e i : ℤ)) p ≤ p.ord (b : F) := by
  classical
  have := isDedekindDomain_regularAway hA s
  have := isFractionRing_regularAway hA s
  change _ ∈ ∏ i, (kerHeightOneSpectrum hA s (w i)).asIdeal ^ e i ↔ _
  rw [IsDedekindDomain.HeightOneSpectrum.mem_prod_pow_iff]
  simp only [Place.mem_asIdeal_pow_iff _ hb, sum_single_apply, Nat.cast_sum]
  have hcoord : ∀ (v : IsDedekindDomain.HeightOneSpectrum (regularAway k A s)) (i : Fin N),
      pointPlace hA s (w i) = Place.ofHeightOneSpectrum v ↔ kerHeightOneSpectrum hA s (w i) = v :=
    fun v i ↦ Place.ofHeightOneSpectrum_injective.eq_iff
  constructor
  · intro H p hp
    obtain ⟨v, rfl⟩ : ∃ v, Place.ofHeightOneSpectrum v = p :=
      ⟨(heightOneSpectrumRegularAwayEquiv hA s).symm ⟨p, hp⟩,
        congrArg Subtype.val ((heightOneSpectrumRegularAwayEquiv hA s).apply_symm_apply ⟨p, hp⟩)⟩
    have := H v
    simp only [hcoord]
    exact this
  · intro H v
    have := H (Place.ofHeightOneSpectrum v) ((regularAway_le_toSubalgebra_iff s).1
      (Place.le_toSubalgebra_ofHeightOneSpectrum v))
    simp only [hcoord] at this
    exact this

/-- A section `h` of `A`, read on the chart `D₊(s)` as the function `h / s`. -/
noncomputable def sectionToRegularAway (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) :
    riemannRochSpace k A →ₗ[k] regularAway k A s where
  toFun h := ⟨h / s, (mem_regularAway_iff_exists hs hs0).2
    ⟨1, h, by simp [h.2], by rw [pow_one]⟩⟩
  map_add' h h' := Subtype.ext (by simp [add_div])
  map_smul' c h := Subtype.ext (by simp [smul_div_assoc])

omit [CharZero k] [IsAlgClosed k] in
@[simp]
theorem coe_sectionToRegularAway (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0)
    (h : riemannRochSpace k A) : (sectionToRegularAway s hs hs0 h : F) = h / s :=
  rfl

/-- **A section vanishes on the divisor of a tuple of `k`-points of the chart exactly when its
function on the chart lies in the product of the powers of their maximal ideals.** -/
theorem sectionToRegularAway_mem_prod_pow_ker_iff (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0)
    {N : ℕ} (w : Fin N → (regularAway k A s →ₐ[k] k)) (e : Fin N → ℕ)
    {h : riemannRochSpace k A} (hh0 : (h : F) ≠ 0) :
    (sectionToRegularAway s hs hs0 h : regularAway k A s) ∈ ∏ i, RingHom.ker (w i) ^ e i ↔
      (h : F) ∈ riemannRochSpace k (A - ∑ i, Finsupp.single (pointPlace hA s (w i)) (e i : ℤ)) := by
  classical
  have hsA := (mem_riemannRochSpace_iff_of_ne_zero hs0).1 hs
  have hhA := (mem_riemannRochSpace_iff_of_ne_zero hh0).1 h.2
  have hdiv0 : sectionToRegularAway s hs hs0 h ≠ 0 := fun h0 ↦
    hh0 (div_eq_zero_iff.1 (congrArg Subtype.val h0) |>.resolve_right hs0)
  -- the order of `h / s` at a place of the chart
  have hord : ∀ p : Place k F, p.ord s + A p = 0 → p.ord ((h : F) / s) = p.ord h + A p := by
    intro p hp
    rw [div_eq_mul_inv, p.ord_mul hh0 (inv_ne_zero hs0), p.ord_inv]
    lia
  rw [mem_prod_pow_ker_iff_ord hA s w e hdiv0, mem_riemannRochSpace_iff_of_ne_zero hh0]
  simp only [coe_sectionToRegularAway, Finsupp.sub_apply]
  constructor
  · intro H p
    rcases eq_or_ne (p.ord s + A p) 0 with hp | hp
    · have := H p hp
      rw [hord p hp] at this
      lia
    · -- no coordinate lies at a place outside the chart
      have : (∑ i, Finsupp.single (pointPlace hA s (w i)) (e i : ℤ)) p = 0 := by
        rw [sum_single_apply]
        exact Finset.sum_eq_zero fun i hi ↦
          (hp ((Finset.mem_filter.1 hi).2 ▸ pointPlace_ord_add hA s (w i))).elim
      rw [this]
      have := hhA p
      lia
  · intro H p hp
    have := H p
    rw [hord p hp]
    lia

end Chart

/-! ### Chart-wise closed sets of tuples of places -/

section Power

variable {A : Divisor k F} {s : F}

variable (s) in
/-- The coordinate ring `O^{⊗N}` of the chart `D₊(s)ᴺ`, `O` the coordinate ring of `D₊(s)`. -/
abbrev chartPowRing (N : ℕ) : CommAlgCat k :=
  (tensorPow (op (CommAlgCat.of k (regularAway k A s))) N).unop

variable (A s) in
/-- The `k`-points of `D₊(s)ᴺ`, as tuples of places: the `j`-th place of the `k`-point `z` of
`O^{⊗N}` is the place of `z` restricted along the `j`-th coordinate inclusion `O → O^{⊗N}`. -/
noncomputable def pointPlaces (hA : 0 < Divisor.deg A) {N : ℕ}
    (z : chartPowRing (A := A) s N →ₐ[k] k) : Fin N → Place k F :=
  fun j ↦ pointPlace hA s
    (z.comp (CommAlgCat.tensorPowIncl (CommAlgCat.of k (regularAway k A s)) N j))

/-- Two `k`-points of the chart `D₊(s)ᴺ` with the same places are equal. -/
theorem pointPlaces_injective (hA : 0 < Divisor.deg A) {N : ℕ} :
    Function.Injective (pointPlaces A s hA (N := N)) := fun _ _ h ↦
  CommAlgCat.tensorPow_algHom_ext (CommAlgCat.of k (regularAway k A s)) N (T := CommAlgCat.of k k)
    fun j ↦ pointPlace_injective hA s (congrFun h j)

variable (A) in
/-- **A set of `N`-tuples of places is chart-wise closed** when on every chart `D₊(s)ᴺ`, `s` a
nonzero section of `A`, it is the set of `k`-points of a closed subset of `Spec (O^{⊗N})`. -/
def IsChartwiseClosed (hA : 0 < Divisor.deg A) {N : ℕ} (P : Set (Fin N → Place k F)) : Prop :=
  ∀ (s : F) (_ : s ∈ riemannRochSpace k A) (_ : s ≠ 0),
    ∃ Z : Set (PrimeSpectrum (chartPowRing (A := A) s N)), IsClosed Z ∧
      ∀ z : chartPowRing (A := A) s N →ₐ[k] k,
        (⟨RingHom.ker z, RingHom.ker_isPrime z⟩ : PrimeSpectrum _) ∈ Z ↔ pointPlaces A s hA z ∈ P

theorem IsChartwiseClosed.inter {hA : 0 < Divisor.deg A} {N : ℕ} {P Q : Set (Fin N → Place k F)}
    (hP : IsChartwiseClosed A hA P) (hQ : IsChartwiseClosed A hA Q) :
    IsChartwiseClosed A hA (P ∩ Q) := fun s hs hs0 ↦ by
  obtain ⟨Z, hZ, hZP⟩ := hP s hs hs0
  obtain ⟨Z', hZ', hZ'Q⟩ := hQ s hs hs0
  exact ⟨Z ∩ Z', hZ.inter hZ', fun z ↦ by rw [Set.mem_inter_iff, hZP, hZ'Q]; rfl⟩

variable (A) in
/-- **The vanishing locus**: the `N`-tuples of places `z` on which some nonzero section of `A`
vanishes with multiplicities `e`, that is, with `L(A - ∑ eᵢ [zᵢ]) ≠ 0`. -/
def vanishingLocus {N : ℕ} (e : Fin N → ℕ) : Set (Fin N → Place k F) :=
  {z | riemannRochSpace k (A - ∑ i, Finsupp.single (z i) (e i : ℤ)) ≠ ⊥}

/-- **The vanishing locus is chart-wise closed**: on `D₊(s)ᴺ` it is the degeneracy locus of the
evaluation of `L(A)` on the universal divisor `∑ eᵢ [xᵢ]` of the coordinate points, which is
closed because the universal divisor has constant rank `∑ eᵢ`; its `k`-points are read off the
fibre criterion and `sectionToRegularAway_mem_prod_pow_ker_iff`. -/
theorem isChartwiseClosed_vanishingLocus (hA : 0 < Divisor.deg A) {N : ℕ} (e : Fin N → ℕ) :
    IsChartwiseClosed A hA (vanishingLocus A e) := fun s hs hs0 ↦ by
  have := isDedekindDomain_regularAway hA s
  have := finiteType_regularAway hA s
  set O := CommAlgCat.of k (regularAway k A s)
  let x : Fin N → (regularAway k A s →ₐ[k] chartPowRing (A := A) s N) :=
    CommAlgCat.tensorPowIncl O N
  let ev := Algebra.TensorProduct.evalDivisor (sectionToRegularAway s hs hs0) x e
  refine ⟨{p | ¬ Function.Injective (ev.baseChange p.asIdeal.ResidueField)},
    Algebra.TensorProduct.isClosed_setOf_not_injective_evalDivisor_baseChange _ _ _
      (not_isField_regularAway hA s), fun z ↦ ?_⟩
  classical
  change ¬ _ ↔ riemannRochSpace k (A - ∑ i, Finsupp.single (pointPlaces A s hA z i) (e i : ℤ)) ≠ ⊥
  rw [Algebra.TensorProduct.injective_evalDivisor_baseChange_iff _ _ _ z _ rfl,
    Submodule.ne_bot_iff]
  constructor
  · intro H
    push Not at H
    obtain ⟨h, hmem, hh0⟩ := H
    have hh0' : (h : F) ≠ 0 := fun h0 ↦ hh0 (Subtype.ext h0)
    exact ⟨h, (sectionToRegularAway_mem_prod_pow_ker_iff hA s hs hs0 _ e hh0').1 hmem, hh0'⟩
  · rintro ⟨h, hmem, hh0⟩ H
    have hhA : h ∈ riemannRochSpace k A :=
      riemannRochSpace_mono (by
        refine Finsupp.le_def.2 fun p ↦ ?_
        rw [Finsupp.sub_apply, sum_single_apply]
        have : 0 ≤ ∑ i with pointPlaces A s hA z i = p, (e i : ℤ) :=
          Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
        lia) hmem
    exact hh0 (congrArg Subtype.val (H ⟨h, hhA⟩
      ((sectionToRegularAway_mem_prod_pow_ker_iff hA s hs hs0 _ e hh0).2 hmem)))

end Power

/-! ### Closed points of the closure -/

section Closure

variable {A : Divisor k F} (hA : 2 * genus k F + 1 ≤ Divisor.deg A) {N : ℕ}

include hA in
theorem deg_pos_of_le_deg : 0 < Divisor.deg A := by
  have := genus_nonneg (k := k) (F := F)
  lia

variable (A) in
/-- **The closed points of `Xᴺ` whose tuple of places lies in `P`**, as a set of points. -/
noncomputable def tuplePoints (P : Set (Fin N → Place k F)) :
    Set (tensorPow (curveOver k A) N).left :=
  Subtype.val '' (closedPointsCurvePowEquiv hA N ⁻¹' P)

theorem mem_tuplePoints_iff {P : Set (Fin N → Place k F)}
    {x : (tensorPow (curveOver k A) N).left} :
    x ∈ tuplePoints A hA P ↔
      ∃ hx : x ∈ closedPoints (tensorPow (curveOver k A) N).left,
        closedPointsCurvePowEquiv hA N ⟨x, hx⟩ ∈ P := by
  constructor
  · rintro ⟨⟨x, hx⟩, hxP, rfl⟩
    exact ⟨hx, hxP⟩
  · rintro ⟨hx, hxP⟩
    exact ⟨⟨x, hx⟩, hxP, rfl⟩

theorem tuplePoints_subset_closedPoints (P : Set (Fin N → Place k F)) :
    tuplePoints A hA P ⊆ closedPoints (tensorPow (curveOver k A) N).left := fun _ hx ↦
  ((mem_tuplePoints_iff hA).1 hx).1

theorem tuplePoints_inter (P Q : Set (Fin N → Place k F)) :
    tuplePoints A hA (P ∩ Q) = tuplePoints A hA P ∩ tuplePoints A hA Q := by
  rw [tuplePoints, Set.preimage_inter, Set.image_inter Subtype.val_injective]
  rfl

variable {s : F}

omit [CharZero k] [IsAlgClosed k] in
/-- The chart `D₊(s)ᴺ`, as a morphism of schemes out of `Spec` of its coordinate ring `O^{⊗N}`
(`FunctionField.chartPow`, whose source is `Spec` of that ring up to the identifications inside
`AlgebraicGeometry.algSpec`). -/
noncomputable def chartPowLeft (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) (N : ℕ) :
    Spec (.of (chartPowRing (A := A) s N)) ⟶ (tensorPow (curveOver k A) N).left :=
  (chartPow hs hs0 N).left

omit [CharZero k] [IsAlgClosed k] in
theorem isOpenEmbedding_chartPowLeft (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0) (N : ℕ) :
    Topology.IsOpenEmbedding (chartPowLeft hs hs0 N) :=
  (chartPow hs hs0 N).left.isOpenEmbedding

/-- **The `k`-points of the chart `D₊(s)ᴺ` go to the tuples of their places**: the closed point
of `Xᴺ` at the kernel of `z : O^{⊗N} → k` has the places `pointPlaces z`. -/
theorem closedPointsCurvePowEquiv_chartPowLeft_ker (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0)
    (z : chartPowRing (A := A) s N →ₐ[k] k)
    (hz : chartPowLeft hs hs0 N ⟨RingHom.ker z, RingHom.ker_isPrime z⟩ ∈
      closedPoints (tensorPow (curveOver k A) N).left) :
    closedPointsCurvePowEquiv hA N ⟨_, hz⟩ = pointPlaces A s (deg_pos_of_le_deg hA) z := by
  funext j
  refine toProjectiveSpectrum_injective hA ?_
  rw [toProjectiveSpectrum_closedPointsCurvePowEquiv_apply]
  set pt : PrimeSpectrum (chartPowRing (A := A) s N) := ⟨RingHom.ker z, RingHom.ker_isPrime z⟩
  change (chartPow hs hs0 N ≫ tensorPowProj (curveOver k A) N j).left pt = _
  rw [chartPow_tensorPowProj]
  change chartιLeft hs hs0 (((algSpec (.of k)).map
    (tensorPowProj (op (CommAlgCat.of k (regularAway k A s))) N j)).left pt) = _
  -- the `j`-th coordinate of the point `ker z` is the point `ker (z ∘ xⱼ)`
  have hpt : ((algSpec (.of k)).map
      (tensorPowProj (op (CommAlgCat.of k (regularAway k A s))) N j)).left pt =
      (⟨(kerHeightOneSpectrum (deg_pos_of_le_deg hA) s
        (z.comp (CommAlgCat.tensorPowIncl (CommAlgCat.of k (regularAway k A s)) N j))).asIdeal,
        (kerHeightOneSpectrum _ s _).isPrime⟩ : PrimeSpectrum (regularAway k A s)) :=
    PrimeSpectrum.ext (RingHom.comap_ker _ _)
  rw [hpt, chartιLeft_apply hA hs hs0]
  rfl

include hA in
/-- The point of `Xᴺ` at a `k`-point of the chart `D₊(s)ᴺ` is closed: it is the closed point of
`Xᴺ` with the places of the `k`-point. -/
theorem chartPowLeft_ker_mem_closedPoints (hs : s ∈ riemannRochSpace k A) (hs0 : s ≠ 0)
    (z : chartPowRing (A := A) s N →ₐ[k] k) :
    chartPowLeft hs hs0 N ⟨RingHom.ker z, RingHom.ker_isPrime z⟩ ∈
      closedPoints (tensorPow (curveOver k A) N).left := by
  have hA0 := deg_pos_of_le_deg hA
  have := finiteType_regularAway hA0 s
  -- the closed point of `Xᴺ` with the places of `z` lies in the chart, at a closed point
  set y := (closedPointsCurvePowEquiv hA N).symm (pointPlaces A s hA0 z) with hy
  have hmem := mem_range_chartPow_of_forall_ord hA hs hs0 y (by
    intro i
    rw [hy, Equiv.apply_symm_apply]
    have := pointPlace_ord_add hA0 s
      (z.comp (CommAlgCat.tensorPowIncl (CommAlgCat.of k (regularAway k A s)) N i))
    change (pointPlaces A s hA0 z i).ord s + A (pointPlaces A s hA0 z i) = 0 at this
    lia)
  change (y : (tensorPow (curveOver k A) N).left) ∈ Set.range (chartPowLeft hs hs0 N) at hmem
  obtain ⟨pt, hpt⟩ := hmem
  have hyc : chartPowLeft hs hs0 N pt ∈ closedPoints (tensorPow (curveOver k A) N).left := by
    rw [hpt]; exact y.2
  have hpt_closed : IsClosed ({pt} : Set (PrimeSpectrum (chartPowRing (A := A) s N))) :=
    preimage_closedPoints_subset (isOpenEmbedding_chartPowLeft hs hs0 N).injective
      (isOpenEmbedding_chartPowLeft hs hs0 N).continuous hyc
  obtain ⟨z', hz'⟩ := PrimeSpectrum.exists_algHom_ker_eq_of_isClosed_singleton k pt hpt_closed
  have hpz : pt = ⟨RingHom.ker z', RingHom.ker_isPrime z'⟩ := PrimeSpectrum.ext hz'.symm
  subst hpz
  have h1 := closedPointsCurvePowEquiv_chartPowLeft_ker hA hs hs0 z' hyc
  have h2 : pointPlaces A s hA0 z' = pointPlaces A s hA0 z := by
    rw [← h1]
    refine (congrArg (closedPointsCurvePowEquiv hA N) (Subtype.ext hpt :
      (⟨_, hyc⟩ : closedPoints (tensorPow (curveOver k A) N).left) = y)).trans ?_
    rw [hy, Equiv.apply_symm_apply]
  rw [← pointPlaces_injective hA0 h2]
  exact hyc

/-- **For a chart-wise closed set of tuples, the closed points of the closure are the set**: the
closure of `tuplePoints P` is the closed subset of `Xᴺ` that `P` describes chart by chart. -/
theorem closure_tuplePoints_inter_closedPoints {P : Set (Fin N → Place k F)}
    (hP : IsChartwiseClosed A (deg_pos_of_le_deg hA) P) :
    closure (tuplePoints A hA P) ∩ closedPoints (tensorPow (curveOver k A) N).left =
      tuplePoints A hA P := by
  have hA0 := deg_pos_of_le_deg hA
  refine closure_inter_closedPoints_eq_self
    (fun i : {s : F // s ∈ riemannRochSpace k A ∧ s ≠ 0} ↦ Set.range (chartPowLeft i.2.1 i.2.2 N))
    (fun i ↦ (isOpenEmbedding_chartPowLeft i.2.1 i.2.2 N).isOpenMap.isOpen_range)
    (fun x hx ↦ ?_) (tuplePoints_subset_closedPoints hA P) fun i ↦ ?_
  · obtain ⟨s, hs, hs0, hmem⟩ := exists_mem_range_chartPow hA ⟨x, hx⟩
    exact Set.mem_iUnion.2 ⟨⟨s, hs, hs0⟩, hmem⟩
  · obtain ⟨s, hs, hs0⟩ := i
    obtain ⟨Z, hZ, hZP⟩ := hP s hs hs0
    set ι := chartPowLeft hs hs0 N
    have hemb := isOpenEmbedding_chartPowLeft hs hs0 N
    have := finiteType_regularAway hA0 s
    obtain ⟨T, hT, hTZ⟩ := hemb.isInducing.image_eq_isClosed_inter_range hZ
    refine ⟨T, hT, Set.ext fun y ↦ ⟨fun ⟨⟨hyT, hyU⟩, hyc⟩ ↦ ?_, fun ⟨hyW, hyU⟩ ↦ ?_⟩⟩
    -- a closed point of the chart is the kernel of a `k`-point
    · obtain ⟨p, rfl⟩ := hyU
      have hp : IsClosed ({p} : Set (PrimeSpectrum (chartPowRing (A := A) s N))) :=
        preimage_closedPoints_subset hemb.injective hemb.continuous hyc
      obtain ⟨z, hz⟩ := PrimeSpectrum.exists_algHom_ker_eq_of_isClosed_singleton k p hp
      have hpz : p = ⟨RingHom.ker z, RingHom.ker_isPrime z⟩ := PrimeSpectrum.ext hz.symm
      have hpZ : p ∈ Z := by
        have : ι p ∈ ι '' Z := hTZ ▸ ⟨hyT, p, rfl⟩
        obtain ⟨p', hp', hpp'⟩ := this
        exact hemb.injective hpp' ▸ hp'
      refine ⟨(mem_tuplePoints_iff hA).2 ⟨hyc, ?_⟩, p, rfl⟩
      subst hpz
      rw [closedPointsCurvePowEquiv_chartPowLeft_ker hA hs hs0 z hyc]
      exact (hZP z).1 hpZ
    · obtain ⟨p, rfl⟩ := hyU
      obtain ⟨hyc, hyP⟩ := (mem_tuplePoints_iff hA).1 hyW
      have hp : IsClosed ({p} : Set (PrimeSpectrum (chartPowRing (A := A) s N))) :=
        preimage_closedPoints_subset hemb.injective hemb.continuous hyc
      obtain ⟨z, hz⟩ := PrimeSpectrum.exists_algHom_ker_eq_of_isClosed_singleton k p hp
      have hpz : p = ⟨RingHom.ker z, RingHom.ker_isPrime z⟩ := PrimeSpectrum.ext hz.symm
      subst hpz
      rw [closedPointsCurvePowEquiv_chartPowLeft_ker hA hs hs0 z hyc] at hyP
      have : ι ⟨RingHom.ker z, RingHom.ker_isPrime z⟩ ∈ T ∩ Set.range ι :=
        (Set.ext_iff.1 hTZ _).1 ⟨_, (hZP z).2 hyP, rfl⟩
      exact ⟨⟨this.1, this.2⟩, hyc⟩

end Closure

/-! ### The incidence of the count -/

section Incidence

variable {A : Divisor k F}

/-- **The incidence of the count**: `nB + R ∼ A ∼ R + D`, for the effective divisors `B`, `R` and
`D` of the tuples `b`, `r` and `d`. When it holds, `D ∼ nB`. -/
def IsIncidence (A : Divisor k F) (n : ℕ) {g : ℕ} (b r : Fin g → Place k F)
    (d : Fin (n * g) → Place k F) : Prop :=
  Pic.mk k F (n • sumPlaces b + sumPlaces r) = Pic.mk k F A ∧
    Pic.mk k F (sumPlaces r + sumPlaces d) = Pic.mk k F A

/-- The multiplicities of the first condition of the incidence: `n` on the `g` coordinates of `b`,
one on those of `r`, none on those of `d`. -/
def incidenceMult₁ (n g : ℕ) : Fin (g + g + n * g) → ℕ :=
  Fin.append (Fin.append (fun _ ↦ n) fun _ ↦ 1) fun _ ↦ 0

/-- The multiplicities of the second condition: none on `b`, one on `r` and on `d`. -/
def incidenceMult₂ (n g : ℕ) : Fin (g + g + n * g) → ℕ :=
  Fin.append (Fin.append (fun _ ↦ 0) fun _ ↦ 1) fun _ ↦ 1

/-- The total multiplicity of the first condition, `deg (nB + R) = ng + g`. -/
theorem sum_incidenceMult₁ (n g : ℕ) : ∑ i, incidenceMult₁ n g i = n * g + g := by
  simp only [incidenceMult₁, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, add_zero]
  ring

/-- The total multiplicity of the second condition, `deg (R + D) = g + ng`. -/
theorem sum_incidenceMult₂ (n g : ℕ) : ∑ i, incidenceMult₂ n g i = g + n * g := by
  simp only [incidenceMult₂, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, mul_zero, zero_add]

variable (A) in
/-- **The incidence as a chart-wise closed set of tuples**: the tuples `(b, r, d)` in `X^{g+g+ng}`
on which some section of `A` vanishes on `nB + R` and some section vanishes on `R + D`. -/
def incidenceLocus (n g : ℕ) : Set (Fin (g + g + n * g) → Place k F) :=
  vanishingLocus A (incidenceMult₁ n g) ∩ vanishingLocus A (incidenceMult₂ n g)

theorem isChartwiseClosed_incidenceLocus (hA : 0 < Divisor.deg A) (n g : ℕ) :
    IsChartwiseClosed A hA (incidenceLocus A n g) :=
  IsChartwiseClosed.inter (isChartwiseClosed_vanishingLocus hA _)
    (isChartwiseClosed_vanishingLocus hA _)

omit [CharZero k] in
/-- The degree of the divisor of a tuple of places with multiplicities is the total multiplicity:
every place has degree one. -/
theorem deg_sum_single {N : ℕ} (z : Fin N → Place k F) (e : Fin N → ℕ) :
    Divisor.deg (∑ i, Finsupp.single (z i) (e i : ℤ)) = ∑ i, (e i : ℤ) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Divisor.deg_single, Place.degree_eq_one, Nat.cast_one,
    mul_one]

omit [IsAlgClosed k] in
/-- **A section of `A` vanishing on a divisor of degree `deg A` has exactly that divisor of
zeros**: for `E` of degree `deg A`, `L(A - E) ≠ 0` exactly when `E ∼ A`. -/
theorem riemannRochSpace_sub_ne_bot_iff_mk_eq {E : Divisor k F}
    (hdeg : Divisor.deg E = Divisor.deg A) :
    riemannRochSpace k (A - E) ≠ ⊥ ↔ Pic.mk k F E = Pic.mk k F A := by
  rw [Submodule.ne_bot_iff, Pic.mk_eq_mk_iff]
  constructor
  · rintro ⟨h, hh, hh0⟩
    refine ⟨h, hh0, ?_⟩
    -- `A + div h - E ≥ 0` has degree zero, so it vanishes
    have h0 : A + divisor k h - E = 0 := by
      refine Divisor.eq_zero_of_nonneg_of_deg_nonpos (Finsupp.le_def.2 fun p ↦ ?_) ?_
      · have := (mem_riemannRochSpace_iff_of_ne_zero hh0).1 hh p
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, Finsupp.add_apply,
          divisor_apply, Finsupp.sub_apply] at this ⊢
        lia
      · rw [map_sub, map_add, deg_divisor, hdeg]
        lia
    rw [sub_eq_zero] at h0
    rw [← h0]
    abel
  · rintro ⟨h, hh0, hh⟩
    refine ⟨h, (mem_riemannRochSpace_iff_of_ne_zero hh0).2 fun p ↦ ?_, hh0⟩
    have := congrArg (· p) hh
    simp only [divisor_apply, Finsupp.sub_apply] at this
    rw [Finsupp.sub_apply]
    lia

omit [Algebra.IsFunctionField k F] [CharZero k] [IsAlgClosed k] in
/-- The divisor of the tuple `(b, r, d)` with the multiplicities of the first condition is
`nB + R`. -/
theorem sum_single_append_incidenceMult₁ {n g : ℕ} (b r : Fin g → Place k F)
    (d : Fin (n * g) → Place k F) :
    ∑ i, Finsupp.single (Fin.append (Fin.append b r) d i) (incidenceMult₁ n g i : ℤ) =
      n • sumPlaces b + sumPlaces r := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [incidenceMult₁, Fin.append_left, Fin.append_right, Nat.cast_one, Nat.cast_zero,
    Finsupp.single_zero, Finset.sum_const_zero, add_zero, sumPlaces, Finset.smul_sum,
    Finsupp.smul_single, nsmul_eq_mul, mul_one]

omit [Algebra.IsFunctionField k F] [CharZero k] [IsAlgClosed k] in
/-- The divisor of the tuple `(b, r, d)` with the multiplicities of the second condition is
`R + D`. -/
theorem sum_single_append_incidenceMult₂ {n g : ℕ} (b r : Fin g → Place k F)
    (d : Fin (n * g) → Place k F) :
    ∑ i, Finsupp.single (Fin.append (Fin.append b r) d i) (incidenceMult₂ n g i : ℤ) =
      sumPlaces r + sumPlaces d := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [incidenceMult₂, Fin.append_left, Fin.append_right, Nat.cast_one, Nat.cast_zero,
    Finsupp.single_zero, Finset.sum_const_zero, zero_add, sumPlaces]

/-- **The incidence locus is the incidence**, when `deg A = ng + g`: for `(b, r, d)` read as one
tuple, the two vanishing conditions are `nB + R ∼ A` and `R + D ∼ A`, since both divisors have the
degree of `A`. -/
theorem append_mem_incidenceLocus_iff {n g : ℕ} (hdeg : Divisor.deg A = n * g + g)
    (b r : Fin g → Place k F) (d : Fin (n * g) → Place k F) :
    Fin.append (Fin.append b r) d ∈ incidenceLocus A n g ↔ IsIncidence A n b r d := by
  change riemannRochSpace k (A - _) ≠ ⊥ ∧ riemannRochSpace k (A - _) ≠ ⊥ ↔ IsIncidence A n b r d
  rw [IsIncidence, sum_single_append_incidenceMult₁, sum_single_append_incidenceMult₂,
    riemannRochSpace_sub_ne_bot_iff_mk_eq, riemannRochSpace_sub_ne_bot_iff_mk_eq]
  · rw [map_add, deg_sumPlaces, deg_sumPlaces, hdeg]
    simp only [Fintype.card_fin]
    push_cast; ring
  · rw [map_add, map_nsmul, deg_sumPlaces, deg_sumPlaces, hdeg]
    simp only [Fintype.card_fin, nsmul_eq_mul]

end Incidence

/-! ### The projection to the last coordinates -/

section Projection

variable {A : Divisor k F} (hA : 2 * genus k F + 1 ≤ Divisor.deg A) {M N : ℕ}

/-- The places of the image of a closed point of `Xᴺ` under the projection along `ι : Fin M → Fin N`
are its places reindexed by `ι`. -/
theorem closedPointsCurvePowEquiv_tensorPowProjMap_left (ι : Fin M → Fin N)
    (z : closedPoints (tensorPow (curveOver k A) N).left) (l : Fin M) :
    closedPointsCurvePowEquiv hA M ⟨(tensorPowProjMap (curveOver k A) ι).left z,
      have := locallyOfFiniteType_curveOver_hom hA
      left_apply_mem_closedPoints (tensorPowProjMap (curveOver k A) ι) z.2⟩ l =
      closedPointsCurvePowEquiv hA N z (ι l) := by
  have := locallyOfFiniteType_curveOver_hom hA
  change (placeEquivClosedPoints hA).symm (closedPointsTensorPowEquiv (curveOver k A) M ⟨_, _⟩ l) =
    (placeEquivClosedPoints hA).symm (closedPointsTensorPowEquiv (curveOver k A) N z (ι l))
  rw [closedPointsTensorPowEquiv_tensorPowProjMap_left]

include hA in
/-- **The projection of a power of the curve onto some of its coordinates is a closed map**: the
powers are proper over `k`. -/
theorem isClosedMap_tensorPowProjMap_left (ι : Fin M → Fin N) :
    IsClosedMap (tensorPowProjMap (curveOver k A) ι).left :=
  have := isProper_curveOver_hom hA
  isClosedMap_left_of_isProper _

/-- **A closed point in the image of the closure of a chart-wise closed set is the image of a point
of the set**: the fibre over it in the closure is a nonempty closed subset of the compact space
`Xᴺ`, so it contains a closed point, and the closed points of the closure are the set. -/
theorem exists_mem_tuplePoints_of_mem_image_closure {P : Set (Fin N → Place k F)}
    (hP : IsChartwiseClosed A (deg_pos_of_le_deg hA) P) (ι : Fin M → Fin N)
    {d : (tensorPow (curveOver k A) M).left} (hd : d ∈ closedPoints _)
    (h : d ∈ (tensorPowProjMap (curveOver k A) ι).left '' closure (tuplePoints A hA P)) :
    ∃ z ∈ tuplePoints A hA P, (tensorPowProjMap (curveOver k A) ι).left z = d := by
  have := isProper_curveOver_hom hA
  have : CompactSpace (tensorPow (curveOver k A) N).left := compactSpace_of_isProper _
  obtain ⟨y, hy, rfl⟩ := h
  -- the fibre over `d` inside the closure contains a closed point
  obtain ⟨w, ⟨hwd, hw⟩, hwc⟩ :=
    ((hd.preimage (tensorPowProjMap (curveOver k A) ι).left.continuous).inter
      isClosed_closure).exists_closed_singleton ⟨y, rfl, hy⟩
  exact ⟨w, (closure_tuplePoints_inter_closedPoints hA hP).le ⟨hw, hwc⟩, hwd⟩

end Projection

end FunctionField
