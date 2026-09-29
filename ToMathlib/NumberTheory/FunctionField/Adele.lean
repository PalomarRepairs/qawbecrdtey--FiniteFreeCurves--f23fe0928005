module

public import ToMathlib.LinearAlgebra.Isomorphisms
public import ToMathlib.NumberTheory.FunctionField.RiemannRoch

@[expose] public section

/-!
# Adeles of a function field, and the index of speciality

Destined for a new file `Mathlib/NumberTheory/FunctionField/Adele.lean`, above
`Mathlib/NumberTheory/FunctionField/RiemannRoch.lean`. Being a new file it costs no import of an
existing one, and nothing beyond `RiemannRoch.lean`:
`Mathlib/LinearAlgebra/Isomorphisms.lean`, where `LinearMap.rangeEquivQuotientMapKer` is to go,
is already among its transitive imports.

The adeles here are Weil's *repartitions* (Stichtenoth I.5.1): a family `(α_p)` of elements of
`F` itself, one for each place, almost all of which are regular. No completion is taken and no
topology is used, so the whole construction is a subalgebra of a product of copies of `F`.

* `FunctionField.adeleSpace`: the adele space `A_F`, a subalgebra of `∀ p, F`;
* `FunctionField.coordMap`, `FunctionField.diagMap`, `FunctionField.principalAdeles`: the
  components of an adele, the principal (diagonal) adele of a function, and the subspace of
  principal adeles;
* `FunctionField.adeleSubspace`: `A_F(D)`, the adeles whose poles are bounded by `D`, cut out by
  the local conditions `FunctionField.Place.poleSpace`;
* `FunctionField.adeleSubspaceSup`: `A_F(D) + F`, and `FunctionField.speciality`, the **index of
  speciality** `i(D)`, the dimension of `A_F/(A_F(D) + F)`;
* `FunctionField.finrank_range_adeleStepMap`: **the one step of the theory**, the dimension of
  the image of `A_F(D + p)` in `A_F/(A_F(D) + F)`, which is `deg p - (ℓ(D + p) - ℓ(D))`. It is
  computed by comparing two maps out of `A_F(D + p)`: the residue at `p`, which is onto the
  residue field with kernel `A_F(D)`, and the passage to the quotient, whose kernel is the sum
  of `A_F(D)` and the principal adeles of `L(D + p)`;
* `FunctionField.adeleSubspaceSup_eq_top`: `A_F(D) + F` is everything
  as soon as `deg D - ℓ(D)` attains its maximum `g - 1`, because every adele is bounded by some
  divisor and each further step is trivial;
* `FunctionField.speciality_eq`: **the index of speciality is `ℓ(D) - deg D - 1 + g`**
  (Stichtenoth I.5.4), and `FunctionField.finiteDimensional_quotient_adeleSubspaceSup`.

The point of all this is the sharp form of Riemann–Roch, which is in
`Mathlib/NumberTheory/FunctionField/Differential.lean`: a Weil differential is a functional on
`A_F` vanishing on `A_F(D) + F` for some `D`, so the space of those has dimension `i(D)`.
-/

open Module

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

/-- Every function is regular at all but finitely many places. -/
theorem Place.eventually_mem (x : F) : ∀ᶠ p : Place k F in Filter.cofinite, x ∈ p := by
  refine Filter.eventually_cofinite.2 ((Place.finite_setOf_ord_ne_zero x).subset fun p hp ↦ ?_)
  have hp' : x ∉ p := hp
  change p.ord x ≠ 0
  exact fun h ↦ hp' (p.ord_nonneg_iff.1 h.ge)

variable (k F) in
/-- **The adele space of `F/k`**, in Weil's sense of repartitions (Stichtenoth I.5.1): families
`(α_p)` of elements of `F`, indexed by the places, that are regular at all but finitely many
places. It is a subalgebra of the product, and `F` sits inside it diagonally
(`FunctionField.diagMap`). -/
def adeleSpace : Subalgebra F (∀ _ : Place k F, F) where
  carrier := {α | ∀ᶠ p : Place k F in Filter.cofinite, α p ∈ p}
  mul_mem' := by
    intro a b ha hb
    have ha' : ∀ᶠ p : Place k F in Filter.cofinite, a p ∈ p := ha
    have hb' : ∀ᶠ p : Place k F in Filter.cofinite, b p ∈ p := hb
    change ∀ᶠ p : Place k F in Filter.cofinite, a p * b p ∈ p
    filter_upwards [ha', hb'] with p hp hq using mul_mem hp hq
  one_mem' := by
    change ∀ᶠ p : Place k F in Filter.cofinite, (1 : F) ∈ p
    exact Filter.Eventually.of_forall fun p ↦ one_mem p
  add_mem' := by
    intro a b ha hb
    have ha' : ∀ᶠ p : Place k F in Filter.cofinite, a p ∈ p := ha
    have hb' : ∀ᶠ p : Place k F in Filter.cofinite, b p ∈ p := hb
    change ∀ᶠ p : Place k F in Filter.cofinite, a p + b p ∈ p
    filter_upwards [ha', hb'] with p hp hq using add_mem hp hq
  zero_mem' := by
    change ∀ᶠ p : Place k F in Filter.cofinite, (0 : F) ∈ p
    exact Filter.Eventually.of_forall fun p ↦ zero_mem p
  algebraMap_mem' x := by
    change ∀ᶠ p : Place k F in Filter.cofinite, x ∈ p
    exact Place.eventually_mem x

theorem mem_adeleSpace_iff {α : ∀ _ : Place k F, F} :
    α ∈ adeleSpace k F ↔ ∀ᶠ p : Place k F in Filter.cofinite, α p ∈ p := Iff.rfl

/-- The `p`-component of an adele. -/
def coordMap (p : Place k F) : ↥(adeleSpace k F) →ₗ[k] F where
  toFun α := (α : ∀ _ : Place k F, F) p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coordMap_apply (p : Place k F) (α : ↥(adeleSpace k F)) :
    coordMap p α = (α : ∀ _ : Place k F, F) p := rfl

variable (k F) in
/-- The principal adele of a function: the constant family. -/
def diagMap : F →ₗ[k] ↥(adeleSpace k F) where
  toFun x := ⟨fun _ ↦ x, mem_adeleSpace_iff.2 (Place.eventually_mem x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordMap_diagMap (x : F) (p : Place k F) : coordMap p (diagMap k F x) = x := rfl

@[simp]
theorem diagMap_mul (x y : F) : diagMap k F (x * y) = diagMap k F x * diagMap k F y := rfl

@[simp]
theorem diagMap_one : diagMap k F (1 : F) = 1 := rfl

variable (k F) in
/-- The subspace of principal adeles: `F`, embedded diagonally. -/
def principalAdeles : Submodule k ↥(adeleSpace k F) := LinearMap.range (diagMap k F)

/-- `A_F(D)`: the adeles whose pole at each place `p` is bounded by `D p`. -/
def adeleSubspace (D : Divisor k F) : Submodule k ↥(adeleSpace k F) :=
  ⨅ p : Place k F, (p.poleSpace (D p)).comap (coordMap p)

theorem mem_adeleSubspace_iff {D : Divisor k F} {α : ↥(adeleSpace k F)} :
    α ∈ adeleSubspace D ↔ ∀ p : Place k F, coordMap p α ∈ p.poleSpace (D p) := by
  simp [adeleSubspace, Submodule.mem_iInf]

theorem adeleSubspace_mono {D D' : Divisor k F} (h : D ≤ D') :
    adeleSubspace D ≤ adeleSubspace D' := fun _ hα ↦
  mem_adeleSubspace_iff.2 fun p ↦
    p.poleSpace_mono (Finsupp.le_def.1 h p) (mem_adeleSubspace_iff.1 hα p)

/-- **A principal adele is bounded by `D` exactly when its function lies in `L(D)`.** -/
theorem diagMap_mem_adeleSubspace_iff {D : Divisor k F} {x : F} :
    diagMap k F x ∈ adeleSubspace D ↔ x ∈ riemannRochSpace k D := by
  rw [mem_adeleSubspace_iff]
  simp only [coordMap_diagMap, Place.mem_poleSpace_iff, mem_riemannRochSpace_iff]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  simp only [hx, false_or]
  constructor <;> intro h p <;> have := h p <;> lia

/-- Every adele is bounded by some divisor: that is what the restricted product means. -/
theorem exists_mem_adeleSubspace (α : ↥(adeleSpace k F)) :
    ∃ D : Divisor k F, α ∈ adeleSubspace D := by
  have hfin : {p : Place k F | coordMap p α ∉ p}.Finite :=
    Filter.eventually_cofinite.1 (mem_adeleSpace_iff.1 α.2)
  refine ⟨Finsupp.onFinset hfin.toFinset (fun p ↦ max (-p.ord (coordMap p α)) 0) ?_,
    mem_adeleSubspace_iff.2 fun p ↦ ?_⟩
  · intro p hp
    rw [Set.Finite.mem_toFinset]
    change coordMap p α ∉ p
    rw [← p.ord_neg_iff]
    by_contra h
    exact hp (max_eq_right (by lia))
  · refine Or.inr ?_
    rw [Finsupp.onFinset_apply]
    have := le_max_left (-p.ord (coordMap p α)) 0
    lia

variable (k F) in
/-- `A_F(D) + F`, the subspace the index of speciality measures the codimension of. -/
def adeleSubspaceSup (D : Divisor k F) : Submodule k ↥(adeleSpace k F) :=
  adeleSubspace D ⊔ principalAdeles k F

theorem adeleSubspace_le_adeleSubspaceSup (D : Divisor k F) :
    adeleSubspace D ≤ adeleSubspaceSup k F D := le_sup_left

theorem principalAdeles_le_adeleSubspaceSup (D : Divisor k F) :
    principalAdeles k F ≤ adeleSubspaceSup k F D := le_sup_right

theorem adeleSubspaceSup_mono {D D' : Divisor k F} (h : D ≤ D') :
    adeleSubspaceSup k F D ≤ adeleSubspaceSup k F D' :=
  sup_le_sup_right (adeleSubspace_mono h) _

variable (k F) in
/-- **The index of speciality** `i(D)` (Stichtenoth I.5.4): the dimension of `A_F/(A_F(D) + F)`.
It is `ℓ(D) - deg D - 1 + g` (`FunctionField.speciality_eq`). -/
noncomputable def speciality (D : Divisor k F) : ℕ :=
  finrank k (↥(adeleSpace k F) ⧸ adeleSubspaceSup k F D)

/-! ### The residue map on adeles -/

/-- The `p`-component of an adele bounded by `D`, as a map into the local space at `p`. The
index is given as a hypothesis so that `D p` may be presented in whatever form is at hand. -/
def coordMapOn (D : Divisor k F) (p : Place k F) {n : ℤ} (hn : D p = n) :
    ↥(adeleSubspace D) →ₗ[k] ↥(p.poleSpace n) :=
  (coordMap p).restrict fun α hα ↦ by
    rw [← hn]; exact mem_adeleSubspace_iff.1 hα p

@[simp]
theorem coe_coordMapOn (D : Divisor k F) (p : Place k F) {n : ℤ} (hn : D p = n)
    (α : ↥(adeleSubspace D)) :
    (coordMapOn D p hn α : F) = coordMap p (α : ↥(adeleSpace k F)) := rfl

theorem surjective_coordMapOn (D : Divisor k F) (p : Place k F) {n : ℤ} (hn : D p = n) :
    Function.Surjective (coordMapOn D p hn) := by
  classical
  rintro ⟨x, hx⟩
  have hmemA : (Pi.single p x : ∀ _ : Place k F, F) ∈ adeleSpace k F := by
    refine mem_adeleSpace_iff.2 (Filter.eventually_cofinite.2
      ((Set.finite_singleton p).subset fun q hq ↦ ?_))
    have hq' : (Pi.single p x : ∀ _ : Place k F, F) q ∉ q := hq
    change q = p
    by_contra hqp
    exact hq' (by rw [Pi.single_eq_of_ne hqp]; exact zero_mem q)
  refine ⟨⟨⟨Pi.single p x, hmemA⟩, mem_adeleSubspace_iff.2 fun q ↦ ?_⟩, Subtype.ext ?_⟩
  · change (Pi.single p x : ∀ _ : Place k F, F) q ∈ q.poleSpace (D q)
    rcases eq_or_ne q p with rfl | hqp
    · rw [Pi.single_eq_same, hn]
      exact hx
    · rw [Pi.single_eq_of_ne hqp]
      exact Submodule.zero_mem _
  · change (Pi.single p x : ∀ _ : Place k F, F) p = x
    rw [Pi.single_eq_same]

/-- The residue map at `p` on the adeles bounded by `D + p`: read the `p`-component and apply
`FunctionField.Place.residueMap`. It is onto the residue field of `p`, and its kernel is
`A_F(D)`. -/
noncomputable def adeleResidueMap (D : Divisor k F) (p : Place k F) {u : F} (hu0 : u ≠ 0)
    (hu : p.ord u = D p + 1) :
    ↥(adeleSubspace (D + Finsupp.single p 1 : Divisor k F)) →ₗ[k]
      IsLocalRing.ResidueField ↥p.asValuationSubring :=
  p.residueMap hu0 hu ∘ₗ coordMapOn (D + Finsupp.single p 1) p (by simp)

theorem surjective_adeleResidueMap (D : Divisor k F) (p : Place k F) {u : F} (hu0 : u ≠ 0)
    (hu : p.ord u = D p + 1) : Function.Surjective (adeleResidueMap D p hu0 hu) :=
  (p.surjective_residueMap hu0 hu).comp (surjective_coordMapOn _ _ _)

theorem ker_adeleResidueMap (D : Divisor k F) (p : Place k F) {u : F} (hu0 : u ≠ 0)
    (hu : p.ord u = D p + 1) :
    LinearMap.ker (adeleResidueMap D p hu0 hu)
      = (adeleSubspace D).comap (adeleSubspace (D + Finsupp.single p 1)).subtype := by
  ext α
  rw [adeleResidueMap, LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
    p.ker_residueMap, Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.subtype_apply, coe_coordMapOn]
  refine ⟨fun h ↦ mem_adeleSubspace_iff.2 fun q ↦ ?_, fun h ↦ mem_adeleSubspace_iff.1 h p⟩
  rcases eq_or_ne q p with rfl | hqp
  · exact h
  · have hq := mem_adeleSubspace_iff.1 α.2 q
    rwa [show (D + Finsupp.single p 1 : Divisor k F) q = D q from by simp [hqp]] at hq

/-- The principal adele of a function of `L(D + p)`, seen inside `A_F(D + p)`, has the same
residue at `p` as the function itself. -/
theorem adeleResidueMap_diagMap (D : Divisor k F) (p : Place k F) {u : F} (hu0 : u ≠ 0)
    (hu : p.ord u = D p + 1) (x : ↥(riemannRochSpace k (D + Finsupp.single p 1))) :
    adeleResidueMap D p hu0 hu ⟨diagMap k F (x : F), diagMap_mem_adeleSubspace_iff.2 x.2⟩
      = riemannRochResidueMap D p hu0 hu x := rfl

/-! ### One step of the filtration -/

/-- The image of `A_F(D + p)` in `A_F/(A_F(D) + F)`. Its dimension is the drop from `i(D)` to
`i(D + p)`, and it is what `FunctionField.finrank_range_adeleStepMap` computes. -/
noncomputable def adeleStepMap (D : Divisor k F) (p : Place k F) :
    ↥(adeleSubspace (D + Finsupp.single p 1 : Divisor k F)) →ₗ[k]
      (↥(adeleSpace k F) ⧸ adeleSubspaceSup k F D) :=
  (adeleSubspaceSup k F D).mkQ ∘ₗ (adeleSubspace (D + Finsupp.single p 1)).subtype

theorem mem_ker_adeleStepMap_iff {D : Divisor k F} {p : Place k F}
    {α : ↥(adeleSubspace (D + Finsupp.single p 1 : Divisor k F))} :
    α ∈ LinearMap.ker (adeleStepMap D p)
      ↔ (α : ↥(adeleSpace k F)) ∈ adeleSubspaceSup k F D := by
  rw [adeleStepMap, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- The image of `A_F(D + p)` in `A_F/(A_F(D) + F)` is the kernel of the further quotient map,
that is, the image of `A_F(D + p) + F`. -/
theorem range_adeleStepMap (D : Divisor k F) (p : Place k F) :
    LinearMap.range (adeleStepMap D p)
      = (adeleSubspaceSup k F (D + Finsupp.single p 1)).map (adeleSubspaceSup k F D).mkQ := by
  have hbot : (principalAdeles k F).map (adeleSubspaceSup k F D).mkQ = ⊥ := by
    rw [eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
    exact principalAdeles_le_adeleSubspaceSup D
  rw [adeleStepMap, LinearMap.range_comp, Submodule.range_subtype,
    show adeleSubspaceSup k F (D + Finsupp.single p 1)
      = adeleSubspace (D + Finsupp.single p 1) ⊔ principalAdeles k F from rfl,
    Submodule.map_sup, hbot, sup_bot_eq]

/-- **The kernel of the step map is `A_F(D)` together with the principal adeles of `L(D + p)`**,
so its image under the residue map at `p` is exactly the image of `L(D + p)` there. -/
theorem map_adeleResidueMap_ker_adeleStepMap (D : Divisor k F) (p : Place k F) {u : F}
    (hu0 : u ≠ 0) (hu : p.ord u = D p + 1) :
    Submodule.map (adeleResidueMap D p hu0 hu) (LinearMap.ker (adeleStepMap D p))
      = LinearMap.range (riemannRochResidueMap D p hu0 hu) := by
  have hADle : adeleSubspace D ≤ adeleSubspace (D + Finsupp.single p 1) :=
    adeleSubspace_mono (Divisor.le_add_single D p)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨α, hα, rfl⟩
    obtain ⟨β, hβ, γ, hγ, hsum⟩ := Submodule.mem_sup.1 (mem_ker_adeleStepMap_iff.1 hα)
    obtain ⟨x, rfl⟩ := hγ
    have hxmem : diagMap k F x ∈ adeleSubspace (D + Finsupp.single p 1) := by
      have hx : diagMap k F x = (α : ↥(adeleSpace k F)) - β := by rw [← hsum]; abel
      rw [hx]
      exact sub_mem α.2 (hADle hβ)
    have hβmem : β ∈ adeleSubspace (D + Finsupp.single p 1) := hADle hβ
    have hzero : adeleResidueMap D p hu0 hu ⟨β, hβmem⟩ = 0 := by
      rw [← LinearMap.mem_ker, ker_adeleResidueMap]
      exact hβ
    have hsplit : α = (⟨β, hβmem⟩ : ↥(adeleSubspace (D + Finsupp.single p 1 : Divisor k F)))
        + ⟨diagMap k F x, hxmem⟩ := Subtype.ext hsum.symm
    refine ⟨⟨x, diagMap_mem_adeleSubspace_iff.1 hxmem⟩, ?_⟩
    rw [hsplit, map_add, hzero, zero_add]
    exact (adeleResidueMap_diagMap D p hu0 hu ⟨x, diagMap_mem_adeleSubspace_iff.1 hxmem⟩).symm
  · rintro _ ⟨x, rfl⟩
    refine ⟨⟨diagMap k F (x : F), diagMap_mem_adeleSubspace_iff.2 x.2⟩, ?_,
      adeleResidueMap_diagMap D p hu0 hu x⟩
    exact mem_ker_adeleStepMap_iff.2
      (principalAdeles_le_adeleSubspaceSup D ⟨(x : F), rfl⟩)

section Step

variable [CharZero k]

theorem finrank_range_riemannRochResidueMap (D : Divisor k F) (p : Place k F) {u : F}
    (hu0 : u ≠ 0) (hu : p.ord u = D p + 1) :
    (finrank k ↥(LinearMap.range (riemannRochResidueMap D p hu0 hu)) : ℤ)
      = riemannRochDim k (D + Finsupp.single p 1) - riemannRochDim k D := by
  have hle : riemannRochSpace k D ≤ riemannRochSpace k (D + Finsupp.single p 1) :=
    riemannRochSpace_mono (Divisor.le_add_single D p)
  have h1 := (riemannRochResidueMap D p hu0 hu).finrank_range_add_finrank_ker
  have h2 : finrank k ↥(LinearMap.ker (riemannRochResidueMap D p hu0 hu))
      = riemannRochDim k D := by
    rw [ker_riemannRochResidueMap]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [h2, ← riemannRochDim_def] at h1
  lia

/-- **The one step of the theory**: the image of `A_F(D + p)` in `A_F/(A_F(D) + F)` has
dimension `deg p - (ℓ(D + p) - ℓ(D))`. Both maps out of `A_F(D + p)` — the residue at `p` and
the passage to the quotient — are compared through `LinearMap.rangeEquivQuotientMapKer`: the
first is onto the residue field with kernel `A_F(D)`, which sits inside the kernel of the
second, and the image of that second kernel is the image of `L(D + p)` in the residue field. -/
theorem finrank_range_adeleStepMap (D : Divisor k F) (p : Place k F) :
    FiniteDimensional k ↥(LinearMap.range (adeleStepMap D p)) ∧
      (finrank k ↥(LinearMap.range (adeleStepMap D p)) : ℤ)
        = p.degree - (riemannRochDim k (D + Finsupp.single p 1) - riemannRochDim k D) := by
  obtain ⟨u, hu0, hu⟩ := p.exists_ord_eq (D p + 1)
  have hres := p.finiteDimensional_residueField
  have hkerle : LinearMap.ker (adeleResidueMap D p hu0 hu)
      ≤ LinearMap.ker (adeleStepMap D p) := by
    rw [ker_adeleResidueMap]
    intro α hα
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hα
    exact mem_ker_adeleStepMap_iff.2 (adeleSubspace_le_adeleSubspaceSup D hα)
  have e := (LinearMap.rangeEquivQuotientMapKer (adeleResidueMap D p hu0 hu) (adeleStepMap D p)
    (surjective_adeleResidueMap D p hu0 hu) hkerle).trans
      (Submodule.quotEquivOfEq _ _ (map_adeleResidueMap_ker_adeleStepMap D p hu0 hu))
  have hfin : FiniteDimensional k ↥(LinearMap.range (adeleStepMap D p)) :=
    Module.Finite.equiv e.symm
  refine ⟨hfin, ?_⟩
  have h1 : finrank k ↥(LinearMap.range (adeleStepMap D p))
      = finrank k (IsLocalRing.ResidueField ↥p.asValuationSubring ⧸
          LinearMap.range (riemannRochResidueMap D p hu0 hu)) := e.finrank_eq
  have h2 := Submodule.finrank_quotient_add_finrank
    (LinearMap.range (riemannRochResidueMap D p hu0 hu))
  have h3 := finrank_range_riemannRochResidueMap D p hu0 hu
  have hdeg : p.degree = finrank k (IsLocalRing.ResidueField ↥p.asValuationSubring) := rfl
  lia

/-! ### The index of speciality -/

/-- Once `deg D - ℓ(D)` attains the maximum `g - 1` allowed by the definition of the genus, it
stays there: it is monotone and bounded by `g - 1`. -/
theorem deg_sub_riemannRochDim_eq_of_le {D E : Divisor k F}
    (hD : Divisor.deg D - (riemannRochDim k D : ℤ) = genus k F - 1) (h : D ≤ E) :
    Divisor.deg E - (riemannRochDim k E : ℤ) = genus k F - 1 := by
  have h1 := deg_sub_riemannRochDim_mono h
  have h2 := le_genus E
  lia

/-- If adding the place `p` to `D` raises `ℓ` by the full degree of `p`, then `A_F(D) + F` does
not grow. -/
theorem adeleSubspaceSup_add_single_eq (D : Divisor k F) (p : Place k F)
    (h : (riemannRochDim k (D + Finsupp.single p 1) : ℤ) = riemannRochDim k D + p.degree) :
    adeleSubspaceSup k F (D + Finsupp.single p 1) = adeleSubspaceSup k F D := by
  obtain ⟨hfin, hrank⟩ := finrank_range_adeleStepMap D p
  have := hfin
  have hbot : LinearMap.range (adeleStepMap D p) = ⊥ := Submodule.finrank_eq_zero.1 (by lia)
  rw [range_adeleStepMap] at hbot
  refine le_antisymm ?_ (adeleSubspaceSup_mono (Divisor.le_add_single D p))
  have h1 : adeleSubspaceSup k F (D + Finsupp.single p 1)
      ≤ Submodule.comap (adeleSubspaceSup k F D).mkQ
        ((adeleSubspaceSup k F (D + Finsupp.single p 1)).map (adeleSubspaceSup k F D).mkQ) :=
    Submodule.le_comap_map _ _
  rwa [hbot, Submodule.comap_bot, Submodule.ker_mkQ] at h1

/-- Above a divisor at which `deg D - ℓ(D)` is maximal, `A_F(D) + F` no longer grows. -/
theorem adeleSubspaceSup_eq_of_le {D E : Divisor k F}
    (hD : Divisor.deg D - (riemannRochDim k D : ℤ) = genus k F - 1) (h : D ≤ E) :
    adeleSubspaceSup k F E = adeleSubspaceSup k F D := by
  refine Divisor.le_induction (P := fun E ↦ adeleSubspaceSup k F E = adeleSubspaceSup k F D)
    rfl (fun E hDE p hE ↦ ?_) h
  rw [adeleSubspaceSup_add_single_eq E p ?_, hE]
  have h1 := deg_sub_riemannRochDim_eq_of_le hD hDE
  have h2 := deg_sub_riemannRochDim_eq_of_le hD (hDE.trans (Divisor.le_add_single E p))
  have hdeg : Divisor.deg (E + Finsupp.single p 1) = Divisor.deg E + p.degree := by
    rw [map_add, Divisor.deg_single]
    ring
  lia

/-- **Every adele is congruent to a principal one modulo `A_F(D)`** as soon as `deg D - ℓ(D)`
is maximal: an adele is bounded by some divisor, and the two are dominated by a common one. -/
theorem adeleSubspaceSup_eq_top {D : Divisor k F}
    (hD : Divisor.deg D - (riemannRochDim k D : ℤ) = genus k F - 1) :
    adeleSubspaceSup k F D = ⊤ := by
  refine eq_top_iff.2 fun α _ ↦ ?_
  obtain ⟨E, hE⟩ := exists_mem_adeleSubspace α
  rw [← adeleSubspaceSup_eq_of_le hD (le_sup_left : D ≤ D ⊔ E)]
  exact adeleSubspace_le_adeleSubspaceSup _ (adeleSubspace_mono (le_sup_right : E ≤ D ⊔ E) hE)

/-- The quotient by `A_F(D) + F` is finite-dimensional, and its dimension — the index of
speciality — is `ℓ(D) - deg D - 1 + g`, computed by descending from a divisor where the
quotient vanishes, one place at a time. -/
theorem finiteDimensional_and_speciality_eq_of_le {D D' : Divisor k F} (h : D ≤ D')
    (hD' : adeleSubspaceSup k F D' = ⊤) :
    FiniteDimensional k (↥(adeleSpace k F) ⧸ adeleSubspaceSup k F D) ∧
      (speciality k F D : ℤ)
        = (Divisor.deg D' - (riemannRochDim k D' : ℤ))
          - (Divisor.deg D - (riemannRochDim k D : ℤ)) := by
  -- Descend from `D'` one place at a time: `Divisor.le_induction` on the effective divisor
  -- `X = D' - E`, the statement being read at `E = D' - X`.
  suffices H : ∀ X : Divisor k F, 0 ≤ X →
      FiniteDimensional k (↥(adeleSpace k F) ⧸ adeleSubspaceSup k F (D' - X)) ∧
        (speciality k F (D' - X) : ℤ)
          = (Divisor.deg D' - (riemannRochDim k D' : ℤ))
            - (Divisor.deg (D' - X) - (riemannRochDim k (D' - X) : ℤ)) by
    have key := H (D' - D) (sub_nonneg.2 h)
    rwa [sub_sub_cancel] at key
  intro X hX
  refine Divisor.le_induction (P := fun X : Divisor k F ↦
      FiniteDimensional k (↥(adeleSpace k F) ⧸ adeleSubspaceSup k F (D' - X)) ∧
        (speciality k F (D' - X) : ℤ)
          = (Divisor.deg D' - (riemannRochDim k D' : ℤ))
            - (Divisor.deg (D' - X) - (riemannRochDim k (D' - X) : ℤ)))
    ?_ (fun X _ p hX ↦ ?_) hX
  · -- at `D'` itself the quotient vanishes
    beta_reduce
    rw [sub_zero]
    have hsub : Subsingleton (↥(adeleSpace k F) ⧸ adeleSubspaceSup k F D') :=
      Submodule.Quotient.subsingleton_iff.2 hD'
    -- a subsingleton is `Finite`, hence `Module.Finite` (`Module.Finite.of_finite`)
    have hfin : FiniteDimensional k (↥(adeleSpace k F) ⧸ adeleSubspaceSup k F D') :=
      Module.Finite.of_finite
    refine ⟨hfin, ?_⟩
    have hspec : speciality k F D' = 0 := Module.finrank_zero_of_subsingleton
    lia
  -- from `E + p` down to `E`, where `E = D' - (X + p)`
  obtain ⟨E, hE⟩ : ∃ E : Divisor k F, E = D' - (X + Finsupp.single p 1) := ⟨_, rfl⟩
  have hEp : D' - X = E + Finsupp.single p 1 := by rw [hE]; abel
  beta_reduce at hX ⊢
  rw [hEp] at hX
  rw [← hE]
  have hdeg : Divisor.deg (E + Finsupp.single p 1) = Divisor.deg E + p.degree := by
    rw [map_add, Divisor.deg_single]
    ring
  obtain ⟨hfin', heq'⟩ := hX
  obtain ⟨hran, hrank⟩ := finrank_range_adeleStepMap E p
  have := hfin'
  have := hran
  have e := Submodule.quotientQuotientEquivQuotient (adeleSubspaceSup k F E)
    (adeleSubspaceSup k F (E + Finsupp.single p 1))
    (adeleSubspaceSup_mono (Divisor.le_add_single E p))
  rw [← range_adeleStepMap E p] at e
  have hquotfin : Module.Finite k ((↥(adeleSpace k F) ⧸ adeleSubspaceSup k F E) ⧸
      LinearMap.range (adeleStepMap E p)) := Module.Finite.equiv e.symm
  have hfin : FiniteDimensional k (↥(adeleSpace k F) ⧸ adeleSubspaceSup k F E) :=
    Module.Finite.of_submodule_quotient (LinearMap.range (adeleStepMap E p))
  refine ⟨hfin, ?_⟩
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.range (adeleStepMap E p))
  have hq : finrank k ((↥(adeleSpace k F) ⧸ adeleSubspaceSup k F E) ⧸
      LinearMap.range (adeleStepMap E p)) = speciality k F (E + Finsupp.single p 1) :=
    e.finrank_eq
  rw [hq] at hsum
  have hcast : (riemannRochDim k (E + Finsupp.single p 1) : ℤ)
      = riemannRochDim k (E + Finsupp.single p 1) := rfl
  rw [hdeg] at heq'
  have hspec : speciality k F E = finrank k (↥(adeleSpace k F) ⧸ adeleSubspaceSup k F E) := rfl
  lia

/-- **Every `A_F/(A_F(D) + F)` is finite-dimensional.** -/
instance finiteDimensional_quotient_adeleSubspaceSup (D : Divisor k F) :
    FiniteDimensional k (↥(adeleSpace k F) ⧸ adeleSubspaceSup k F D) := by
  obtain ⟨D₀, hD₀⟩ := exists_deg_add_one_sub_riemannRochDim_eq_genus (k := k) (F := F)
  have hmax : Divisor.deg (D ⊔ D₀) - (riemannRochDim k (D ⊔ D₀) : ℤ) = genus k F - 1 :=
    deg_sub_riemannRochDim_eq_of_le (by lia) (le_sup_right : D₀ ≤ D ⊔ D₀)
  exact (finiteDimensional_and_speciality_eq_of_le (le_sup_left : D ≤ D ⊔ D₀)
    (adeleSubspaceSup_eq_top hmax)).1

/-- **The index of speciality** (Stichtenoth I.5.4): `i(D) = ℓ(D) - deg D - 1 + g`. It is what
makes the genus computable from the adeles, and it is nonnegative exactly because the genus is
the supremum of `deg D + 1 - ℓ(D)`. -/
theorem speciality_eq (D : Divisor k F) :
    (speciality k F D : ℤ) = riemannRochDim k D - Divisor.deg D - 1 + genus k F := by
  obtain ⟨D₀, hD₀⟩ := exists_deg_add_one_sub_riemannRochDim_eq_genus (k := k) (F := F)
  have hmax : Divisor.deg (D ⊔ D₀) - (riemannRochDim k (D ⊔ D₀) : ℤ) = genus k F - 1 :=
    deg_sub_riemannRochDim_eq_of_le (by lia) (le_sup_right : D₀ ≤ D ⊔ D₀)
  have := (finiteDimensional_and_speciality_eq_of_le (le_sup_left : D ≤ D ⊔ D₀)
    (adeleSubspaceSup_eq_top hmax)).2
  lia

end Step

end FunctionField
