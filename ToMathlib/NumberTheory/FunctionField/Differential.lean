module

public import ToMathlib.NumberTheory.FunctionField.Adele

@[expose] public section

/-!
# Weil differentials and the Riemann–Roch theorem

Destined for a new file `Mathlib/NumberTheory/FunctionField/Differential.lean`, above
`Mathlib/NumberTheory/FunctionField/Adele.lean`. Being a new file it costs no import of an
existing one, and nothing beyond `Adele.lean`: `Mathlib/LinearAlgebra/Dual/Lemmas.lean`, which
`Submodule.dualQuotEquivDualAnnihilator` comes from, is already among its transitive imports.

A **Weil differential** bounded by `D` (Stichtenoth I.5.6) is a `k`-linear functional on the
adeles that vanishes on `A_F(D) + F`; the space of those is `Ω(D)`, and its dimension is the
index of speciality `i(D) = ℓ(D) - deg D - 1 + g` because it is the dual of `A_F/(A_F(D) + F)`.
The field `F` acts on the functionals through multiplication of adeles, and that action is what
turns the index of speciality into a Riemann–Roch space:

* `FunctionField.differentialSpace`: `Ω(D)`, and `FunctionField.finrank_differentialSpace`:
  `dim Ω(D) = i(D)`;
* `FunctionField.mulAdele`, `FunctionField.smulDual`: multiplication of adeles by a function,
  and the resulting action of `F` on the functionals;
* `FunctionField.smulDual_mem_differentialSpace`: **for `ω ∈ Ω(D)`, multiplication by a function
  of `L(D - E)` lands in `Ω(E)`**, and `FunctionField.smulDual_injective` says that it is
  injective for `ω ≠ 0`, whence `ℓ(D - E) ≤ i(E)` for every `E`;
* `FunctionField.deg_le_two_mul_genus_sub_two_of_speciality_pos`: **a special divisor has degree
  at most `2g - 2`**, by taking `E` of negative degree above, where `ℓ(E) = 0`;
* `FunctionField.riemannRochDim_eq_of_le_deg`: **the Riemann–Roch theorem**,
  `ℓ(D) = deg D + 1 - g` as soon as `deg D ≥ 2g - 1`.

The usual development (Stichtenoth I.5.9–I.5.15) goes further: the Weil differentials form a
one-dimensional `F`-vector space, every nonzero one has a largest bounding divisor, those
divisors form the canonical class `W`, `deg W = 2g - 2` and `ℓ(D) = deg D + 1 - g + ℓ(W - D)`.
None of that is needed for the sharp form above: the divisor `D` itself already bounds the
differential that a positive index of speciality produces, and one injection
`L(D - E) ↪ Ω(E)` is enough. So there is no canonical divisor here.
-/

open Module

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

/-! ### The space of Weil differentials bounded by a divisor -/

/-- `Ω(D)`: the Weil differentials bounded by `D`, that is, the `k`-linear functionals on the
adeles that vanish on `A_F(D) + F` (Stichtenoth I.5.6). -/
def differentialSpace (D : Divisor k F) : Submodule k (Module.Dual k ↥(adeleSpace k F)) :=
  (adeleSubspaceSup k F D).dualAnnihilator

theorem mem_differentialSpace_iff {D : Divisor k F} {ω : Module.Dual k ↥(adeleSpace k F)} :
    ω ∈ differentialSpace D ↔ ∀ α ∈ adeleSubspaceSup k F D, ω α = 0 :=
  Submodule.mem_dualAnnihilator _

/-- The differentials bounded by `D` are bounded by every smaller divisor: `Ω` is antitone,
since `A_F(D) + F` grows with `D`. -/
theorem differentialSpace_anti {D D' : Divisor k F} (h : D ≤ D') :
    differentialSpace D' ≤ differentialSpace D := fun _ hω ↦
  mem_differentialSpace_iff.2 fun α hα ↦
    mem_differentialSpace_iff.1 hω α (adeleSubspaceSup_mono h hα)

instance finiteDimensional_differentialSpace [CharZero k] (D : Divisor k F) :
    FiniteDimensional k ↥(differentialSpace D) :=
  Module.Finite.equiv (adeleSubspaceSup k F D).dualQuotEquivDualAnnihilator

/-- **The differentials bounded by `D` are the dual of `A_F/(A_F(D) + F)`**, so there are `i(D)`
of them. -/
theorem finrank_differentialSpace (D : Divisor k F) :
    finrank k ↥(differentialSpace D) = speciality k F D := by
  rw [differentialSpace,
    ← (adeleSubspaceSup k F D).dualQuotEquivDualAnnihilator.finrank_eq, Subspace.dual_finrank_eq]
  rfl

/-! ### The action of the functions on the differentials -/

/-- Multiplication of adeles by a function. -/
noncomputable def mulAdele (x : F) : ↥(adeleSpace k F) →ₗ[k] ↥(adeleSpace k F) :=
  LinearMap.mulLeft k (diagMap k F x)

theorem coordMap_mulAdele (x : F) (α : ↥(adeleSpace k F)) (p : Place k F) :
    coordMap p (mulAdele x α) = x * coordMap p α := rfl

@[simp]
theorem mulAdele_diagMap (x y : F) : mulAdele x (diagMap k F y) = diagMap k F (x * y) := rfl

theorem mulAdele_mulAdele (x y : F) (α : ↥(adeleSpace k F)) :
    mulAdele x (mulAdele y α) = mulAdele (x * y) α := by
  simp only [mulAdele, LinearMap.mulLeft_apply, ← mul_assoc, diagMap_mul]

@[simp]
theorem mulAdele_one (α : ↥(adeleSpace k F)) : mulAdele (1 : F) α = α := by
  simp only [mulAdele, LinearMap.mulLeft_apply, diagMap_one, one_mul]

/-- Multiplying by `x` carries the adeles bounded by `D + div x` into those bounded by `D`. -/
theorem mulAdele_mem_adeleSubspace {x : F} (hx : x ≠ 0) {D : Divisor k F}
    {α : ↥(adeleSpace k F)} (hα : α ∈ adeleSubspace (D + divisor k x)) :
    mulAdele x α ∈ adeleSubspace D := by
  refine mem_adeleSubspace_iff.2 fun p ↦ ?_
  have h := mem_adeleSubspace_iff.1 hα p
  rw [coordMap_mulAdele]
  rcases eq_or_ne (coordMap p α) 0 with h0 | h0
  · rw [h0, mul_zero]
    exact Submodule.zero_mem _
  refine Or.inr ?_
  have h' := (p.mem_poleSpace_iff_of_ne_zero h0).1 h
  simp only [Finsupp.add_apply, divisor_apply] at h'
  rw [p.ord_mul hx h0]
  lia

theorem map_mulAdele_le {x : F} (hx : x ≠ 0) {D E : Divisor k F} (h : E ≤ D + divisor k x) :
    (adeleSubspaceSup k F E).map (mulAdele x) ≤ adeleSubspaceSup k F D := by
  rw [adeleSubspaceSup, Submodule.map_sup]
  refine sup_le ?_ ?_
  · rintro _ ⟨α, hα, rfl⟩
    exact adeleSubspace_le_adeleSubspaceSup D
      (mulAdele_mem_adeleSubspace hx (adeleSubspace_mono h hα))
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact principalAdeles_le_adeleSubspaceSup D ⟨x * y, mulAdele_diagMap x y⟩

/-- The action of a function on a functional on the adeles: precomposition with multiplication.
It is `k`-linear in the function, which is what makes it an injection of a Riemann–Roch space
into a space of differentials. -/
noncomputable def smulDual (ω : Module.Dual k ↥(adeleSpace k F)) :
    F →ₗ[k] Module.Dual k ↥(adeleSpace k F) where
  toFun x := ω ∘ₗ mulAdele x
  map_add' x y := by
    ext α
    have h : mulAdele (x + y) α = mulAdele x α + mulAdele y α := by
      simp only [mulAdele, LinearMap.mulLeft_apply, map_add, add_mul]
    simp [h]
  map_smul' c x := by
    ext α
    have h : mulAdele (c • x) α = c • mulAdele x α := by
      simp only [mulAdele, LinearMap.mulLeft_apply, map_smul, smul_mul_assoc]
    simp [h]

@[simp]
theorem smulDual_apply (ω : Module.Dual k ↥(adeleSpace k F)) (x : F) (α : ↥(adeleSpace k F)) :
    smulDual ω x α = ω (mulAdele x α) := rfl

/-- **Multiplying a differential bounded by `D` by a function of `L(D - E)` gives one bounded by
`E`**: the pole the function is allowed at each place is exactly what the passage from `D` to
`E` costs. -/
theorem smulDual_mem_differentialSpace {ω : Module.Dual k ↥(adeleSpace k F)} {D E : Divisor k F}
    (hω : ω ∈ differentialSpace D) {x : F} (hx : x ∈ riemannRochSpace k (D - E)) :
    smulDual ω x ∈ differentialSpace E := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero]
    exact Submodule.zero_mem _
  refine mem_differentialSpace_iff.2 fun α hα ↦ ?_
  have hle : E ≤ D + divisor k x := Finsupp.le_def.2 fun p ↦ by
    have h := (mem_riemannRochSpace_iff_of_ne_zero hx0).1 hx p
    simp only [Finsupp.sub_apply] at h
    simp only [Finsupp.add_apply, divisor_apply]
    lia
  exact mem_differentialSpace_iff.1 hω _ (map_mulAdele_le hx0 hle ⟨α, hα, rfl⟩)

theorem smulDual_injective {ω : Module.Dual k ↥(adeleSpace k F)} (hω : ω ≠ 0) :
    Function.Injective (smulDual ω) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  by_contra hx0
  refine hω (LinearMap.ext fun α ↦ ?_)
  have h := LinearMap.congr_fun hx (mulAdele x⁻¹ α)
  rwa [smulDual_apply, mulAdele_mulAdele, mul_inv_cancel₀ hx0, mulAdele_one,
    LinearMap.zero_apply] at h

/-! ### The Riemann–Roch theorem -/

section RiemannRoch

variable [CharZero k]

/-- For a nonzero differential bounded by `D`, multiplication injects `L(D - E)` into `Ω(E)`. -/
theorem riemannRochDim_sub_le_speciality {D : Divisor k F}
    {ω : Module.Dual k ↥(adeleSpace k F)} (hω0 : ω ≠ 0) (hω : ω ∈ differentialSpace D)
    (E : Divisor k F) : riemannRochDim k (D - E) ≤ speciality k F E := by
  have hmem : ∀ x ∈ riemannRochSpace k (D - E), smulDual ω x ∈ differentialSpace E :=
    fun _ hx ↦ smulDual_mem_differentialSpace hω hx
  have hinj : Function.Injective ((smulDual ω).restrict hmem) := fun a b hab ↦
    Subtype.ext (smulDual_injective hω0 (congrArg Subtype.val hab))
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_differentialSpace] at h

/-- **A special divisor has degree at most `2g - 2`** (equivalent to Stichtenoth I.5.17): a nonzero
differential bounded by `D` injects `L(D - E)` into `Ω(E)` for every `E`, and taking `E` of negative
degree — where `ℓ(E) = 0` and `i(E) = g - 1 - deg E` — against Riemann's inequality for `D - E`
leaves exactly `deg D ≤ 2g - 2`. -/
theorem deg_le_two_mul_genus_sub_two_of_speciality_pos {D : Divisor k F}
    (h : 0 < speciality k F D) : Divisor.deg D ≤ 2 * genus k F - 2 := by
  have hne : differentialSpace D ≠ ⊥ := fun hbot ↦ by
    rw [← finrank_differentialSpace, hbot, finrank_bot] at h
    lia
  obtain ⟨ω, hω, hω0⟩ := Submodule.ne_bot_iff _ |>.1 hne
  obtain ⟨p⟩ := (inferInstance : Nonempty (Place k F))
  set E : Divisor k F := -Finsupp.single p 1 with hE
  have hdegp : (1 : ℤ) ≤ p.degree := by exact_mod_cast p.degree_pos
  have hEdeg : Divisor.deg E = -(p.degree : ℤ) := by
    rw [hE, map_neg, Divisor.deg_single]
    ring
  have h1 := riemannRochDim_sub_le_speciality hω0 hω E
  have h2 := speciality_eq E
  have h3 : riemannRochDim k E = 0 := riemannRochDim_eq_zero_of_deg_neg (by lia)
  have h4 := riemann (D - E)
  rw [map_sub] at h4
  have h1' : (riemannRochDim k (D - E) : ℤ) ≤ speciality k F E := by exact_mod_cast h1
  lia

/-- **The Riemann–Roch theorem** (Stichtenoth I.5.17, the sharp form of Riemann's theorem):
`ℓ(D) = deg D + 1 - g` for every divisor of degree at least `2g - 1`. The unspecified constant
of `FunctionField.exists_forall_riemannRochDim_eq` is thus `2g - 1`. -/
theorem riemannRochDim_eq_of_le_deg {D : Divisor k F} (h : 2 * genus k F - 1 ≤ Divisor.deg D) :
    (riemannRochDim k D : ℤ) = Divisor.deg D + 1 - genus k F := by
  have h1 := speciality_eq D
  have h2 : speciality k F D = 0 := by
    by_contra h0
    have := deg_le_two_mul_genus_sub_two_of_speciality_pos (Nat.pos_of_ne_zero h0)
    lia
  lia

end RiemannRoch

end FunctionField
