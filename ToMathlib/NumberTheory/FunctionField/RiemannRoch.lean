module

public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import ToMathlib.NumberTheory.FunctionField.Divisor
public import ToMathlib.RingTheory.Algebraic.LinearIndependent

@[expose] public section

/-!
# The Riemann–Roch space of a divisor

Destined for a new file `Mathlib/NumberTheory/FunctionField/RiemannRoch.lean`, above
`Mathlib/NumberTheory/FunctionField/Divisor.lean`. Being a new file it costs no import of an
existing one; besides `Divisor.lean` it needs
`Mathlib/Order/Int/ConditionallyCompleteOrder.lean` for the supremum that defines the genus and
`Mathlib/RingTheory/Algebraic/LinearIndependent.lean` for the independence of the powers of a
transcendental element.

For a divisor `D` of `F/k`, the Riemann–Roch space `L(D)` is the `k`-subspace of functions whose
poles are bounded by `D`: `x ≠ 0` belongs to it exactly when `divisor x + D` is effective
(Stichtenoth I.4.4). It is a subspace because the order of vanishing is ultrametric
(`FunctionField.Place.ord_add`), and `0` is in it by fiat — the condition `0 ≤ ord 0 + D p` would
fail wherever `D` is negative, so the definition is a disjunction, as Stichtenoth's is.

* `FunctionField.riemannRochSpace`: the space, as a `Submodule k F`;
* `FunctionField.mem_riemannRochSpace_iff_of_ne_zero`: its defining condition;
* `FunctionField.riemannRochDim`: its dimension `ℓ(D)` over `k` (over `k` and not over the
  field of constants, which may be larger — see `FunctionField.riemannRochDim_zero`);
* `FunctionField.riemannRochSpace_mono`: it grows with the divisor;
* `FunctionField.riemannRochSpace_eq_bot_of_deg_neg`: it vanishes in negative degree, which is
  where `FunctionField.deg_divisor` enters;
* `FunctionField.riemannRochSpace_zero`: `L(0)` is the field of constants, the algebraic closure
  of `k` in `F`, and `FunctionField.finiteDimensional_algebraicClosure` says that field is
  finite over `k`;
* `FunctionField.riemannRochResidueMap`: the residue map at `p` read on `L(D + p)`, which is
  `FunctionField.Place.residueMap` restricted, and `FunctionField.ker_riemannRochResidueMap`:
  its kernel is `L(D)`. Hence
  `FunctionField.finiteDimensional_and_riemannRochDim_le_add_single`: **the one step of the
  theory**, `ℓ(D + p) ≤ ℓ(D) + deg p`, the target of that map, the residue field of `p`, having
  dimension `deg p`;
* `FunctionField.finiteDimensional_riemannRochSpace` and
  `FunctionField.riemannRochDim_le_of_le`: every Riemann–Roch space is finite-dimensional, and
  `ℓ(D') ≤ ℓ(D) + deg D' - deg D` for `D ≤ D'` (Stichtenoth I.4.8 and I.4.9). The induction is
  on the degree of `D' - D`, which is a nonnegative integer and drops by at least one at each
  step because every place has positive degree;
* `FunctionField.riemannRochDim_add_divisor`: **linearly equivalent divisors have the same
  dimension**, by multiplication;
* `FunctionField.exists_nonneg_and_forall_le_riemannRochDim`: for the pole divisor `B` of a
  separating element `x` there is an effective `C` with `ℓ(rB + C) ≥ (r+1)[F : k(x)]` for every
  `r`, the functions `x^j u_i` with `u` a `k(x)`-basis of `F` being independent over `k`;
* `FunctionField.exists_forall_deg_sub_riemannRochDim_le`: **Riemann's inequality**
  (Stichtenoth I.4.14), `deg D - ℓ(D)` is bounded above;
* `FunctionField.genus`, `FunctionField.riemann`: **the genus** as the supremum of
  `deg D + 1 - ℓ(D)` and the inequality `ℓ(D) ≥ deg D + 1 - g` (Stichtenoth I.4.15–I.4.16);
* `FunctionField.exists_forall_riemannRochDim_eq`: **Riemann's theorem** (Stichtenoth I.4.17),
  `ℓ(D) = deg D + 1 - g` once `deg D` is large enough.

The characteristic-zero hypothesis on the last groups is the one `FunctionField.deg_divisor`
carries, and for the same reason: `L(0)` is the field of constants only because a
*transcendental* element has a pole, which is counted by the chart of its inverse, and that
chart is a Dedekind domain only when the element is separating. Outside characteristic zero
this needs F. K. Schmidt's theorem, which Mathlib does not have.

Riemann–Roch itself — the sharp form `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g - 1` — needs Weil
differentials, and is `FunctionField.riemannRochDim_eq_of_le_deg` in
`Mathlib/NumberTheory/FunctionField/Differential.lean`, two files above this one.
-/

open IntermediateField Module

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

variable (k) in
/-- The Riemann–Roch space of a divisor `D`: the functions whose poles are bounded by `D`, that
is, those `x ≠ 0` with `divisor x + D` effective, together with `0`. -/
def riemannRochSpace (D : Divisor k F) : Submodule k F where
  carrier := {x : F | x = 0 ∨ ∀ p : Place k F, 0 ≤ p.ord x + D p}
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
      refine Or.inr fun p ↦ ?_
      have hmin := p.ord_add hx0 hy0 h
      have hxp := hx p
      have hyp := hy p
      rcases min_cases (p.ord x) (p.ord y) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hmin <;> lia
  smul_mem' := by
    rintro c x (rfl | hx)
    · simp
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    refine Or.inr fun p ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa using hx p
    rw [Algebra.smul_def, p.ord_mul (by simpa using hc) hx0, p.ord_algebraMap]
    simpa using hx p

@[simp]
theorem mem_riemannRochSpace_iff {D : Divisor k F} {x : F} :
    x ∈ riemannRochSpace k D ↔ x = 0 ∨ ∀ p : Place k F, 0 ≤ p.ord x + D p :=
  Iff.rfl

theorem mem_riemannRochSpace_iff_of_ne_zero {D : Divisor k F} {x : F} (hx : x ≠ 0) :
    x ∈ riemannRochSpace k D ↔ ∀ p : Place k F, 0 ≤ p.ord x + D p := by
  simp [hx]

variable (k) in
/-- `ℓ(D)`: the dimension over `k` of the Riemann–Roch space of `D` (Stichtenoth I.4.6). This is
`k` and not the field of constants, which may be larger: `riemannRochDim k 0` is the degree of
the latter over the former (`FunctionField.riemannRochDim_zero`). Over a function field of one
variable the space is finite-dimensional, `FunctionField.finiteDimensional_riemannRochSpace`,
which is proved in characteristic zero (elsewhere it needs a separating element at every
transcendental function); without finiteness `finrank` would read `0`. -/
noncomputable def riemannRochDim (D : Divisor k F) : ℕ :=
  Module.finrank k ↥(riemannRochSpace k D)

theorem riemannRochDim_def (D : Divisor k F) :
    riemannRochDim k D = Module.finrank k ↥(riemannRochSpace k D) := rfl

/-- The Riemann–Roch space grows with the divisor. -/
theorem riemannRochSpace_mono {D D' : Divisor k F} (h : D ≤ D') :
    riemannRochSpace k D ≤ riemannRochSpace k D' := by
  rintro x (rfl | hx)
  · exact Submodule.zero_mem _
  exact Or.inr fun p ↦ le_trans (hx p) (by have := h p; lia)

/-- A divisor of negative degree bounds no function: this is where the degree of a principal
divisor being zero is used. -/
theorem riemannRochSpace_eq_bot_of_deg_neg [CharZero k] {D : Divisor k F}
    (hD : Divisor.deg D < 0) : riemannRochSpace k D = ⊥ := by
  refine Submodule.eq_bot_iff _ |>.2 fun x hx ↦ ?_
  rcases hx with rfl | hx
  · rfl
  exfalso
  -- `divisor x + D` is effective, so its degree is nonnegative; but that degree is `deg D`.
  have hdeg : (0 : ℤ) ≤ Divisor.deg (divisor k x + D) :=
    Divisor.deg_nonneg (Finsupp.le_def.2 fun p ↦ by simpa using hx p)
  rw [map_add, deg_divisor, zero_add] at hdeg
  lia

/-- `1` lies in the Riemann–Roch space of any nonnegative divisor; in particular in `L(0)`. -/
theorem one_mem_riemannRochSpace {D : Divisor k F} (hD : 0 ≤ D) :
    (1 : F) ∈ riemannRochSpace k D :=
  Or.inr fun p ↦ by simpa using Finsupp.le_def.1 hD p

/-- A one-dimensional Riemann–Roch space of an effective divisor consists of the constants. -/
theorem exists_eq_algebraMap_of_riemannRochDim_eq_one {D : Divisor k F} (hD : 0 ≤ D)
    (hℓ : riemannRochDim k D = 1) {η : F} (hη : η ∈ riemannRochSpace k D) :
    ∃ c : k, η = algebraMap k F c := by
  rw [riemannRochDim_def] at hℓ
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := k)
    (⟨1, one_mem_riemannRochSpace hD⟩ : riemannRochSpace k D) (by simp)).1 hℓ ⟨η, hη⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [Submodule.coe_smul_of_tower] at this
  rw [← this, Algebra.smul_def, mul_one]

/-! ### The space of the zero divisor: the constants -/

/-- **The field of constants of a function field of one variable is finite over `k`**
(Stichtenoth I.1.19): the elements algebraic over `k` lie in a chart, which is a finitely
generated `k`-algebra, and Zariski's lemma bounds a subfield of such an algebra. -/
theorem finiteDimensional_algebraicClosure : FiniteDimensional k ↥(algebraicClosure k F) := by
  obtain ⟨t, ht, hfin, hsep⟩ := Algebra.IsFunctionField.exists_separatingElement (k := k) (F := F)
  have := hfin
  have := hsep
  exact finiteDimensional_algebraicClosure_of_transcendental ht

/-- `L(0)` is the field of constants (Stichtenoth I.4.6): a function without poles is algebraic
over `k`, and an element algebraic over `k` has neither zeros nor poles. -/
theorem riemannRochSpace_zero [CharZero k] :
    riemannRochSpace k (0 : Divisor k F)
      = Subalgebra.toSubmodule (algebraicClosure k F).toSubalgebra := by
  ext x
  simp only [mem_riemannRochSpace_iff, Finsupp.coe_zero, Pi.zero_apply, add_zero,
    Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra, mem_algebraicClosure_iff]
  refine ⟨?_, fun h ↦ Or.inr fun p ↦ by simp [p.ord_eq_zero_of_isAlgebraic h]⟩
  rintro (rfl | h)
  · exact isAlgebraic_zero
  · exact isAlgebraic_of_forall_ord_nonneg h

/-- `L(0)` is finite-dimensional, being the field of constants. Not an instance: it is the base
case of `finiteDimensional_riemannRochSpace`, which covers it. -/
theorem finiteDimensional_riemannRochSpace_zero [CharZero k] :
    FiniteDimensional k ↥(riemannRochSpace k (0 : Divisor k F)) := by
  rw [riemannRochSpace_zero]
  exact finiteDimensional_algebraicClosure

/-- **Over an algebraically closed field of constants `L(0)` is `k` itself**, the unit
submodule of `F`. -/
theorem riemannRochSpace_zero_eq_one [CharZero k] [IsAlgClosed k] :
    riemannRochSpace k (0 : Divisor k F) = 1 := by
  rw [riemannRochSpace_zero, IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (algebraicClosure k F), IntermediateField.bot_toSubalgebra, Algebra.toSubmodule_bot]

/-! ### Growth: one place at a time -/

/-- A function in `L(D)` has a pole of order at most `D p` at `p`. -/
theorem riemannRochSpace_le_poleSpace (D : Divisor k F) (p : Place k F) :
    riemannRochSpace k D ≤ p.poleSpace (D p) := by
  rintro x (rfl | hx)
  · exact Submodule.zero_mem _
  exact Or.inr (by have := hx p; lia)

theorem riemannRochSpace_add_single_le_poleSpace (D : Divisor k F) (p : Place k F) :
    riemannRochSpace k (D + Finsupp.single p 1) ≤ p.poleSpace (D p + 1) := by
  have h := riemannRochSpace_le_poleSpace (D + Finsupp.single p 1) p
  rwa [show (D + Finsupp.single p 1 : Divisor k F) p = D p + 1 from by simp] at h

/-- The residue map at `p` read on `L(D + p)`: `FunctionField.Place.residueMap` restricted along
the inclusion into the local space. Its kernel is `L(D)`. -/
noncomputable def riemannRochResidueMap (D : Divisor k F) (p : Place k F) {u : F} (hu0 : u ≠ 0)
    (hu : p.ord u = D p + 1) :
    ↥(riemannRochSpace k (D + Finsupp.single p 1)) →ₗ[k]
      IsLocalRing.ResidueField ↥p.asValuationSubring :=
  p.residueMap hu0 hu ∘ₗ Submodule.inclusion (riemannRochSpace_add_single_le_poleSpace D p)

/-- **A function of `L(D + p)` lies in `L(D)` exactly when its residue at `p` vanishes.** -/
theorem ker_riemannRochResidueMap (D : Divisor k F) (p : Place k F) {u : F} (hu0 : u ≠ 0)
    (hu : p.ord u = D p + 1) :
    LinearMap.ker (riemannRochResidueMap D p hu0 hu)
      = (riemannRochSpace k D).comap (riemannRochSpace k (D + Finsupp.single p 1)).subtype := by
  ext x
  have hx := x.2
  rw [riemannRochResidueMap, LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
    p.ker_residueMap, Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.subtype_apply, Submodule.coe_inclusion]
  refine ⟨fun h ↦ ?_, fun h ↦ riemannRochSpace_le_poleSpace D p h⟩
  rcases eq_or_ne (x : F) 0 with hx0 | hx0
  · exact Or.inl hx0
  refine Or.inr fun q ↦ ?_
  have hq := (mem_riemannRochSpace_iff_of_ne_zero hx0).1 hx q
  rcases eq_or_ne q p with rfl | hqp
  · have := (q.mem_poleSpace_iff_of_ne_zero hx0).1 h
    lia
  · simpa [Finsupp.single_apply, hqp] using hq

/-- **Adding one place to a divisor raises the dimension of its Riemann–Roch space by at most
the degree of that place** (Stichtenoth I.4.8). The bound is the residue map at `p`: its kernel
is `L(D)`, and its target, the residue field of `p`, has dimension `deg p`. -/
theorem finiteDimensional_and_riemannRochDim_le_add_single (D : Divisor k F) (p : Place k F)
    [FiniteDimensional k ↥(riemannRochSpace k D)] :
    FiniteDimensional k ↥(riemannRochSpace k (D + Finsupp.single p 1)) ∧
      riemannRochDim k (D + Finsupp.single p 1) ≤ riemannRochDim k D + p.degree := by
  simp only [riemannRochDim_def]
  have hres := p.finiteDimensional_residueField
  have hdeg : p.degree = finrank k (IsLocalRing.ResidueField ↥p.asValuationSubring) := rfl
  have hle : riemannRochSpace k D ≤ riemannRochSpace k (D + Finsupp.single p 1) :=
    riemannRochSpace_mono (Divisor.le_add_single D p)
  obtain ⟨u, hu0, hu⟩ := p.exists_ord_eq (D p + 1)
  have hker := ker_riemannRochResidueMap D p hu0 hu
  set φ := riemannRochResidueMap D p hu0 hu
  have hkerfin : Module.Finite k ↥(LinearMap.ker φ) := by
    rw [hker]
    exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hle).symm
  have hkerrank : finrank k ↥(LinearMap.ker φ) = finrank k ↥(riemannRochSpace k D) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hquot : Module.Finite k
      (↥(riemannRochSpace k (D + Finsupp.single p 1)) ⧸ LinearMap.ker φ) :=
    Module.Finite.equiv φ.quotKerEquivRange.symm
  have hfin : FiniteDimensional k ↥(riemannRochSpace k (D + Finsupp.single p 1)) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker φ)
  refine ⟨hfin, ?_⟩
  have hsum := φ.finrank_range_add_finrank_ker
  have hran : finrank k ↥(LinearMap.range φ)
      ≤ finrank k (IsLocalRing.ResidueField ↥p.asValuationSubring) := Submodule.finrank_le _
  lia

/-- **The dimension of a Riemann–Roch space grows by at most the degree** (Stichtenoth I.4.8):
if `D ≤ D'` then `ℓ(D') ≤ ℓ(D) + deg D' - deg D`. The induction is on the degree of `D' - D`,
which is a nonnegative integer and drops by `deg p ≥ 1` at each step. -/
theorem finiteDimensional_and_riemannRochDim_le_of_le {D D' : Divisor k F} (h : D ≤ D')
    [FiniteDimensional k ↥(riemannRochSpace k D)] :
    FiniteDimensional k ↥(riemannRochSpace k D') ∧
      (riemannRochDim k D' : ℤ)
        ≤ riemannRochDim k D + (Divisor.deg D' - Divisor.deg D) := by
  refine Divisor.le_induction
    (P := fun E ↦ FiniteDimensional k ↥(riemannRochSpace k E) ∧
      (riemannRochDim k E : ℤ) ≤ riemannRochDim k D + (Divisor.deg E - Divisor.deg D))
    ⟨inferInstance, by simp⟩ (fun E _ p hE ↦ ?_) h
  have := hE.1
  obtain ⟨hfin, hb⟩ := finiteDimensional_and_riemannRochDim_le_add_single E p
  refine ⟨hfin, ?_⟩
  have hdeg : Divisor.deg (E + Finsupp.single p 1) = Divisor.deg E + p.degree := by
    rw [map_add, Divisor.deg_single]
    ring
  have hb' : (riemannRochDim k (E + Finsupp.single p 1) : ℤ)
      ≤ riemannRochDim k E + p.degree := by exact_mod_cast hb
  rw [hdeg]
  have := hE.2
  lia

/-! ### Finiteness, and the dimension -/

/-- **Every Riemann–Roch space is finite-dimensional** (Stichtenoth I.4.9): it sits inside the
space of the positive part of the divisor, which is reached from `L(0)` one place at a time. -/
instance finiteDimensional_riemannRochSpace [CharZero k] (D : Divisor k F) :
    FiniteDimensional k ↥(riemannRochSpace k D) := by
  have := finiteDimensional_riemannRochSpace_zero (k := k) (F := F)
  have := (finiteDimensional_and_riemannRochDim_le_of_le (posPart_nonneg D)).1
  exact Submodule.finiteDimensional_of_le (riemannRochSpace_mono (le_posPart D))

/-- **Riemann–Roch dimensions grow by at most the degree** (Stichtenoth I.4.8). -/
theorem riemannRochDim_le_of_le [CharZero k] {D D' : Divisor k F} (h : D ≤ D') :
    (riemannRochDim k D' : ℤ) ≤ riemannRochDim k D + (Divisor.deg D' - Divisor.deg D) :=
  (finiteDimensional_and_riemannRochDim_le_of_le h).2

theorem riemannRochDim_mono [CharZero k] {D D' : Divisor k F} (h : D ≤ D') :
    riemannRochDim k D ≤ riemannRochDim k D' :=
  Submodule.finrank_mono (riemannRochSpace_mono h)

@[simp]
theorem riemannRochDim_eq_zero_of_deg_neg [CharZero k] {D : Divisor k F}
    (hD : Divisor.deg D < 0) : riemannRochDim k D = 0 := by
  rw [riemannRochDim_def, riemannRochSpace_eq_bot_of_deg_neg hD, finrank_bot]

/-- `ℓ(0)` is the degree of the field of constants over `k`. -/
theorem riemannRochDim_zero [CharZero k] :
    riemannRochDim k (0 : Divisor k F) = finrank k ↥(algebraicClosure k F) := by
  rw [riemannRochDim_def, riemannRochSpace_zero]
  rfl

/-- `ℓ(0) = 1` exactly when `k` is algebraically closed in `F` — in particular when `k` is
algebraically closed, which is the case Riemann–Roch is usually stated in. -/
theorem riemannRochDim_zero_eq_one [CharZero k] [IsAlgClosed k] :
    riemannRochDim k (0 : Divisor k F) = 1 := by
  rw [riemannRochDim_zero, IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (algebraicClosure k F), IntermediateField.finrank_bot]

/-! ### Linear equivalence -/

/-- Multiplying by a nonzero `z` carries `L(D + div z)` onto `L(D)`. -/
theorem mul_mem_riemannRochSpace_iff {z x : F} (hz : z ≠ 0) (D : Divisor k F) :
    z * x ∈ riemannRochSpace k D ↔ x ∈ riemannRochSpace k (D + divisor k z) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hzx : z * x ≠ 0 := mul_ne_zero hz hx
  rw [mem_riemannRochSpace_iff_of_ne_zero hzx, mem_riemannRochSpace_iff_of_ne_zero hx]
  refine forall_congr' fun p ↦ ?_
  rw [p.ord_mul hz hx]
  simp only [Finsupp.add_apply, divisor_apply]
  constructor <;> intro <;> lia

/-- **Multiplication by `z ≠ 0` carries `L(D + div z)` onto `L(D)`**: the submodule form of
`FunctionField.riemannRochDim_add_divisor`, and the statement that makes `f ↦ f · L(D)` a map
of Riemann–Roch spaces rather than merely a dimension count. -/
theorem map_mulLeft_riemannRochSpace {z : F} (hz : z ≠ 0) (D : Divisor k F) :
    (riemannRochSpace k (D + divisor k z)).map (LinearMap.mulLeft k z)
      = riemannRochSpace k D := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
  refine ⟨?_, fun hy ↦ ⟨z⁻¹ * y, ?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact (mul_mem_riemannRochSpace_iff hz D).2 hw
  · refine (mul_mem_riemannRochSpace_iff hz D).1 ?_
    rwa [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  · rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- **Linearly equivalent divisors have the same Riemann–Roch dimension**: multiplication by
`z` is a `k`-isomorphism `L(D + div z) ≃ L(D)`. -/
theorem riemannRochDim_add_divisor {z : F} (hz : z ≠ 0) (D : Divisor k F) :
    riemannRochDim k (D + divisor k z) = riemannRochDim k D := by
  rw [riemannRochDim_def, riemannRochDim_def, ← map_mulLeft_riemannRochSpace hz D]
  exact (Submodule.equivMapOfInjective (LinearMap.mulLeft k z)
    (fun _ _ h ↦ mul_left_cancel₀ hz h) _).finrank_eq

/-- A divisor with a nonzero Riemann–Roch space is linearly equivalent to an effective one. -/
theorem exists_ne_zero_mem_riemannRochSpace {D : Divisor k F} (h : 0 < riemannRochDim k D) :
    ∃ z : F, z ≠ 0 ∧ 0 ≤ divisor k z + D := by
  have hne : riemannRochSpace k D ≠ ⊥ := fun hbot ↦ by
    rw [riemannRochDim_def, hbot, finrank_bot] at h
    lia
  obtain ⟨z, hz, hz0⟩ := Submodule.ne_bot_iff _ |>.1 hne
  exact ⟨z, hz0, Finsupp.le_def.2 fun p ↦ by
    simpa using (mem_riemannRochSpace_iff_of_ne_zero hz0).1 hz p⟩

variable (k F) in
/-- **The genus** of a function field of one variable: the largest value of `deg D + 1 - ℓ(D)`
(Stichtenoth I.4.15). The supremum is over a set of integers that is nonempty and — in
characteristic zero, by `FunctionField.exists_forall_deg_sub_riemannRochDim_le` — bounded
above. -/
noncomputable def genus : ℤ :=
  sSup {n : ℤ | ∃ D : Divisor k F, n = Divisor.deg D + 1 - riemannRochDim k D}

/-! ### Riemann's inequality and the genus -/

section Riemann

variable [CharZero k]

/-- The difference `deg D - ℓ(D)` grows with the divisor (Stichtenoth I.4.8, rearranged). -/
theorem deg_sub_riemannRochDim_mono {D D' : Divisor k F} (h : D ≤ D') :
    Divisor.deg D - riemannRochDim k D ≤ Divisor.deg D' - riemannRochDim k D' := by
  have := riemannRochDim_le_of_le h
  lia

/-- **The lower bound behind Riemann's inequality.** For a transcendental `x` with pole divisor
`B` there is an effective `C` with `ℓ(rB + C) ≥ (r+1)[F : k(x)]` for every `r`: the functions
`x^j u_i`, for `j ≤ r` and `u` a `k(x)`-basis of `F` whose poles `C` bounds, are `k`-linearly
independent and lie in `L(rB + C)`. -/
theorem exists_nonneg_and_forall_le_riemannRochDim {x : F} (hx : Transcendental k x) :
    ∃ C : Divisor k F, 0 ≤ C ∧ ∀ r : ℕ,
      (r + 1) * Module.finrank ↥k⟮x⟯ F
        ≤ riemannRochDim k ((r : ℤ) • poleDivisor k x + C) := by
  have hfd := Algebra.IsFunctionField.finiteDimensional_adjoin hx
  have hsep := Algebra.IsFunctionField.isSeparable_adjoin hx
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ isAlgebraic_zero)
  let u : Basis (Fin (Module.finrank ↥k⟮x⟯ F)) ↥k⟮x⟯ F := Module.finBasis _ _
  refine ⟨∑ i, poleDivisor k (u i), Finset.sum_nonneg fun i _ ↦ poleDivisor_nonneg _, fun r ↦ ?_⟩
  set B := poleDivisor k x with hB
  set C := ∑ i, poleDivisor k (u i) with hC
  set f : Fin (r + 1) × Fin (Module.finrank ↥k⟮x⟯ F) → F :=
    fun q ↦ x ^ (q.1 : ℕ) * u q.2 with hf
  -- the family lies in `L(rB + C)`
  have hmem : ∀ q, f q ∈ riemannRochSpace k ((r : ℤ) • B + C) := by
    rintro ⟨j, i⟩
    have hu0 : u i ≠ 0 := u.ne_zero i
    have hne : x ^ (j : ℕ) * u i ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) hu0
    refine (mem_riemannRochSpace_iff_of_ne_zero hne).2 fun p ↦ ?_
    have hBval : B p = max (-p.ord x) 0 := by rw [hB, poleDivisor_apply]
    have hBx : 0 ≤ p.ord x + B p := by
      have := le_max_left (-p.ord x) 0
      rw [hBval]
      lia
    have hBp : 0 ≤ B p := by rw [hBval]; exact le_max_right _ _
    have hCle : poleDivisor k (u i) p ≤ C p := by
      rw [hC, Finsupp.finsetSum_apply]
      exact Finset.single_le_sum (f := fun i' ↦ poleDivisor k (u i') p)
        (fun i' _ ↦ by simp) (Finset.mem_univ i)
    have hCu : 0 ≤ p.ord (u i) + C p := by
      have := le_max_left (-p.ord (u i)) 0
      rw [poleDivisor_apply] at hCle
      lia
    have hjr : ((j : ℕ) : ℤ) ≤ r := by exact_mod_cast j.is_le
    have h1 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) * (p.ord x + B p) :=
      mul_nonneg (by positivity) hBx
    have h2 : (0 : ℤ) ≤ ((r : ℤ) - (j : ℕ)) * B p := mul_nonneg (by lia) hBp
    have h3 : ((j : ℕ) : ℤ) * p.ord x + (r : ℤ) * B p
        = ((j : ℕ) : ℤ) * (p.ord x + B p) + ((r : ℤ) - (j : ℕ)) * B p := by ring
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      p.ord_mul (pow_ne_zero _ hx0) hu0, p.ord_pow]
    lia
  -- and is linearly independent over `k`
  have hgen : Transcendental k (⟨x, mem_adjoin_simple_self k x⟩ : ↥k⟮x⟯) := by
    rw [← transcendental_algebraMap_iff (A := F) (algebraMap (↥k⟮x⟯) F).injective]
    exact hx
  have hb : LinearIndependent k (fun j : Fin (r + 1) ↦
      (⟨x, mem_adjoin_simple_self k x⟩ : ↥k⟮x⟯) ^ (j : ℕ)) :=
    (Transcendental.linearIndependent_pow hgen).comp _ Fin.val_injective
  -- `have … ; exact` and not a term: as a term the expected type is unified eagerly and
  -- elaboration times out at `whnf`.
  have hli : LinearIndependent k f := by
    have := linearIndependent_smul (R := k) (S := ↥k⟮x⟯) (A := F) hb u.linearIndependent
    exact this
  have hsub : Submodule.span k (Set.range f) ≤ riemannRochSpace k ((r : ℤ) • B + C) :=
    Submodule.span_le.2 (by rintro _ ⟨q, rfl⟩; exact hmem q)
  have hmono := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hmono
  exact hmono

/-- **Riemann's inequality** (Stichtenoth I.4.14): `deg D - ℓ(D)` is bounded above, uniformly
in `D`. Every divisor is dominated, up to linear equivalence, by one of the form `rB + C` with
`B` the pole divisor of a separating element, and there `deg - ℓ` is bounded by `deg C - deg B`
because `ℓ(rB + C)` grows like `(r+1) deg B`. -/
theorem exists_forall_deg_sub_riemannRochDim_le :
    ∃ c : ℤ, ∀ D : Divisor k F, Divisor.deg D - riemannRochDim k D ≤ c := by
  obtain ⟨x, hx, hfd, hsep⟩ := Algebra.IsFunctionField.exists_separatingElement (k := k) (F := F)
  have := hfd
  have := hsep
  obtain ⟨C, hC0, hCle⟩ := exists_nonneg_and_forall_le_riemannRochDim hx
  set m := Module.finrank ↥k⟮x⟯ F with hm
  set B := poleDivisor k x with hB
  have hmpos : 0 < m := Module.finrank_pos
  have hdegB : Divisor.deg B = m := deg_poleDivisor hx
  refine ⟨Divisor.deg C - m, fun A ↦ ?_⟩
  set r : ℕ := (Divisor.deg A⁺).toNat with hr
  have hA0 : 0 ≤ Divisor.deg A⁺ := Divisor.deg_nonneg (posPart_nonneg A)
  have hrA : (r : ℤ) = Divisor.deg A⁺ := Int.toNat_of_nonneg hA0
  have hdegrBC : Divisor.deg ((r : ℤ) • B + C) = (r : ℤ) * m + Divisor.deg C := by
    rw [map_add, map_zsmul, hdegB, zsmul_eq_mul, Int.cast_id]
  -- `L(rB + C - A⁺)` is nonzero, so `A⁺` is dominated by `rB + C` up to linear equivalence
  have hsub : (r : ℤ) • B + C - A⁺ ≤ (r : ℤ) • B + C :=
    Finsupp.le_def.2 fun p ↦ by
      have := Finsupp.le_def.1 (posPart_nonneg A) p
      simp only [Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      lia
  have hgrow := riemannRochDim_le_of_le hsub
  rw [map_sub, hdegrBC] at hgrow
  have hlow : (r + 1) * m ≤ riemannRochDim k ((r : ℤ) • B + C) := hCle r
  have hle1 : r + 1 ≤ (r + 1) * m := Nat.le_mul_of_pos_right _ hmpos
  have h1 : (((r + 1) * m : ℕ) : ℤ) ≤ (riemannRochDim k ((r : ℤ) • B + C) : ℤ) := by
    exact_mod_cast hlow
  have h2 : ((r : ℕ) : ℤ) + 1 ≤ (((r + 1) * m : ℕ) : ℤ) := by exact_mod_cast hle1
  have hcast : (((r + 1) * m : ℕ) : ℤ) = (r : ℤ) * m + m := by push_cast; ring
  have hpos : 0 < riemannRochDim k ((r : ℤ) • B + C - A⁺) := by lia
  obtain ⟨z, hz0, hzle⟩ := exists_ne_zero_mem_riemannRochSpace hpos
  have hAle : A ≤ (r : ℤ) • B + C + divisor k z :=
    le_trans (le_posPart A) (Finsupp.le_def.2 fun p ↦ by
      have := Finsupp.le_def.1 hzle p
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      lia)
  calc Divisor.deg A - riemannRochDim k A
      ≤ Divisor.deg ((r : ℤ) • B + C + divisor k z)
          - riemannRochDim k ((r : ℤ) • B + C + divisor k z) :=
        deg_sub_riemannRochDim_mono hAle
    _ = Divisor.deg ((r : ℤ) • B + C) - riemannRochDim k ((r : ℤ) • B + C) := by
        rw [riemannRochDim_add_divisor hz0, map_add, deg_divisor, add_zero]
    _ ≤ Divisor.deg C - m := by
        rw [hdegrBC]
        lia

variable (k F) in
theorem bddAbove_setOf_deg_add_one_sub_riemannRochDim :
    BddAbove {n : ℤ | ∃ D : Divisor k F, n = Divisor.deg D + 1 - riemannRochDim k D} := by
  obtain ⟨c, hc⟩ := exists_forall_deg_sub_riemannRochDim_le (k := k) (F := F)
  exact ⟨c + 1, by rintro _ ⟨D, rfl⟩; have := hc D; lia⟩

theorem le_genus (D : Divisor k F) :
    Divisor.deg D + 1 - riemannRochDim k D ≤ genus k F :=
  le_csSup (bddAbove_setOf_deg_add_one_sub_riemannRochDim k F) ⟨D, rfl⟩

/-- **Riemann's inequality** in its usual form (Stichtenoth I.4.16). -/
theorem riemann (D : Divisor k F) :
    Divisor.deg D + 1 - genus k F ≤ riemannRochDim k D := by
  have := le_genus D
  lia

/-- The genus is attained: some divisor has `deg D + 1 - ℓ(D) = g`. -/
theorem exists_deg_add_one_sub_riemannRochDim_eq_genus :
    ∃ D : Divisor k F, Divisor.deg D + 1 - riemannRochDim k D = genus k F := by
  have hmem := Int.csSup_mem
    (s := {n : ℤ | ∃ D : Divisor k F, n = Divisor.deg D + 1 - riemannRochDim k D})
    ⟨_, ⟨(0 : Divisor k F), rfl⟩⟩ (bddAbove_setOf_deg_add_one_sub_riemannRochDim k F)
  obtain ⟨D, hD⟩ := hmem
  exact ⟨D, hD.symm⟩

/-- The genus is nonnegative when `k` is algebraically closed, since then `ℓ(0) = 1`. The same
proof works whenever `k` is merely algebraically closed *in* `F`, i.e. whenever
`riemannRochDim k 0 = 1`. -/
theorem genus_nonneg [IsAlgClosed k] : 0 ≤ genus k F := by
  have h := le_genus (0 : Divisor k F)
  rw [map_zero, riemannRochDim_zero_eq_one] at h
  push_cast at h
  lia

/-- **Riemann's theorem** (Stichtenoth I.4.17): beyond some degree the Riemann–Roch dimension is
exactly `deg D + 1 - g`. The sharp bound `deg D ≥ 2g - 1` needs duality and is not proved
here. -/
theorem exists_forall_riemannRochDim_eq :
    ∃ c : ℤ, ∀ D : Divisor k F, c ≤ Divisor.deg D →
      (riemannRochDim k D : ℤ) = Divisor.deg D + 1 - genus k F := by
  obtain ⟨A, hA⟩ := exists_deg_add_one_sub_riemannRochDim_eq_genus (k := k) (F := F)
  refine ⟨Divisor.deg A + genus k F, fun D hD ↦ ?_⟩
  have h1 : Divisor.deg (D - A) + 1 - genus k F ≤ riemannRochDim k (D - A) := riemann _
  rw [map_sub] at h1
  have hpos : 0 < riemannRochDim k (D - A) := by lia
  obtain ⟨z, hz0, hzle⟩ := exists_ne_zero_mem_riemannRochSpace hpos
  have hAle : A ≤ D + divisor k z := Finsupp.le_def.2 fun p ↦ by
    have := Finsupp.le_def.1 hzle p
    simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    lia
  have hmono := deg_sub_riemannRochDim_mono hAle
  rw [riemannRochDim_add_divisor hz0, map_add, deg_divisor, add_zero] at hmono
  have := le_genus D
  lia

end Riemann

end FunctionField
