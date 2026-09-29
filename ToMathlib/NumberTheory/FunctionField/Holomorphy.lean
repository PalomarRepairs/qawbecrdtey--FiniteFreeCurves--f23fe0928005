module

public import ToMathlib.NumberTheory.FunctionField.BasePointFree

@[expose] public section

/-!
# Holomorphy rings of a function field of one variable

Destined for a new file `Mathlib/NumberTheory/FunctionField/Holomorphy.lean`, above
`Mathlib/NumberTheory/FunctionField/BasePointFree.lean`. Being a new file it costs no import of an
existing one.

For a set `U` of places of `F/k`, `FunctionField.holomorphyRing k U` is the ring of the functions
regular at every place of `U` (Stichtenoth, §III.2). The affine curves inside the projective curve
of `F` are the holomorphy rings of the complements of finite nonempty sets of places, and they are
exactly the charts `FunctionField.chart k u` of `Chart.lean`:

* `FunctionField.holomorphyRing_setOf_mem_eq_chart`: for `t` transcendental, **the functions
  regular wherever `t` is are the functions integral over `k[t]`**. One inclusion is that a
  valuation ring is integrally closed (`FunctionField.chart_le`); the other, that a Dedekind
  domain is the intersection of the places containing it
  (`FunctionField.Place.mem_of_forall_mem_ofHeightOneSpectrum`).
* `FunctionField.exists_holomorphyRing_compl_eq_chart`: for `S` finite and nonempty, the ring of
  the functions regular off `S` is the chart of a transcendental element — any function whose
  poles are exactly `S` (`FunctionField.exists_forall_mem_iff_notMem`, which is Riemann–Roch).
* Hence such a ring is a Dedekind domain of finite type over `k` with fraction field `F`, not a
  field, and the places containing it are exactly the places off `S`.

The last two need `k` algebraically closed of characteristic zero (the first holds over any `k`,
for `t` with `F` finite and separable over `k(t)`): the existence of a function
with prescribed poles goes through Riemann–Roch in the form of `BasePointFree.lean`, and the
separability of `F` over `k(u)` for the function `u` it produces is free only in characteristic
zero.
-/

open IntermediateField

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

variable (k) in
/-- **The holomorphy ring of a set `U` of places**: the functions of `F` regular at every place of
`U`. -/
def holomorphyRing (U : Set (Place k F)) : Subalgebra k F where
  carrier := {z | ∀ p ∈ U, z ∈ p}
  mul_mem' hx hy p hp := mul_mem (hx p hp) (hy p hp)
  add_mem' hx hy p hp := add_mem (hx p hp) (hy p hp)
  algebraMap_mem' c p _ := p.algebraMap_mem c

theorem mem_holomorphyRing {U : Set (Place k F)} {z : F} :
    z ∈ holomorphyRing k U ↔ ∀ p ∈ U, z ∈ p :=
  Iff.rfl

theorem holomorphyRing_le_toSubalgebra {U : Set (Place k F)} {p : Place k F} (hp : p ∈ U) :
    holomorphyRing k U ≤ p.toSubalgebra :=
  fun _ hz ↦ hz p hp

section Chart

variable {t : F} (ht : Transcendental k t) [FiniteDimensional (↥k⟮t⟯) F]
  [Algebra.IsSeparable (↥k⟮t⟯) F]

include ht in
/-- **The functions regular wherever `t` is are the functions integral over `k[t]`**: the
holomorphy ring of the places containing `t` is the chart of `t`. -/
theorem holomorphyRing_setOf_mem_eq_chart : holomorphyRing k {p | t ∈ p} = chart k t := by
  have := isDedekindDomain_chart ht
  have := isFractionRing_chart (k := k) (t := t)
  refine le_antisymm (fun z hz ↦ Place.mem_of_forall_mem_ofHeightOneSpectrum fun v ↦ hz _ ?_)
    fun z hz p hp ↦ chart_le hp p.mem_of_isIntegral hz
  exact Place.le_toSubalgebra_ofHeightOneSpectrum v (self_mem_chart k t)

end Chart

variable [Algebra.IsFunctionField k F] [CharZero k] [IsAlgClosed k]

/-- **The ring of functions regular off a finite nonempty set `S` of places is a chart**: that of
any function whose poles are exactly `S`, which exists by Riemann–Roch and is transcendental
because it has a pole. -/
theorem exists_holomorphyRing_compl_eq_chart {S : Finset (Place k F)} (hS : S.Nonempty) :
    ∃ u : F, Transcendental k u ∧ (∀ p : Place k F, u ∈ p ↔ p ∉ S) ∧
      holomorphyRing k (S : Set (Place k F))ᶜ = chart k u := by
  obtain ⟨u, hu⟩ := exists_forall_mem_iff_notMem S
  obtain ⟨p, hp⟩ := hS
  have ht : Transcendental k u := fun halg ↦
    (hu p).1 ((p.ord_nonneg_iff).1 (p.ord_eq_zero_of_isAlgebraic halg).ge) hp
  have := Algebra.IsFunctionField.finiteDimensional_adjoin (k := k) ht
  refine ⟨u, ht, hu, ?_⟩
  rw [← holomorphyRing_setOf_mem_eq_chart ht]
  congr 1
  ext q
  exact (hu q).symm

variable {S : Finset (Place k F)}

/-- The ring of functions regular off a finite nonempty set of places is a Dedekind domain. -/
theorem isDedekindDomain_holomorphyRing_compl (hS : S.Nonempty) :
    IsDedekindDomain (holomorphyRing k (S : Set (Place k F))ᶜ) := by
  obtain ⟨u, hu, -, heq⟩ := exists_holomorphyRing_compl_eq_chart hS
  have := Algebra.IsFunctionField.finiteDimensional_adjoin (k := k) hu
  rw [heq]
  exact isDedekindDomain_chart hu

/-- The ring of functions regular off a finite nonempty set of places has fraction field `F`. -/
theorem isFractionRing_holomorphyRing_compl (hS : S.Nonempty) :
    IsFractionRing (holomorphyRing k (S : Set (Place k F))ᶜ) F := by
  obtain ⟨u, hu, -, heq⟩ := exists_holomorphyRing_compl_eq_chart hS
  have := Algebra.IsFunctionField.finiteDimensional_adjoin (k := k) hu
  rw [heq]
  exact isFractionRing_chart

/-- The ring of functions regular off a finite nonempty set of places is a finitely generated
`k`-algebra. -/
theorem finiteType_holomorphyRing_compl (hS : S.Nonempty) :
    Algebra.FiniteType k (holomorphyRing k (S : Set (Place k F))ᶜ) := by
  obtain ⟨u, hu, -, heq⟩ := exists_holomorphyRing_compl_eq_chart hS
  have := Algebra.IsFunctionField.finiteDimensional_adjoin (k := k) hu
  rw [heq]
  exact finiteType_chart hu

/-- **The places containing the ring of functions regular off a finite set `S` are the places off
`S`**: those are the closed points of the affine curve it is the coordinate ring of. -/
theorem holomorphyRing_compl_le_toSubalgebra_iff {p : Place k F} :
    holomorphyRing k (S : Set (Place k F))ᶜ ≤ p.toSubalgebra ↔ p ∉ S := by
  refine ⟨fun h hp ↦ ?_, fun hp ↦ holomorphyRing_le_toSubalgebra hp⟩
  obtain ⟨u, hu⟩ := exists_forall_mem_iff_notMem S
  exact (hu p).1 (h fun q hq ↦ (hu q).2 hq) hp

/-- The ring of functions regular off a finite nonempty set of places is not a field: a function
with poles exactly on the set is regular off it, but its inverse is not, having a pole at a zero of
the function, which lies off the set. -/
theorem not_isField_holomorphyRing_compl (hS : S.Nonempty) :
    ¬ IsField (holomorphyRing k (S : Set (Place k F))ᶜ) := by
  obtain ⟨u, hu, hmem, -⟩ := exists_holomorphyRing_compl_eq_chart hS
  have := Algebra.IsFunctionField.finiteDimensional_adjoin (k := k) hu
  obtain ⟨p, hp⟩ := exists_ord_pos_of_transcendental hu
  have hpS : p ∉ S := (hmem p).1 ((p.ord_nonneg_iff).1 hp.le)
  have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ isAlgebraic_zero)
  intro hfield
  have hinS : u ∈ holomorphyRing k (S : Set (Place k F))ᶜ := fun q hq ↦ (hmem q).2 hq
  obtain ⟨v, hv⟩ := hfield.mul_inv_cancel (a := ⟨u, hinS⟩) fun h ↦ hu0 (congrArg Subtype.val h)
  have huv : (v : F) = u⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val hv)
  exact (p.ord_pos_iff).1 hp (huv ▸ v.2 p hpS)

end FunctionField
