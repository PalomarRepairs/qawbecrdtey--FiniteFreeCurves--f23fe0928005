module

public import Mathlib.Algebra.Module.Submodule.Union
public import ToMathlib.NumberTheory.FunctionField.Differential

@[expose] public section

/-!
# Base points, the pencil trick, and projective normality

Destined for a new file `Mathlib/NumberTheory/FunctionField/BasePointFree.lean`, above the
Riemann–Roch theorem; being a new file it costs no import of an existing one, and its one
outside import, `Mathlib/Algebra/Module/Submodule/Union.lean`, carries only `Field`, `Dual` and
`Cardinal`.

The linear system of a divisor `D` of large degree has no base point: for each place `p` some
function of `L(D)` has a pole at `p` of the full order `D p` that `D` allows
(`FunctionField.exists_ord_eq_neg`). Over an algebraically closed field of constants one can do
better and find **two** functions of `L(D)` with no common zero
(`FunctionField.exists_pencil`), because a vector space over an infinite field is not a finite
union of proper subspaces. The same fact gives one function with the full pole order at every
place of a finite set (`FunctionField.exists_forall_ord_eq_neg`), and hence **a function whose
poles are exactly a prescribed finite set of places**
(`FunctionField.exists_forall_mem_iff_notMem`), which is what makes the ring of functions regular
off a finite set a chart
(`FunctionField.exists_holomorphyRing_compl_eq_chart`).

Such a pencil computes products of Riemann–Roch spaces. The kernel of
`(f, g) ↦ u₁ f + u₂ g` on `L(D) ⊕ L(D)` is `L(D - A)`, embedded as `h ↦ (h u₂, - h u₁)`
(`FunctionField.eq_mul_of_mul_add_mul_eq_zero`, **the base-point-free pencil trick**), so the
image has dimension `2 ℓ(D) - ℓ(D - A)`, which in the range where Riemann–Roch is sharp is
`ℓ(A + D)` on the nose. Hence **`L(A) · L(D) = L(A + D)`**
(`FunctionField.riemannRochSpace_mul_eq_of_le_deg`) — projective normality in the range that
matters, with no vector bundles, no `H¹` vanishing and no Castelnuovo–Mumford regularity.

For `deg D` small the pencil no longer suffices: at `D = A`, with `deg A ≥ 2g - 1`, its image
`u₁ L(A) + u₂ L(A)` has dimension `2 ℓ(A) - 1 = ℓ(2A) - g`, short of `L(2A)` as soon as
`g > 0`. That is why this file proves the section ring `⨁ₘ L(mA)` generated in degrees `1` and
`2` only. (For `deg A ≥ 2g + 1` it *is* generated in degree `1` — Castelnuovo–Mattuck–Mumford —
but that needs more than one pencil, and nothing in this library uses it.)
-/

open Module

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

/-! ### Base points -/

/-- A nonzero function of `L(D)` misses `L(D - p)` exactly when its pole at `p` has the full
order `D p` that `D` allows. The place `p` is a *base point* of `L(D)` when no such function
exists, that is, when `L(D - p) = L(D)`. -/
theorem notMem_riemannRochSpace_sub_single_iff {D : Divisor k F} {p : Place k F} {v : F}
    (hv : v ∈ riemannRochSpace k D) :
    v ∉ riemannRochSpace k (D - Finsupp.single p 1) ↔ v ≠ 0 ∧ p.ord v = -D p := by
  constructor
  · intro hv'
    have hv0 : v ≠ 0 := by rintro rfl; exact hv' (Submodule.zero_mem _)
    refine ⟨hv0, ?_⟩
    rw [mem_riemannRochSpace_iff_of_ne_zero hv0] at hv
    rw [mem_riemannRochSpace_iff_of_ne_zero hv0] at hv'
    push Not at hv'
    obtain ⟨q, hq⟩ := hv'
    have hvp := hv p
    rcases eq_or_ne p q with rfl | hqp
    · simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at hq
      lia
    · exfalso
      have := hv q
      simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne' hqp] at hq
      lia
  · rintro ⟨hv0, hord⟩
    rw [mem_riemannRochSpace_iff_of_ne_zero hv0]
    push Not
    exact ⟨p, by simp [hord]⟩

variable [CharZero k]

/-- **A place of small degree is no base point.** If `deg D` exceeds `2g - 1` by at least the
degree of `p`, then `ℓ(D - p) < ℓ(D)`, so some function of `L(D)` has a pole at `p` of the full
order `D p`. -/
theorem exists_ord_eq_neg {D : Divisor k F} {p : Place k F}
    (h : 2 * genus k F - 1 + p.degree ≤ Divisor.deg D) :
    ∃ v ∈ riemannRochSpace k D, v ≠ 0 ∧ p.ord v = -D p := by
  have hp : (1 : ℤ) ≤ p.degree := by exact_mod_cast p.degree_pos
  have hdeg : Divisor.deg (D - Finsupp.single p 1) = Divisor.deg D - p.degree := by
    rw [map_sub, Divisor.deg_single]; ring
  have hle : riemannRochSpace k (D - Finsupp.single p 1) ≤ riemannRochSpace k D :=
    riemannRochSpace_mono (Divisor.sub_single_le D p)
  have h1 : (riemannRochDim k D : ℤ) = Divisor.deg D + 1 - genus k F :=
    riemannRochDim_eq_of_le_deg (by lia)
  have h2 : (riemannRochDim k (D - Finsupp.single p 1) : ℤ)
      = Divisor.deg D - p.degree + 1 - genus k F := by
    rw [riemannRochDim_eq_of_le_deg (by lia), hdeg]
  have hlt : riemannRochSpace k (D - Finsupp.single p 1) < riemannRochSpace k D := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rw [riemannRochDim_def] at h1 h2
    rw [heq] at h2
    lia
  obtain ⟨v, hvD, hvsub⟩ := IsConcreteLE.exists_of_lt hlt
  obtain ⟨hv0, hord⟩ := (notMem_riemannRochSpace_sub_single_iff hvD).1 hvsub
  exact ⟨v, hvD, hv0, hord⟩

variable [IsAlgClosed k]

/-- **`L(D)` has no base point once `2g ≤ deg D`**, the field of constants being algebraically
closed, so that every place has degree one. -/
theorem exists_ord_eq_neg_of_le_deg {D : Divisor k F} (h : 2 * genus k F ≤ Divisor.deg D)
    (p : Place k F) : ∃ v ∈ riemannRochSpace k D, v ≠ 0 ∧ p.ord v = -D p :=
  exists_ord_eq_neg (by simp only [p.degree_eq_one, Nat.cast_one]; lia)

/-- **Finitely many places are simultaneously no base points** once `2g ≤ deg D`: a single
nonzero function of `L(D)` has at every place of a finite set `S` a pole of the full order `D p`.
It has to avoid the finitely many proper subspaces `L(D - p)`, `p ∈ S`, of `L(D)`, which is
possible because `k` is infinite (`Submodule.exists_forall_notMem_of_forall_ne_top`) and none of
them is all of `L(D)` (`FunctionField.exists_ord_eq_neg_of_le_deg`). -/
theorem exists_forall_ord_eq_neg {D : Divisor k F} (h : 2 * genus k F ≤ Divisor.deg D)
    (S : Finset (Place k F)) :
    ∃ v ∈ riemannRochSpace k D, v ≠ 0 ∧ ∀ p ∈ S, p.ord v = -D p := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (Place k F))
  obtain ⟨u, hu, hu0, -⟩ := exists_ord_eq_neg_of_le_deg h p₀
  set V := riemannRochSpace k D
  -- the subspaces to avoid: `L(D - p)` for `p ∈ S`, plus `⊥` to keep `v` nonzero
  set P : Option ↥S → Submodule k ↥V := fun o ↦ o.elim ⊥ fun p ↦
    (riemannRochSpace k (D - Finsupp.single (p : Place k F) 1)).comap V.subtype with hPdef
  have hP : ∀ o, P o ≠ ⊤ := by
    rintro (_ | p) htop
    · have hmem : (⟨u, hu⟩ : ↥V) ∈ (⊥ : Submodule k ↥V) := by
        rw [show (⊥ : Submodule k ↥V) = ⊤ from htop]; trivial
      exact hu0 (Subtype.ext_iff.1 ((Submodule.mem_bot k).1 hmem))
    · obtain ⟨w, hw, hw0, hword⟩ := exists_ord_eq_neg_of_le_deg h (p : Place k F)
      have hmem : (⟨w, hw⟩ : ↥V) ∈ P (some p) := by rw [htop]; trivial
      exact (notMem_riemannRochSpace_sub_single_iff hw).2 ⟨hw0, hword⟩ hmem
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hP
  refine ⟨x, x.2, fun h0 ↦ hx none ((Submodule.mem_bot k).2 (Subtype.ext h0)), fun p hp ↦ ?_⟩
  exact ((notMem_riemannRochSpace_sub_single_iff x.2).1 (hx (some ⟨p, hp⟩))).2

/-- **A base-point-free pencil exists once `2g ≤ deg A`**: two functions of `L(A)` with no
common zero. One of them, `u₁`, is arbitrary; the other has the full pole order at the finitely
many zeros of `u₁` (`FunctionField.exists_forall_ord_eq_neg`). -/
theorem exists_pencil {A : Divisor k F} (hA : 2 * genus k F ≤ Divisor.deg A) :
    ∃ u₁ ∈ riemannRochSpace k A, ∃ u₂ ∈ riemannRochSpace k A, u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
      ∀ p : Place k F, p.ord u₁ + A p = 0 ∨ p.ord u₂ + A p = 0 := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (Place k F))
  obtain ⟨u₁, hu₁, hu₁0, -⟩ := exists_ord_eq_neg_of_le_deg hA p₀
  obtain ⟨u₂, hu₂, hu₂0, hord⟩ := exists_forall_ord_eq_neg hA (divisor k u₁ + A).support
  refine ⟨u₁, hu₁, u₂, hu₂, hu₁0, hu₂0, fun p ↦ ?_⟩
  by_cases hp : p ∈ (divisor k u₁ + A).support
  · exact Or.inr (by rw [hord p hp]; lia)
  · exact Or.inl (by simpa using hp)

/-- **A function with poles exactly on a finite set of places.** For every finite set `S` of
places some function of `F` is regular exactly off `S`: take a nonzero section of
`N • ∑_{p ∈ S} p` with the full pole order at every point of `S`, for `N` large. -/
theorem exists_forall_mem_iff_notMem (S : Finset (Place k F)) :
    ∃ u : F, ∀ p : Place k F, u ∈ p ↔ p ∉ S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨1, fun p ↦ by simp⟩
  set N : ℤ := 2 * genus k F + 1
  set D : Divisor k F := ∑ p ∈ S, Finsupp.single p N with hDdef
  have hD : ∀ p, D p = if p ∈ S then N else 0 := fun p ↦ by
    simp [hDdef, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hdeg : 2 * genus k F ≤ Divisor.deg D := by
    have hN : 0 ≤ genus k F := genus_nonneg
    have : Divisor.deg D = S.card * N := by
      simp [hDdef, map_sum, Divisor.deg_single, Place.degree_eq_one]
    have hc : (1 : ℤ) ≤ S.card := by exact_mod_cast hS.card_pos
    rw [this]
    calc 2 * genus k F ≤ N := by lia
      _ ≤ S.card * N := le_mul_of_one_le_left (by lia) hc
  obtain ⟨v, hv, hv0, hord⟩ := exists_forall_ord_eq_neg hdeg S
  refine ⟨v, fun p ↦ ?_⟩
  by_cases hp : p ∈ S
  · simp only [hp, not_true_eq_false, iff_false]
    rw [← Place.ord_neg_iff, hord p hp, hD, ite_eq_left hp]
    have : 0 ≤ genus k F := genus_nonneg
    lia
  · simp only [hp, not_false_eq_true, iff_true]
    rw [← Place.ord_nonneg_iff]
    have := (mem_riemannRochSpace_iff_of_ne_zero hv0).1 hv p
    rw [hD, ite_eq_right hp] at this
    lia

/-! ### The pencil trick -/

omit [CharZero k] [IsAlgClosed k] in
/-- **The base-point-free pencil trick.** If `u₁` and `u₂` have no common zero as sections of
`A` — that is, at every place at least one of them attains the order `-A p` — then a relation
`u₁ f + u₂ g = 0` with `f, g ∈ L(D)` comes from a single `h ∈ L(D - A)`, as `f = h u₂` and
`g = -h u₁`. Membership of `u₁, u₂` in `L(A)` is not used: the hypothesis that carries the proof
is `hcop` alone. -/
theorem eq_mul_of_mul_add_mul_eq_zero {A D : Divisor k F} {u₁ u₂ : F} (hu₁ : u₁ ≠ 0)
    (hu₂ : u₂ ≠ 0) (hcop : ∀ p : Place k F, p.ord u₁ + A p = 0 ∨ p.ord u₂ + A p = 0)
    {f g : F} (hf : f ∈ riemannRochSpace k D) (hg : g ∈ riemannRochSpace k D)
    (hfg : u₁ * f + u₂ * g = 0) :
    ∃ h ∈ riemannRochSpace k (D - A), f = h * u₂ ∧ g = -(h * u₁) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [mul_zero, zero_add] at hfg
    refine ⟨0, Submodule.zero_mem _, by ring, ?_⟩
    rw [(mul_eq_zero.1 hfg).resolve_left hu₂]
    ring
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero, add_zero] at hfg
    exact hf0 ((mul_eq_zero.1 hfg).resolve_left hu₁)
  refine ⟨f / u₂, ?_, by field_simp, ?_⟩
  · refine (mem_riemannRochSpace_iff_of_ne_zero (div_ne_zero hf0 hu₂)).2 fun p ↦ ?_
    have hfp := (mem_riemannRochSpace_iff_of_ne_zero hf0).1 hf p
    have hgp := (mem_riemannRochSpace_iff_of_ne_zero hg0).1 hg p
    have hdiv : p.ord (f / u₂) = p.ord f - p.ord u₂ := by
      rw [div_eq_mul_inv, p.ord_mul hf0 (inv_ne_zero hu₂), p.ord_inv]; ring
    have hbal : p.ord u₁ + p.ord f = p.ord u₂ + p.ord g := by
      have hcg := congrArg p.ord (eq_neg_of_add_eq_zero_left hfg)
      rwa [p.ord_mul hu₁ hf0, p.ord_neg, p.ord_mul hu₂ hg0] at hcg
    simp only [Finsupp.sub_apply, hdiv]
    rcases hcop p with hc | hc <;> lia
  · rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff hu₂]
    linear_combination hfg

/-! ### Projective normality -/

section Mul

omit [CharZero k] [IsAlgClosed k]

/-- Orders add, so the product of two Riemann–Roch spaces is bounded by the Riemann–Roch space
of the sum. This is what makes `⨁ₘ L(mA)` a ring. -/
theorem riemannRochSpace_mul_le (A D : Divisor k F) :
    riemannRochSpace k A * riemannRochSpace k D ≤ riemannRochSpace k (A + D) := by
  refine Submodule.mul_le.2 fun u hu v hv ↦ ?_
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  refine (mem_riemannRochSpace_iff_of_ne_zero (mul_ne_zero hu0 hv0)).2 fun p ↦ ?_
  have h1 := (mem_riemannRochSpace_iff_of_ne_zero hu0).1 hu p
  have h2 := (mem_riemannRochSpace_iff_of_ne_zero hv0).1 hv p
  rw [p.ord_mul hu0 hv0]
  simp only [Finsupp.add_apply]
  lia

/-- The elementwise form of `riemannRochSpace_mul_le`: a section of `A` times a section of `D` is
a section of `A + D`. -/
theorem mul_mem_riemannRochSpace {A D : Divisor k F} {u v : F}
    (hu : u ∈ riemannRochSpace k A) (hv : v ∈ riemannRochSpace k D) :
    u * v ∈ riemannRochSpace k (A + D) :=
  riemannRochSpace_mul_le A D (Submodule.mul_mem_mul hu hv)

end Mul

/-- **Projective normality in large degree**: `L(A) · L(D) = L(A + D)` as soon as `L(A)` is
base-point-free and `deg D` is at least `deg A + 2g - 1`. The inclusion `≤` is
`FunctionField.riemannRochSpace_mul_le`; the reverse is a dimension count, the pencil trick
making the image of `(f, g) ↦ u₁ f + u₂ g` of dimension `2 ℓ(D) - ℓ(D - A)`, which Riemann–Roch
evaluates to `ℓ(A + D)`. -/
theorem riemannRochSpace_mul_eq_of_le_deg {A D : Divisor k F}
    (hA : 2 * genus k F ≤ Divisor.deg A)
    (hD : Divisor.deg A + 2 * genus k F - 1 ≤ Divisor.deg D) :
    riemannRochSpace k A * riemannRochSpace k D = riemannRochSpace k (A + D) := by
  have hg : 0 ≤ genus k F := genus_nonneg
  have hdegD : 2 * genus k F - 1 ≤ Divisor.deg D := by lia
  have hdegDA : 2 * genus k F - 1 ≤ Divisor.deg (D - A) := by rw [map_sub]; lia
  have hdegAD : 2 * genus k F - 1 ≤ Divisor.deg (A + D) := by rw [map_add]; lia
  obtain ⟨u₁, hu₁, u₂, hu₂, hu₁0, hu₂0, hcop⟩ := exists_pencil hA
  -- `(f, g) ↦ u₁ f + u₂ g`, and `h ↦ (h u₂, - h u₁)`
  have hmul : ∀ h ∈ riemannRochSpace k (D - A), ∀ u ∈ riemannRochSpace k A,
      h * u ∈ riemannRochSpace k D := fun h hh u hu ↦ by
    have := mul_mem_riemannRochSpace hh hu
    rwa [sub_add_cancel] at this
  set Φ : ↥(riemannRochSpace k D) × ↥(riemannRochSpace k D) →ₗ[k] F :=
    ((LinearMap.mulLeft k u₁).comp (riemannRochSpace k D).subtype).coprod
      ((LinearMap.mulLeft k u₂).comp (riemannRochSpace k D).subtype) with hΦdef
  set Ψ : ↥(riemannRochSpace k (D - A)) →ₗ[k]
      ↥(riemannRochSpace k D) × ↥(riemannRochSpace k D) :=
    (LinearMap.codRestrict _ ((LinearMap.mulRight k u₂).comp
        (riemannRochSpace k (D - A)).subtype) fun h ↦ hmul h h.2 u₂ hu₂).prod
      (LinearMap.codRestrict _ (-((LinearMap.mulRight k u₁).comp
        (riemannRochSpace k (D - A)).subtype)) fun h ↦ by
          simpa using Submodule.neg_mem _ (hmul h h.2 u₁ hu₁)) with hΨdef
  have hΨinj : Function.Injective Ψ := by
    refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun h hh ↦ ?_)
    have : (h : F) * u₂ = 0 := congrArg (fun y ↦ (y.1 : F)) hh
    exact Subtype.ext ((mul_eq_zero.1 this).resolve_right hu₂0)
  have hker : LinearMap.ker Φ = LinearMap.range Ψ := by
    refine le_antisymm (fun fg hfg ↦ ?_) (fun fg hfg ↦ ?_)
    · obtain ⟨h, hh, hf, hg⟩ := eq_mul_of_mul_add_mul_eq_zero hu₁0 hu₂0 hcop fg.1.2 fg.2.2 hfg
      exact ⟨⟨h, hh⟩, Prod.ext (Subtype.ext hf.symm) (Subtype.ext hg.symm)⟩
    · obtain ⟨h, rfl⟩ := hfg
      change u₁ * ((h : F) * u₂) + u₂ * -((h : F) * u₁) = 0
      ring
  have hkerrank : finrank k ↥(LinearMap.ker Φ) = riemannRochDim k (D - A) := by
    rw [hker, LinearMap.finrank_range_of_inj hΨinj, riemannRochDim_def]
  have hrank : finrank k ↥(LinearMap.range Φ) + riemannRochDim k (D - A)
      = 2 * riemannRochDim k D := by
    rw [← hkerrank, Φ.finrank_range_add_finrank_ker, Module.finrank_prod, riemannRochDim_def]
    ring
  -- the image is contained in the product, which is contained in `L(A + D)`
  have hrange : LinearMap.range Φ ≤ riemannRochSpace k A * riemannRochSpace k D := by
    rintro y ⟨fg, rfl⟩
    exact Submodule.add_mem _ (Submodule.mul_mem_mul hu₁ fg.1.2) (Submodule.mul_mem_mul hu₂ fg.2.2)
  refine le_antisymm (riemannRochSpace_mul_le A D) ?_
  have hle : LinearMap.range Φ ≤ riemannRochSpace k (A + D) :=
    hrange.trans (riemannRochSpace_mul_le A D)
  have heq : LinearMap.range Φ = riemannRochSpace k (A + D) := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have e1 := riemannRochDim_eq_of_le_deg hdegD
    have e2 := riemannRochDim_eq_of_le_deg hdegDA
    have e3 := riemannRochDim_eq_of_le_deg hdegAD
    rw [map_sub] at e2
    rw [map_add] at e3
    rw [← riemannRochDim_def]
    lia
  exact heq ▸ hrange

end FunctionField
