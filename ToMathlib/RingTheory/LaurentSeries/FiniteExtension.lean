module

public import Mathlib.FieldTheory.PrimitiveElement
public import ToMathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import ToMathlib.RingTheory.LaurentSeries.NewtonPuiseux
public import ToMathlib.RingTheory.LaurentSeries.Ramified
public import ToMathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

/-!
# The finite extensions of `K⸨X⸩`

Over an algebraically closed field `K` of characteristic zero, every finite extension of `K⸨X⸩`
is one of the ramified extensions `K((x)) ⊆ K((x ^ (1/e)))` of
`ToMathlib/RingTheory/LaurentSeries/Ramified.lean`: it is isomorphic to `K⸨X⸩` itself, as an
algebra over `LaurentSeries.expand K e`. Over a field `R` inside such a `K` every finite
extension of `R⸨X⸩` at least embeds into one of them.

Destined for a new file of Mathlib, say `Mathlib/RingTheory/LaurentSeries/FiniteExtension.lean`,
next to the ramified extensions and the Newton–Puiseux theorem.

* `LaurentSeries.exists_ringEquiv_expand`: the classification over an algebraically closed field.
* `LaurentSeries.exists_ringHom_mapRingHom`: the embedding over a subfield of one.

The proof is the Newton–Puiseux theorem plus a count. A generator `α` of `L` has a minimal
polynomial with a root `y ∈ K⸨X⸩` after some substitution `X ↦ X ^ e`, so `L` embeds into
`K⸨X⸩` over `LaurentSeries.expand K e`; taking `e` least, no nontrivial rescaling by an `e`-th
root of unity fixes `y`, because a rescaling that does makes `y` a series in `X ^ d` and lets
`e` be divided by `d`. The `e` rescalings then send `y` to `e` distinct roots of its minimal
polynomial over the series in `X ^ e`, so `y` has degree at least `e` over them; but `K⸨X⸩`
itself has degree exactly `e` (`LaurentSeries.finrank_fieldRange_expand`), so the embedding is
onto.
-/
open Polynomial IntermediateField Module

namespace LaurentSeries

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
variable {L : Type*} [Field L] [Algebra K⸨X⸩ L] [FiniteDimensional K⸨X⸩ L]

/-- If the minimal polynomial of a generator of `L` has a root in `K⸨X⸩` after the substitution
`X ↦ X ^ e`, then `L` is one of the ramified extensions. The proof descends on `e`. -/
theorem exists_ringEquiv_expand_of_isRoot {α : L} (hα : K⸨X⸩⟮α⟯ = ⊤) (e : ℕ) :
    ∀ (he : e ≠ 0) (y : K⸨X⸩), ((minpoly K⸨X⸩ α).map (expand K e he)).IsRoot y →
      ∃ (d : ℕ) (hd : d ≠ 0) (φ : L ≃+* K⸨X⸩),
        ∀ z : K⸨X⸩, φ (algebraMap K⸨X⸩ L z) = expand K d hd z := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  intro he y hy
  by_cases hstab : ∀ u : Kˣ, u ^ e = 1 → rescale u y = y → u = 1
  · -- No rescaling by an `e`-th root of unity fixes `y`, so its orbit has `e` elements.
    obtain ⟨ψ, hψa, hψy⟩ := exists_ringHom_of_isRoot hα (expand K e he) hy
    have hNZ : NeZero ((e : ℕ) : K) := ⟨Nat.cast_ne_zero.2 he⟩
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_units_isPrimitiveRoot K e
    have hyint : IsIntegral (expand K e he).fieldRange y := IsIntegral.of_finite _ _
    have hmap : ((minpoly (expand K e he).fieldRange y).map
        (algebraMap (expand K e he).fieldRange K⸨X⸩)) ≠ 0 :=
      Polynomial.map_ne_zero (minpoly.ne_zero hyint)
    have hpow : ∀ m : ℕ, (ζ ^ m) ^ e = 1 := fun m ↦ by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hroots : ∀ i : Fin e, rescale (ζ ^ (i : ℕ)) y ∈
        ((minpoly (expand K e he).fieldRange y).map
          (algebraMap (expand K e he).fieldRange K⸨X⸩)).roots := by
      intro i
      refine (Polynomial.mem_roots hmap).2 ?_
      rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def,
        ← coe_rescaleAlgHom he (hpow (i : ℕ)), Polynomial.aeval_algHom_apply, minpoly.aeval,
        map_zero]
    have hinj : Function.Injective fun i : Fin e ↦ rescale (ζ ^ (i : ℕ)) y := by
      intro i j hij
      have hij' : rescale (ζ ^ (i : ℕ)) y = rescale (ζ ^ (j : ℕ)) y := hij
      have hfix : rescale ((ζ ^ (j : ℕ))⁻¹ * ζ ^ (i : ℕ)) y = y := by
        have hc := congrArg (⇑(rescale ((ζ ^ (j : ℕ))⁻¹))) hij'
        rwa [rescale_rescale, rescale_rescale, inv_mul_cancel, rescale_one,
          RingHom.id_apply] at hc
      have h1 := hstab _ (by rw [mul_pow, inv_pow, hpow, hpow, inv_one, one_mul]) hfix
      exact (Fin.ext (hζ.pow_inj j.isLt i.isLt (inv_mul_eq_one.1 h1))).symm
    have hcard : e ≤ (minpoly (expand K e he).fieldRange y).natDegree := by
      classical
      have hsub : (Finset.image (fun i : Fin e ↦ rescale (ζ ^ (i : ℕ)) y) Finset.univ).val ⊆
          ((minpoly (expand K e he).fieldRange y).map
            (algebraMap (expand K e he).fieldRange K⸨X⸩)).roots := by
        intro z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hz)
        exact hroots i
      have hle := Polynomial.card_le_degree_of_subset_roots hsub
      rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        Polynomial.natDegree_map] at hle
    -- Hence `y` generates `K⸨X⸩` over the series in `X ^ e`, and `ψ` is onto.
    have hub : (minpoly (expand K e he).fieldRange y).natDegree ≤ e := by
      have hle := minpoly.natDegree_le (A := (expand K e he).fieldRange) y
      rwa [finrank_fieldRange_expand he] at hle
    have htop : IntermediateField.adjoin (expand K e he).fieldRange {y} = ⊤ := by
      refine IntermediateField.eq_of_le_of_finrank_eq le_top ?_
      rw [IntermediateField.adjoin.finrank hyint, IntermediateField.finrank_top',
        finrank_fieldRange_expand he]
      exact le_antisymm hub hcard
    have hmem : ∀ c : (expand K e he).fieldRange,
        algebraMap (expand K e he).fieldRange K⸨X⸩ c ∈ ψ.fieldRange := by
      intro c
      obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.1 c.2
      exact ⟨algebraMap K⸨X⸩ L z, (hψa z).trans hz⟩
    have hA : ψ.fieldRange.toIntermediateField hmem = ⊤ := by
      refine top_le_iff.1 ?_
      rw [← htop]
      exact IntermediateField.adjoin_le_iff.2 (by rintro z (rfl : z = y); exact ⟨α, hψy⟩)
    have hsurj : Function.Surjective ψ := fun x ↦ by
      have hx : x ∈ ψ.fieldRange.toIntermediateField hmem := by
        rw [hA]; exact IntermediateField.mem_top
      exact hx
    exact ⟨e, he, RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩, hψa⟩
  · -- Some rescaling fixes `y`, so `y` is a series in `X ^ d` and `e` can be divided by `d`.
    push Not at hstab
    obtain ⟨u, hue, huy, hu1⟩ := hstab
    have hfin : IsOfFinOrder u := isOfFinOrder_iff_pow_eq_one.2 ⟨e, Nat.pos_of_ne_zero he, hue⟩
    have hd0 : orderOf u ≠ 0 := hfin.orderOf_pos.ne'
    have hd1' : orderOf u ≠ 1 := fun h ↦ hu1 (orderOf_eq_one_iff.1 h)
    have hd1 : 1 < orderOf u := by lia
    have hdvd : orderOf u ∣ e := orderOf_dvd_of_pow_eq_one hue
    obtain ⟨y', hy'⟩ := RingHom.mem_fieldRange.1
      ((rescale_eq_self_iff hd0 (IsPrimitiveRoot.orderOf u)).1 huy)
    have hq0 : e / orderOf u ≠ 0 :=
      Nat.div_ne_zero_iff.2 ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero he) hdvd⟩
    refine ih (e / orderOf u) (Nat.div_lt_self (Nat.pos_of_ne_zero he) hd1) hq0 y' ?_
    have hfg : (expand K (orderOf u) hd0).comp (expand K (e / orderOf u) hq0) = expand K e he :=
      RingHom.ext fun x ↦ by
        rw [RingHom.comp_apply, expand_expand]
        exact expand_congr _ _ he (Nat.mul_div_cancel' hdvd) x
    have hcomp : (minpoly K⸨X⸩ α).map (expand K e he)
        = ((minpoly K⸨X⸩ α).map (expand K (e / orderOf u) hq0)).map (expand K (orderOf u) hd0) := by
      rw [Polynomial.map_map, hfg]
    rw [hcomp, ← hy', Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hy
    exact expand_injective (orderOf u) hd0 (by simpa using hy)

/-- **The finite extensions of `K⸨X⸩`** over an algebraically closed field of characteristic
zero: every one of them is a ramified extension `K((x)) ⊆ K((x ^ (1/e)))`, that is, is
isomorphic to `K⸨X⸩` as an algebra over `LaurentSeries.expand K e`. -/
theorem exists_ringEquiv_expand :
    ∃ (e : ℕ) (he : e ≠ 0) (φ : L ≃+* K⸨X⸩),
      ∀ z : K⸨X⸩, φ (algebraMap K⸨X⸩ L z) = expand K e he z := by
  have : CharZero K⸨X⸩ := algebraRat.charZero K⸨X⸩
  have : Algebra.IsSeparable K⸨X⸩ L := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K⸨X⸩ L
  obtain ⟨e, he, y, hy⟩ := exists_isRoot_map_expand (minpoly.monic (IsIntegral.of_finite K⸨X⸩ α))
    (minpoly.natDegree_pos (IsIntegral.of_finite K⸨X⸩ α))
  exact exists_ringEquiv_expand_of_isRoot hα e he y hy

section Embedding

variable {R C : Type*} [Field R] [Field C] [IsAlgClosed C] [CharZero C]
variable {M : Type*} [Field M] [Algebra R⸨X⸩ M] [FiniteDimensional R⸨X⸩ M]

/-- **Every finite extension of `R⸨X⸩` is contained in a field of Puiseux series.** If `C` is an
algebraically closed field of characteristic zero and `f : R →+* C`, then every finite extension
of `R⸨X⸩` embeds into `C⸨X⸩` over `X ↦ X ^ e` for some `e ≠ 0`; that is, into
`C((x ^ (1/e)))`. Over `ℝ ⊆ ℂ` this is the first half of the classification of the finite
extensions of `ℝ((x))`. -/
theorem exists_ringHom_mapRingHom (f : R →+* C) :
    ∃ (e : ℕ) (he : e ≠ 0) (ψ : M →+* C⸨X⸩), ∀ z : R⸨X⸩,
      ψ (algebraMap R⸨X⸩ M z) = expand C e he (HahnSeries.mapRingHom f z) := by
  have : CharZero R := f.charZero
  have : CharZero R⸨X⸩ := algebraRat.charZero R⸨X⸩
  have : Algebra.IsSeparable R⸨X⸩ M := inferInstance
  obtain ⟨α, hα⟩ := Field.exists_primitive_element R⸨X⸩ M
  have hint : IsIntegral R⸨X⸩ α := IsIntegral.of_finite _ _
  obtain ⟨e, he, y, hy⟩ := exists_isRoot_map_expand
    ((minpoly.monic hint).map (HahnSeries.mapRingHom f))
    (by rw [(minpoly.monic hint).natDegree_map]; exact minpoly.natDegree_pos hint)
  obtain ⟨ψ, hψ, -⟩ := exists_ringHom_of_isRoot hα
    ((expand C e he).comp (HahnSeries.mapRingHom f)) (by rw [← Polynomial.map_map]; exact hy)
  exact ⟨e, he, ψ, hψ⟩

end Embedding

end LaurentSeries
