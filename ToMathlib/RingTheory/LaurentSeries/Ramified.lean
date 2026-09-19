module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import ToMathlib.RingTheory.LaurentSeries

@[expose] public section

/-!
# The ramified extension `K⸨X⸩` of the Laurent series in `X ^ e`

The Laurent series in `X ^ e` form a subfield of `K⸨X⸩`, the range of `LaurentSeries.expand`,
over which `K⸨X⸩` has degree `e` with basis `1, X, …, X ^ (e - 1)`; and when `K` has a primitive
`e`-th root of unity, the `e` rescalings by `e`-th roots of unity are automorphisms of `K⸨X⸩`
fixing exactly that subfield. These are the ramified extensions `K((x)) ⊆ K((x ^ (1/e)))`, and
over an algebraically closed field of characteristic zero every finite extension of `K⸨X⸩` is
one of them.

Destined for a new file of Mathlib, say `Mathlib/RingTheory/LaurentSeries/Ramified.lean`. It is
not part of `Mathlib/RingTheory/LaurentSeries.lean` because it needs field theory and roots of
unity, which that file does not.

* `LaurentSeries.basisExpand`, `LaurentSeries.finrank_fieldRange_expand`: the basis and the
  degree `e`.
* `LaurentSeries.rescale_eq_self_iff`: the fixed series of a rescaling.
* `LaurentSeries.rescaleAlgHom`: a rescaling as an algebra homomorphism over that subfield.
-/

namespace LaurentSeries

open HahnSeries Module

variable {K : Type*} [Field K] {e : ℕ} (he : e ≠ 0)

section Basis

/-- `1, X, …, X ^ (e - 1)` is a basis of `K⸨X⸩` over the subfield of Laurent series in `X ^ e`. -/
noncomputable def basisExpand : Basis (Fin e) (expand K e he).fieldRange K⸨X⸩ := by
  have hsmul : ∀ (c : (expand K e he).fieldRange) (x : K⸨X⸩), c • x = (c : K⸨X⸩) * x :=
    fun _ _ ↦ rfl
  refine Basis.mk (v := fun j ↦ single (j : ℤ) 1)
    (Fintype.linearIndependent_iff.2 fun g hg j ↦ ?_) fun x _ ↦ ?_
  · choose z hz using fun j : Fin e ↦ RingHom.mem_fieldRange.1 (g j).2
    have h0 : ∑ j : Fin e, expand K e he (z j) * single (j : ℤ) 1 = 0 := by
      simpa only [hsmul, hz] using hg
    rw [← Subtype.coe_inj, ← hz j, eq_zero_of_sum_expand_mul_single_eq_zero e he h0 j]
    simp
  · obtain ⟨c, hc⟩ := exists_sum_expand_mul_single e he x
    refine (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun j ↦ ⟨expand K e he (c j), RingHom.mem_fieldRange_self _ _⟩, ?_⟩
    simpa only [hsmul] using hc.symm

/-- `K⸨X⸩` is a finite extension of the Laurent series in `X ^ e`. -/
instance finiteDimensional_fieldRange_expand :
    FiniteDimensional (expand K e he).fieldRange K⸨X⸩ :=
  Module.Finite.of_basis (basisExpand he)

/-- `K⸨X⸩` has degree `e` over the Laurent series in `X ^ e`: the extension
`K((x)) ⊆ K((x ^ (1/e)))` is totally ramified of degree `e`. -/
theorem finrank_fieldRange_expand :
    Module.finrank (expand K e he).fieldRange K⸨X⸩ = e := by
  rw [Module.finrank_eq_card_basis (basisExpand he), Fintype.card_fin]

end Basis

section Rescale

variable {u : Kˣ}

/-- Rescaling by a primitive `e`-th root of unity fixes exactly the Laurent series in `X ^ e`.
So the subfield of series in `X ^ e` is the fixed field of the `e` rescalings, which is what
makes `K⸨X⸩` a ramified extension of it. -/
theorem rescale_eq_self_iff (hu : IsPrimitiveRoot u e) {x : K⸨X⸩} :
    rescale u x = x ↔ x ∈ (expand K e he).fieldRange := by
  rw [RingHom.mem_fieldRange, ← Set.mem_range]
  constructor
  · intro h
    refine (mem_range_expand_iff e he).2 fun n hn ↦ ?_
    by_contra hx
    refine hn ((hu.zpow_eq_one_iff_dvd n).1 (Units.val_eq_one.1 ?_))
    have hco := congrArg (fun z : K⸨X⸩ ↦ z.coeff n) h
    simp only [coeff_rescale] at hco
    exact (mul_eq_right₀ hx).1 hco
  · rintro ⟨y, rfl⟩
    exact rescale_expand u he hu.pow_eq_one y

/-- Rescaling by an `e`-th root of unity, as an algebra homomorphism over the subfield of Laurent
series in `X ^ e`. This is what sends roots of a polynomial over that subfield to roots. -/
noncomputable def rescaleAlgHom (hu : u ^ e = 1) :
    K⸨X⸩ →ₐ[(expand K e he).fieldRange] K⸨X⸩ :=
  { rescale u with
    commutes' := fun c ↦ by
      obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.1 c.2
      change rescale u (c : K⸨X⸩) = (c : K⸨X⸩)
      rw [← hz]
      exact rescale_expand u he hu z }

@[simp]
theorem coe_rescaleAlgHom (hu : u ^ e = 1) : ⇑(rescaleAlgHom he hu) = rescale u := rfl

end Rescale

end LaurentSeries
