module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import ToMathlib.Algebra.Polynomial.Splits
public import ToMathlib.RingTheory.LaurentSeries
public import ToMathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import ToMathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Real Laurent series: the ramified extensions are invisible to real rootedness

A polynomial over `ℝ⸨X⸩` that splits over a ramified extension `ℝ((x ^ (1/e)))` splits already
over `ℝ((x ^ (1/2)))` (`LaurentSeries.splits_map_expand_two`), and if it does so for *both*
orderings of `ℝ((x))` it splits over `ℝ((x))` itself
(`LaurentSeries.splits_of_splits_map_expand_rescale_neg_one`).

The two orderings of `ℝ((x))` are `x > 0` and `x < 0`, and passing from one to the other is the
substitution `x ↦ -x`, which on Laurent series is `LaurentSeries.rescale (-1)`. The real closure
of `ℝ((x))` for either of them is the field of real Puiseux series, the union of the
`ℝ((x ^ (1/e)))`, so the two hypotheses together say that the polynomial is real rooted over
`ℝ((x))`; that identification of the real closure is not formalized here, and none of the
statements below mention it.

The complexification is also recorded: `ℂ⸨X⸩` is generated over `ℝ⸨X⸩` by a square root of `-1`
(`LaurentSeries.exists_eq_add_mul_I`), coefficientwise.

Destined for a new file of Mathlib, say `Mathlib/RingTheory/LaurentSeries/Real.lean`. Beside the
Laurent series files it needs `Mathlib/Analysis/Complex/Polynomial/Basic.lean`, for
`Complex.isAlgClosed`, and `Mathlib/RingTheory/RootsOfUnity/Complex.lean`, for
`Complex.isPrimitiveRoot_I`; neither imports Laurent series, so there is no cycle.

No classification of the finite extensions of `ℝ((x))` is used, only the rescalings. A rescaling
by an `e`-th root of unity fixes the coefficients of a polynomial in `X ^ e`, hence permutes its
roots; if all of those roots are real, comparing coefficients forces the exponents of each root
into `(e/2)ℤ`. Over the second ordering the same argument with the square root `I` of `-1`
removes the remaining factor of two.
-/

namespace LaurentSeries

open Polynomial
open HahnSeries hiding C

section Complexification

/-- Every complex Laurent series is `a + b * I` with `a` and `b` real: `ℂ⸨X⸩` is generated over
`ℝ⸨X⸩` by a square root of `-1`, coefficientwise. -/
theorem exists_eq_add_mul_I (z : ℂ⸨X⸩) : ∃ a b : ℝ⸨X⸩,
    z = HahnSeries.mapRingHom Complex.ofRealHom a
      + HahnSeries.mapRingHom Complex.ofRealHom b * HahnSeries.C Complex.I := by
  refine ⟨z.map Complex.reAddGroupHom, z.map Complex.imAddGroupHom, ?_⟩
  ext n
  rw [HahnSeries.coeff_add, coeff_mapRingHom, mul_comm, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, coeff_mapRingHom]
  exact Complex.ext (by simp) (by simp)

/-- Rescaling a real Laurent series by a complex unit `u` can only keep it real at the exponents
`n` where `u ^ n` is itself real. -/
theorem im_zpow_eq_zero_of_rescale_mem_range {r : ℝ⸨X⸩} {u : ℂˣ}
    (h : rescale u (HahnSeries.mapRingHom Complex.ofRealHom r) ∈
      Set.range (HahnSeries.mapRingHom (Γ := ℤ) Complex.ofRealHom))
    {n : ℤ} (hn : r.coeff n ≠ 0) : ((u : ℂ) ^ n).im = 0 := by
  obtain ⟨s, hs⟩ := h
  have h1 : ((u : ℂ) ^ n).im * r.coeff n = 0 := by
    have h2 := congrArg (fun z : ℂ⸨X⸩ ↦ (z.coeff n).im) hs
    simpa [Complex.mul_im, Units.val_zpow_eq_zpow_val] using h2.symm
  exact (mul_eq_zero.1 h1).resolve_right hn

/-- If rescaling by `u` carries the complexification of `P` to that of `Q`, and `Q` splits over
`ℝ⸨X⸩`, then the rescaled complexification of every root of `P` is again real: it is the
complexification of a root of `Q`. -/
theorem rescale_mem_range_of_isRoot {P Q : ℝ⸨X⸩[X]} {u : ℂˣ} (hQ : Q.Splits) (hQ0 : Q ≠ 0)
    (hPQ : (P.map (HahnSeries.mapRingHom Complex.ofRealHom)).map (rescale u)
      = Q.map (HahnSeries.mapRingHom Complex.ofRealHom))
    {r : ℝ⸨X⸩} (hr : P.IsRoot r) :
    rescale u (HahnSeries.mapRingHom Complex.ofRealHom r) ∈
      Set.range (HahnSeries.mapRingHom (Γ := ℤ) Complex.ofRealHom) := by
  have hinj : Function.Injective (HahnSeries.mapRingHom (Γ := ℤ) Complex.ofRealHom) :=
    mapRingHom_injective Complex.ofReal_injective
  have hroot : (Q.map (HahnSeries.mapRingHom Complex.ofRealHom)).IsRoot
      (rescale u (HahnSeries.mapRingHom Complex.ofRealHom r)) := by
    rw [IsRoot, ← hPQ, eval_map, eval₂_at_apply, eval_map, eval₂_at_apply, hr.eq_zero, map_zero,
      map_zero]
  have hmem := (mem_roots (Polynomial.map_ne_zero hQ0)).2 hroot
  rw [hQ.roots_map_of_injective hinj, Multiset.mem_map] at hmem
  obtain ⟨y, -, hy⟩ := hmem
  exact ⟨y, hy⟩

end Complexification

variable {f : ℝ⸨X⸩[X]}

/-- The exponents of a root of `f` over `ℝ((x ^ (1/e)))` lie in `(e/2)ℤ`, when `f` splits there:
the rescalings by the `e`-th roots of unity permute the roots, and all of them are real. -/
theorem dvd_two_mul_of_isRoot_of_coeff_ne_zero {e : ℕ} (he : e ≠ 0)
    (hsplit : (f.map (expand ℝ e he)).Splits) (hf0 : f ≠ 0) {r : ℝ⸨X⸩}
    (hr : (f.map (expand ℝ e he)).IsRoot r) {n : ℤ} (hn : r.coeff n ≠ 0) : (e : ℤ) ∣ 2 * n := by
  have : NeZero e := ⟨he⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_units_isPrimitiveRoot ℂ e
  refine (IsPrimitiveRoot.coe_units_iff.2 hz).dvd_two_mul_of_im_zpow_eq_zero he
    (im_zpow_eq_zero_of_rescale_mem_range ?_ hn)
  refine rescale_mem_range_of_isRoot hsplit (Polynomial.map_ne_zero hf0) ?_ hr
  simp only [Polynomial.map_map]
  congr 1
  refine RingHom.ext fun x ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, mapRingHom_expand]
  exact rescale_expand z he hz.pow_eq_one _

/-- Splitting over some `ℝ((x ^ (1/e)))` already gives splitting over `ℝ((x ^ (1/2)))`. -/
theorem splits_map_expand_two {e : ℕ} (he : e ≠ 0) (hsplit : (f.map (expand ℝ e he)).Splits) :
    (f.map (expand ℝ 2 two_ne_zero)).Splits := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have he2 : e * 2 ≠ 0 := Nat.mul_ne_zero he two_ne_zero
  have hmap : (f.map (expand ℝ 2 two_ne_zero)).map (expand ℝ e he)
      = f.map (expand ℝ (e * 2) he2) := by
    rw [Polynomial.map_map, expand_comp_expand]
  have hsplit2 : (f.map (expand ℝ (e * 2) he2)).Splits := by
    have h := hsplit.map (expand ℝ 2 two_ne_zero)
    rwa [Polynomial.map_map, expand_comp_expand,
      expand_eq_expand (2 * e) (Nat.mul_ne_zero two_ne_zero he) he2 (Nat.mul_comm 2 e)] at h
  refine Polynomial.splits_of_splits_map (expand_injective e he) (hmap ▸ hsplit2) fun y hy ↦ ?_
  rw [hmap] at hy
  refine (mem_range_expand_iff e he).2 fun n hn ↦ ?_
  by_contra hne
  obtain ⟨k, hk⟩ :=
    dvd_two_mul_of_isRoot_of_coeff_ne_zero he2 hsplit2 hf0 (isRoot_of_mem_roots hy) hne
  refine hn ⟨k, mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_⟩
  push_cast at hk
  rw [hk]
  ring

/-- **Hanselka's Lemma 3.4.** A polynomial over `ℝ((x))` that splits over a ramified extension
`ℝ((x ^ (1/e)))` for *both* orderings of `ℝ((x))` splits over `ℝ((x))` itself. The two orderings
differ by the substitution `x ↦ -x`, which is `LaurentSeries.rescale (-1)`, so the second
hypothesis is the first one for the second ordering. Both are needed: `Y ^ 2 - X` splits over
`ℝ((x ^ (1/2)))` but not over `ℝ((x))`, and it fails the second hypothesis. -/
theorem splits_of_splits_map_expand_rescale_neg_one {e : ℕ} (he : e ≠ 0)
    (hsplit : (f.map (expand ℝ e he)).Splits) {d : ℕ} (hd : d ≠ 0)
    (hsplit' : ((f.map (rescale (-1))).map (expand ℝ d hd)).Splits) : f.Splits := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  -- Both orderings give a splitting over `ℝ((x ^ (1/2)))`.
  have h2 := splits_map_expand_two he hsplit
  have h2' := splits_map_expand_two hd hsplit'
  -- `I` turns the first into the second, so the exponents of every root are even.
  set u : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero with hu
  have hu2 : u ^ 2 = -1 := Units.ext (by simp [hu, Complex.I_sq])
  refine Polynomial.splits_of_splits_map (expand_injective 2 two_ne_zero) h2 fun y hy ↦ ?_
  refine (mem_range_expand_iff 2 two_ne_zero).2 fun n hn ↦ ?_
  by_contra hne
  have hmem : rescale u (HahnSeries.mapRingHom Complex.ofRealHom y) ∈
      Set.range (HahnSeries.mapRingHom (Γ := ℤ) Complex.ofRealHom) := by
    refine rescale_mem_range_of_isRoot h2'
      (Polynomial.map_ne_zero (Polynomial.map_ne_zero hf0)) ?_ (isRoot_of_mem_roots hy)
    simp only [Polynomial.map_map]
    congr 1
    refine RingHom.ext fun x ↦ ?_
    have hneg : Units.map (Complex.ofRealHom : ℝ →* ℂ) (-1 : ℝˣ) = u ^ 2 := by
      rw [hu2]
      exact Units.ext (by simp)
    simp only [RingHom.coe_comp, Function.comp_apply, mapRingHom_expand, mapRingHom_rescale, hneg]
    rw [expand_rescale]
  have hI : IsPrimitiveRoot ((u : ℂ)) 4 := by simpa [hu] using Complex.isPrimitiveRoot_I
  have hdvd : (4 : ℤ) ∣ 2 * n :=
    hI.dvd_two_mul_of_im_zpow_eq_zero (by norm_num)
      (im_zpow_eq_zero_of_rescale_mem_range hmem hne)
  exact hn (by push_cast; lia)

end LaurentSeries
