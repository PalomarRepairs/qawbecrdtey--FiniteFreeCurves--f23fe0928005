module

public import ToMathlib.RingTheory.LaurentSeries
public import ToMathlib.RingTheory.PowerSeries.NewtonPuiseux

@[expose] public section

/-!
# The Newton–Puiseux theorem over Laurent series

Over an algebraically closed field `K` of characteristic zero, a monic polynomial in `Y` with
coefficients in `K⸨X⸩` splits into linear factors after the ramified substitution `X ↦ X ^ e`.
This is the statement that the field of Puiseux series over `K` is algebraically closed, written
without building that field: the extension `K⸨X⸩ → K⸨X⸩`, `X ↦ X ^ e`, stands in for the
inclusion of `K⸨X⸩` into `K⸨X^{1/e}⸩`.

Destined for a new file of Mathlib, say `Mathlib/RingTheory/LaurentSeries/NewtonPuiseux.lean`,
alongside the power series form in `Mathlib/RingTheory/PowerSeries/NewtonPuiseux.lean`. It is a
separate file rather than a second half of that one because `Mathlib/RingTheory/LaurentSeries.lean`
is a far heavier import than the power series statement needs, and the merge costs nothing
beyond those two imports.

* `LaurentSeries.exists_splits_map_expand`: the theorem.
* `LaurentSeries.exists_isRoot_map_expand`: its root form.

The proof clears denominators and quotes the power series form. Scaling the roots by `X ^ N`
for `N` large makes the coefficients power series
(`LaurentSeries.exists_scaleRoots_single_mem_lifts`); `Polynomial.lifts_and_natDegree_eq_and_monic`
turns that into an honest monic polynomial over `K⟦X⟧`; `Polynomial.Monic.exists_map_expand_eq_prod`
splits it; and `Polynomial.Splits.scaleRoots` scales the roots back, since a power of `X` is a
unit of `K⸨X⸩`.
-/

open scoped PowerSeries
open Polynomial

namespace LaurentSeries

open HahnSeries hiding C

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **The Newton–Puiseux theorem** over Laurent series: over an algebraically closed field of
characteristic zero, a monic polynomial with coefficients in `K⸨X⸩` splits into linear factors
after the ramified substitution `X ↦ X ^ e`, for some `e ≠ 0`. -/
theorem exists_splits_map_expand {f : K⸨X⸩[X]} (hf : f.Monic) :
    ∃ (e : ℕ) (he : e ≠ 0), (f.map (expand K e he)).Splits := by
  -- Clear denominators and lift to a monic polynomial over `K⟦X⟧`.
  obtain ⟨N, hlift⟩ := exists_scaleRoots_single_mem_lifts hf
  obtain ⟨F, hFmap, -, hFmonic⟩ :=
    lifts_and_natDegree_eq_and_monic hlift ((monic_scaleRoots_iff _).2 hf)
  -- Split it there, and read the splitting back over `K⸨X⸩`.
  obtain ⟨e, he, y, hy⟩ := hFmonic.exists_map_expand_eq_prod rfl
  refine ⟨e, he, ?_⟩
  have hmapF : (f.scaleRoots (single (N : ℤ) 1)).map (expand K e he)
      = ∏ i, (X - Polynomial.C (ofPowerSeries ℤ K (y i))) := by
    rw [← hFmap, Polynomial.map_map, expand_comp_ofPowerSeries, ← Polynomial.map_map, hy,
      Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  rw [Polynomial.map_scaleRoots _ _ _ (by rw [hf.leadingCoeff, map_one]; exact one_ne_zero),
    expand_single] at hmapF
  have hsplit : ((f.map (expand K e he)).scaleRoots (single ((e : ℤ) * N) 1)).Splits := by
    rw [hmapF]
    exact Splits.prod fun i _ ↦ Splits.X_sub_C _
  -- Scaling by `X ^ (e * N)` is invertible, so undoing it preserves being split.
  have h := hsplit.scaleRoots (single (-((e : ℤ) * N)) 1)
  rwa [← Polynomial.scaleRoots_mul, single_mul_single, add_neg_cancel, mul_one, single_zero_one,
    Polynomial.scaleRoots_one] at h

/-- **The Newton–Puiseux theorem** over Laurent series, root form: over an algebraically closed
field of characteristic zero, a monic polynomial of positive degree with coefficients in `K⸨X⸩`
has a root in `K⸨X⸩` after the ramified substitution `X ↦ X ^ e`, for some `e ≠ 0`. -/
theorem exists_isRoot_map_expand {f : K⸨X⸩[X]} (hf : f.Monic) (hd : 0 < f.natDegree) :
    ∃ (e : ℕ) (he : e ≠ 0) (y : K⸨X⸩), (f.map (expand K e he)).IsRoot y := by
  obtain ⟨e, he, hsplit⟩ := exists_splits_map_expand hf
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero
    (hsplit.roots_ne_zero (by rw [hf.natDegree_map]; exact hd.ne'))
  exact ⟨e, he, y, isRoot_of_mem_roots hy⟩

end LaurentSeries
