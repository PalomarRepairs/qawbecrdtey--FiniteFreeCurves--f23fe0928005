module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Two lemmas about sums and products over `univ`

Both are destined for `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean`, which is where the
`erase` lemmas (`Finset.mul_prod_erase`, `Finset.prod_erase_mul`) and `Finset.sum_const` live and
which already imports `Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean`, the home of both
`Finset.prod_equiv` and `Equiv.prod_comp`; the merge would cost no new import.

`Equiv.prod_comp_erase` is the `erase` analogue of `Equiv.prod_comp`: an equivalence `e : ι ≃ κ`
carries `univ.erase i` to `univ.erase (e i)`, so a product over the first of `g ∘ e` is the
product over the second of `g`. This is the shape every statement about an off-diagonal quantity
`∑_{j ≠ i} f i j` takes when its index set is permuted.

`Fintype.exists_ne_of_sum_eq_zero` says that a nonzero family whose coordinates add up to zero is
not constant: a constant family sums to `#ι • c`, which vanishes only at `c = 0`.

Used in `FiniteFreeCurves/Score/Def.lean` and `FiniteFreeCurves/Score/Information.lean` for the
permutation covariance of the score vector, the gap product and the entropy, and in
`FiniteFreeCurves/Contraction/` for the two vectors the strict Jensen inequality is applied to,
the score `s(α)` and a difference of centered root vectors, each of which is nonzero with
coordinate sum zero.
-/

open Finset

/-- Reindexing a product over `univ.erase i` along an equivalence `e` gives the product over
`univ.erase (e i)`. The `erase` analogue of `Equiv.prod_comp`. -/
@[to_additive /-- Reindexing a sum over `univ.erase i` along an equivalence `e` gives the sum
over `univ.erase (e i)`. The `erase` analogue of `Equiv.sum_comp`. -/]
theorem Equiv.prod_comp_erase {ι κ M : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [CommMonoid M] (e : ι ≃ κ) (i : ι) (g : κ → M) :
    ∏ j ∈ univ.erase i, g (e j) = ∏ j ∈ univ.erase (e i), g j :=
  Finset.prod_equiv e (by simp [e.injective.eq_iff]) fun _ _ ↦ rfl

/-- A family over a `Fintype` whose coordinates add up to zero is constant only if it is zero;
equivalently, a nonzero family with vanishing sum takes two different values. -/
theorem Fintype.exists_ne_of_sum_eq_zero {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    [IsAddTorsionFree M] {v : ι → M} (h : ∑ i, v i = 0) (hv : v ≠ 0) : ∃ i j, v i ≠ v j := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
  by_contra hc
  push Not at hc
  rw [sum_congr rfl fun i _ ↦ hc i i₀, sum_const] at h
  exact hi₀ (IsAddTorsionFree.nsmul_right_injective
    (Finset.card_pos.2 ⟨i₀, mem_univ i₀⟩).ne' (by simpa using h))
