module

public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

/-!
# Coefficients of a product of linear factors with roots in an ideal

Destined for `Mathlib/RingTheory/Polynomial/Vieta.lean`, next to
`Multiset.prod_X_sub_C_coeff`, of which this is the divisibility consequence: if every root of a
monic split polynomial lies in an ideal `I`, then its coefficient in degree `n - i` lies in
`I ^ i`, because that coefficient is, up to sign, the `i`-th elementary symmetric function of the
roots. No new import is needed.

This is the "Newton polygon lies above the line" statement that turns a bound on the roots of the
minimal polynomial of `x` into the integrality of `x / π`.
-/

open Polynomial

/-- If every element of `s` lies in the ideal `I`, then the coefficient of `∏ (X - w)` in degree
`i` lies in `I ^ (card s - i)`: the coefficients are the elementary symmetric functions. -/
theorem Polynomial.coeff_prod_X_sub_C_mem_pow {R : Type*} [CommRing R] (I : Ideal R)
    (s : Multiset R) (hs : ∀ w ∈ s, w ∈ I) (i : ℕ) :
    ((s.map fun w ↦ X - C w).prod).coeff i ∈ I ^ (Multiset.card s - i) := by
  induction s using Multiset.induction generalizing i with
  | empty => rcases i with _ | i <;> simp
  | cons w s ih =>
    have hw : w ∈ I := hs w (Multiset.mem_cons_self w s)
    have ih' : ∀ j, ((s.map fun w ↦ X - C w).prod).coeff j ∈ I ^ (Multiset.card s - j) :=
      fun j ↦ ih (fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)) j
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, C_mul',
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Multiset.card_cons]
    refine Ideal.sub_mem _ ?_ ?_
    · rcases i with _ | i
      · simp
      · rw [coeff_X_mul, Nat.succ_sub_succ]
        exact Ideal.pow_le_pow_right (by lia) (ih' i)
    · rcases le_or_gt (Multiset.card s + 1) i with hi | hi
      · simp [Nat.sub_eq_zero_of_le hi]
      · rw [show Multiset.card s + 1 - i = Multiset.card s - i + 1 by lia, pow_succ']
        exact Ideal.mul_mem_mul hw (ih' i)
