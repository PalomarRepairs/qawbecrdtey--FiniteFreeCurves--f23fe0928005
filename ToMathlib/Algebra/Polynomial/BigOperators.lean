module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The degree of a sum of squares of polynomials

Destined for `Mathlib/Algebra/Polynomial/BigOperators.lean`, whose
`Polynomial.natDegree_sum_le_of_forall_le` both proofs use (so `Degree/Lemmas.lean`, the
first draft's destination, is out: `BigOperators.lean` sits above it). The merge costs no
import: `Mathlib/Algebra/Order/Ring/Defs.lean`, which the order hypotheses need, is already a
transitive import of that file, through `Algebra/Polynomial/Monic.lean`
(`Mathlib/Algebra/Polynomial/RuleOfSigns.lean` is the precedent for polynomial degree
statements that need a linear order on the coefficients).

Over a linearly ordered ring the leading coefficients of a sum of squares cannot cancel, so

* `Polynomial.natDegree_sum_sq`: `(∑ i ∈ s, f i ^ 2).natDegree = 2 * s.sup fun i ↦ (f i).natDegree`

is an equality and not just the inequality `≤` that holds over any semiring. This is the form in
which "a nonzero symmetric matrix over a formally real field is not nilpotent" is used in
`HeltonVinnikov/Degree.lean`: the squared Frobenius norm of a symmetric matrix over `ℝ[X]` is a
sum of squares, so a bound on its degree bounds the degree of every entry.

The auxiliary `Polynomial.coeff_mul_two_mul` — the coefficient of `X ^ (2 d)` in a product of
two polynomials of degree at most `d` — needs no order and is stated over a commutative
semiring, with `Polynomial.coeff_sq_two_mul` its square case. It is what makes the same
"no cancellation at the top" argument available for the Hermitian sum `∑ p p̄` over `ℂ[x]`
(`Polynomial.natDegree_sum_mul_complexConj`, `ToMathlib/FieldTheory/RatFunc/Complex.lean`),
where the summands are not squares.
-/

namespace Polynomial

open Finset

variable {R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The top coefficient of a product: if `p` and `q` both have degree at most `d` then the
coefficient of `X ^ (2 * d)` in `p * q` is the product of their coefficients of `X ^ d`. -/
theorem coeff_mul_two_mul {p q : R[X]} {d : ℕ} (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
    (p * q).coeff (2 * d) = p.coeff d * q.coeff d := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_eq_single d (fun b _ hb ↦ ?_)
      (fun hd ↦ absurd (Finset.mem_range.2 (by lia : d < 2 * d + 1)) hd)]
  · rw [show 2 * d - d = d by lia]
  · rcases lt_or_gt_of_ne hb with hbd | hbd
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by lia : d < 2 * d - b)), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hbd), zero_mul]

/-- The top coefficient of a square: if `p` has degree at most `d` then the coefficient of
`X ^ (2 * d)` in `p ^ 2` is the square of the coefficient of `X ^ d` in `p`. -/
theorem coeff_sq_two_mul {p : R[X]} {d : ℕ} (h : p.natDegree ≤ d) :
    (p ^ 2).coeff (2 * d) = p.coeff d ^ 2 := by
  rw [sq, coeff_mul_two_mul h h, sq]

end CommSemiring

section LinearOrder

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {ι : Type*}

/-- The degree of a sum of squares of polynomials over a linearly ordered ring is twice the
largest degree of the summands: no cancellation of leading coefficients is possible. -/
theorem natDegree_sum_sq (s : Finset ι) (f : ι → R[X]) :
    (∑ i ∈ s, f i ^ 2).natDegree = 2 * s.sup fun i ↦ (f i).natDegree := by
  set d := s.sup fun i ↦ (f i).natDegree with hd
  refine le_antisymm (natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_) ?_
  · rw [natDegree_pow]
    exact Nat.mul_le_mul_left 2 (Finset.le_sup (f := fun i ↦ (f i).natDegree) hi)
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · simp [h0]
  have hne : s.Nonempty := by
    rcases Finset.eq_empty_or_nonempty s with rfl | h
    · simp [hd] at hpos
    · exact h
  obtain ⟨k, hk, hkd⟩ := Finset.exists_mem_eq_sup s hne fun i ↦ (f i).natDegree
  have hcoeff : (∑ i ∈ s, f i ^ 2).coeff (2 * d) = ∑ i ∈ s, (f i).coeff d ^ 2 := by
    rw [finsetSum_coeff]
    exact Finset.sum_congr rfl fun i hi ↦
      coeff_sq_two_mul (Finset.le_sup (f := fun i ↦ (f i).natDegree) hi)
  refine le_natDegree_of_ne_zero ?_
  rw [hcoeff]
  refine ne_of_gt (Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨k, hk, ?_⟩)
  have hdk : d = (f k).natDegree := hd.trans hkd
  have hfk : f k ≠ 0 := fun h ↦ by rw [hdk, h, natDegree_zero] at hpos; exact hpos.false
  have : (f k).coeff d ≠ 0 := by
    rw [hdk]
    exact mt leadingCoeff_eq_zero.1 hfk
  positivity

end LinearOrder

end Polynomial
