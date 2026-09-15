module

public import FiniteFreeCurves.Convolution.Covariance
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# Atoms of `⊞[n]`: Fujie's theorem, part (i)

Paper Theorem (Fujie's atom theorem), part (i), book §13.1.3: if `a` is a root of `p` of
multiplicity `m` and `b` a root of `q` of multiplicity `k` with `m + k ≥ n`, then `a + b` is a
root of `p ⊞[n] q` of multiplicity exactly `m + k - n`. No real-rootedness is involved: it is a
statement about the lowest nonvanishing coefficient. After translating `a` and `b` to the
origin (`taylor_conv_taylor`), the multiplicity of a root at `0` is the trailing degree, and
the coefficient formula reads off the trailing coefficient of `p ⊞[n] q`: a coefficient
`(p ⊞[n] q).coeff (n - k)` is a sum over `i + j = k` of `p.coeff (n - i) · q.coeff (n - j)`,
which vanishes unless `n - i ≥ m` and `n - j ≥ k`, i.e. `k ≤ 2n - m - k`; at `k = 2n - m - k`
the single surviving term is the product of the two trailing coefficients times a nonzero
weight (`coeff_conv_natTrailingDegree_add`).

The book plans this statement in `Tangent/Convolution.lean` as a corollary of the paper's
Theorem 6.1; the direct proof here is what the Fujie subproject needs for part (ii), and the
book has been updated to point here.
-/

open Polynomial Finset

namespace FiniteFree

variable {K : Type*} [Field K] {n : ℕ}

/-- Below the sum of the trailing degrees (shifted by `n`), every coefficient of `p ⊞[n] q`
vanishes. Stated with abstract bounds `a`, `b` on the trailing degrees. -/
theorem coeff_conv_eq_zero_of_lt {p q : K[X]} {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hp : ∀ m < a, p.coeff m = 0) (hq : ∀ m < b, q.coeff m = 0) (hab : n ≤ a + b) {m : ℕ}
    (hm : m < a + b - n) : (p ⊞[n] q).coeff m = 0 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, k ≤ n ∧ m = n - k := ⟨n - m, by lia, by lia⟩
  rw [coeff_conv _ _ hk]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rcases lt_or_ge (n - ij.1) a with h | h
  · rw [hp _ h]; ring
  · rw [hq _ (by lia)]; ring

/-- The coefficient of `p ⊞[n] q` in degree `a + b - n`, for `a`, `b` the trailing degrees of
`p` and `q`: a single term of the coefficient formula survives. -/
theorem coeff_conv_add_sub {p q : K[X]} {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (hp : ∀ m < a, p.coeff m = 0) (hq : ∀ m < b, q.coeff m = 0) (hab : n ≤ a + b) :
    (p ⊞[n] q).coeff (a + b - n) =
      convWeight K n (n - a) (n - b) * p.coeff a * q.coeff b := by
  rw [show a + b - n = n - (n - a + (n - b)) by lia, coeff_conv _ _ (by lia),
    Finset.sum_eq_single (n - a, n - b)]
  · simp only [Nat.sub_sub_self ha, Nat.sub_sub_self hb]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    simp only at hij ⊢
    rcases lt_or_ge (n - i) a with h | h
    · rw [hp _ h]; ring
    · have hj : n - j < b := by
        rcases Nat.lt_or_ge (n - j) b with h' | h'
        · exact h'
        · exact absurd (Prod.ext (by simp; lia) (by simp; lia)) hne
      rw [hq _ hj]; ring
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (by simp)) h

/-- The weight is nonzero (a quotient of factorials). -/
theorem convWeight_ne_zero [CharZero K] (i j : ℕ) : convWeight K n i j ≠ 0 := by
  unfold convWeight
  exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
    (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))

/-- The trailing coefficient of `p ⊞[n] q` sits in degree
`natTrailingDegree p + natTrailingDegree q - n` and is nonzero, whenever that sum is `≥ n`. -/
theorem coeff_conv_natTrailingDegree_add [CharZero K] {p q : K[X]} (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (h : n ≤ p.natTrailingDegree + q.natTrailingDegree) :
    (p ⊞[n] q).coeff (p.natTrailingDegree + q.natTrailingDegree - n) ≠ 0 := by
  have ha : p.natTrailingDegree ≤ n := (natTrailingDegree_le_natDegree p).trans hp
  have hb : q.natTrailingDegree ≤ n := (natTrailingDegree_le_natDegree q).trans hq
  rw [coeff_conv_add_sub ha hb (fun _ hm ↦ coeff_eq_zero_of_lt_natTrailingDegree hm)
    (fun _ hm ↦ coeff_eq_zero_of_lt_natTrailingDegree hm) h]
  exact mul_ne_zero (mul_ne_zero (convWeight_ne_zero _ _)
    (trailingCoeff_nonzero_iff_nonzero.2 hp0)) (trailingCoeff_nonzero_iff_nonzero.2 hq0)

/-- Fujie's theorem, part (i), at the origin: the trailing degree of `p ⊞[n] q` is
`natTrailingDegree p + natTrailingDegree q - n` when that sum is `≥ n`. -/
theorem natTrailingDegree_conv [CharZero K] {p q : K[X]} (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (h : n ≤ p.natTrailingDegree + q.natTrailingDegree) :
    (p ⊞[n] q).natTrailingDegree = p.natTrailingDegree + q.natTrailingDegree - n := by
  have hne := coeff_conv_natTrailingDegree_add hp0 hq0 hp hq h
  refine le_antisymm (natTrailingDegree_le_of_ne_zero hne) (le_natTrailingDegree ?_ fun m hm ↦ ?_)
  · exact fun h0 ↦ hne (by rw [h0, coeff_zero])
  · exact coeff_conv_eq_zero_of_lt ((natTrailingDegree_le_natDegree p).trans hp)
      ((natTrailingDegree_le_natDegree q).trans hq)
      (fun _ hm ↦ coeff_eq_zero_of_lt_natTrailingDegree hm)
      (fun _ hm ↦ coeff_eq_zero_of_lt_natTrailingDegree hm) h hm

/-- Translating a polynomial translates the multiplicities of its roots. -/
theorem _root_.Polynomial.rootMultiplicity_taylor {R : Type*} [CommRing R] (s t : R) (p : R[X]) :
    (taylor s p).rootMultiplicity t = p.rootMultiplicity (t + s) := by
  rw [rootMultiplicity_eq_rootMultiplicity, ← taylor_apply, taylor_taylor,
    rootMultiplicity_eq_rootMultiplicity (t := t + s), ← taylor_apply, add_comm]

/-- Fujie's theorem, part (i): if `a` is a root of `p` of multiplicity `m` and `b` a root of `q`
of multiplicity `k` with `m + k ≥ n`, then `a + b` is a root of `p ⊞[n] q` of multiplicity
exactly `m + k - n` (which may be `0`: then `a + b` is not a root). Multiplicities are
Mathlib's `rootMultiplicity`, so `a` and `b` need not be roots at all. -/
theorem rootMultiplicity_conv_add [CharZero K] {p q : K[X]} (hp0 : p ≠ 0) (hq0 : q ≠ 0)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) {a b : K}
    (h : n ≤ p.rootMultiplicity a + q.rootMultiplicity b) :
    (p ⊞[n] q).rootMultiplicity (a + b) = p.rootMultiplicity a + q.rootMultiplicity b - n := by
  simp only [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply] at h ⊢
  rw [← taylor_conv_taylor a b hp hq]
  exact natTrailingDegree_conv (mt (taylor_eq_zero _ _).1 hp0) (mt (taylor_eq_zero _ _).1 hq0)
    (by rwa [natDegree_taylor]) (by rwa [natDegree_taylor]) h

end FiniteFree
