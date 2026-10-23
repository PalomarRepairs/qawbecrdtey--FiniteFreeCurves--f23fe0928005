module

public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section

/-!
# Hensel's factorization lemma over a complete local ring

Destined for `Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean`, whose `TODO`-adjacent
gap this fills: `Mathlib/RingTheory/Henselian.lean` lifts *roots* from the residue field but not
*factorizations*, and its docstring says so. The merge costs no import: everything the proof
uses is in that file already, `IsLocalRing.residue_eq_zero_iff` through its private import of
`Mathlib/RingTheory/LocalRing/ResidueField/Basic.lean` (which this mirror imports publicly,
since a private import does not reach a downstream file). What `k⟦X⟧` needs in order to
satisfy the completeness hypothesis is in `ToMathlib/RingTheory/AdicCompletion/Completeness.lean`,
a separate matter and a separate file.

* `Polynomial.Monic.exists_monic_mul_of_notMem_maximalIdeal`: a monic polynomial over a complete
  local ring whose reduction has order exactly `m` is the product of a monic polynomial of
  degree `m` and a monic polynomial. This is the Hensel factorization in the only case
  Newton–Puiseux needs, the one where the residual factorization is `Yᵐ` times a unit, and it is
  exactly Weierstrass preparation read inside the polynomial ring: the distinguished factor of
  `PowerSeries.exists_isWeierstrassFactorization` is a polynomial of degree `m`, and it divides
  `f` in `A[X]` and not merely in `A⟦X⟧` because
  `PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient` identifies `A[X] ⧸ (P)` with
  `A⟦X⟧ ⧸ (f)`.
-/

open Polynomial

namespace Polynomial.Monic

/-- **Hensel's factorization lemma**, in the Weierstrass case: let `A` be a local ring, complete
for its maximal ideal, and let `f ∈ A[X]` be monic. If the reduction of `f` modulo the maximal
ideal has order exactly `m` — its coefficients below `m` lie in the maximal ideal and its `m`-th
does not — then `f = P * Q` with `P` monic of degree `m` and `Q` monic. -/
theorem exists_monic_mul_of_notMem_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {f : A[X]} (hf : f.Monic) {m : ℕ}
    (hlt : ∀ i < m, f.coeff i ∈ IsLocalRing.maximalIdeal A)
    (hm : f.coeff m ∉ IsLocalRing.maximalIdeal A) :
    ∃ P Q : A[X], P.Monic ∧ P.natDegree = m ∧ Q.Monic ∧ f = P * Q := by
  -- The reduction of `f` modulo the maximal ideal, read as a power series, has order `m`.
  have horder : ((f : PowerSeries A).map (IsLocalRing.residue A)).order = (m : ℕ∞) := by
    rw [PowerSeries.order_eq_nat]
    exact ⟨by simpa [IsLocalRing.residue_eq_zero_iff] using hm,
      fun i hi ↦ by simpa [IsLocalRing.residue_eq_zero_iff] using hlt i hi⟩
  have hg : (f : PowerSeries A).map (IsLocalRing.residue A) ≠ 0 := by
    rw [ne_eq, ← PowerSeries.order_eq_top, horder]
    exact ENat.natCast_ne_top m
  -- Weierstrass preparation factors it as a distinguished polynomial times a unit.
  obtain ⟨P, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hg
  have hPdeg : P.natDegree = m := by rw [H.natDegree_eq_toNat_order_map, horder]; simp
  -- The distinguished factor divides `f` already in `A[X]`, since `A[X] ⧸ (P) ≃ A⟦X⟧ ⧸ (f)`.
  have hdvd : P ∣ f := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    refine H.algEquivQuotient.injective ?_
    rw [map_zero]
    simp
  obtain ⟨Q, rfl⟩ := hdvd
  exact ⟨P, Q, H.isDistinguishedAt.monic, hPdeg,
    H.isDistinguishedAt.monic.of_mul_monic_left hf, rfl⟩

end Polynomial.Monic
