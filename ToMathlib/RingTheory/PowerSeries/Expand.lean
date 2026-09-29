module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section

/-!
# The ramified substitution: composing two of them, and its image

Destined for `Mathlib/RingTheory/PowerSeries/Expand.lean`, next to
`PowerSeries.expand_mul_eq_comp` and `PowerSeries.coeff_expand`. The merge costs one import,
`Mathlib/Algebra/Polynomial/Expand.lean`, for the last lemma; it is a file about polynomials
alone, so there is no cycle.

* `PowerSeries.expand_comp_expand` is `PowerSeries.expand_mul_eq_comp` under the coercion
  `AlgHom.toRingHom`. That is the form `Polynomial.map_map` needs, since `Polynomial.map` takes a
  ring homomorphism; the equation of algebra homomorphisms does not rewrite there.
* `PowerSeries.mem_range_expand_iff` describes the image: a power series is a power series in
  `X ^ p` exactly when the coefficients off the multiples of `p` vanish.
* `PowerSeries.expand_coe_polynomial`: the substitution extends `Polynomial.expand`.
-/

open scoped Polynomial

namespace PowerSeries

variable {R : Type*} [CommRing R] {p : ℕ}

/-- `PowerSeries.expand_mul_eq_comp` as an equation of ring homomorphisms. -/
theorem expand_comp_expand {q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) :
    (expand (R := R) p hp : R⟦X⟧ →+* R⟦X⟧).comp (expand (R := R) q hq : R⟦X⟧ →+* R⟦X⟧)
      = (expand (R := R) (p * q) (mul_ne_zero hp hq) : R⟦X⟧ →+* R⟦X⟧) :=
  congrArg AlgHom.toRingHom (expand_mul_eq_comp p hp q hq).symm

/-- A power series is a power series in `X ^ p` exactly when its coefficients away from the
multiples of `p` vanish. -/
theorem mem_range_expand_iff (hp : p ≠ 0) {φ : R⟦X⟧} :
    φ ∈ Set.range (expand (R := R) p hp) ↔ ∀ n : ℕ, ¬ p ∣ n → φ.coeff n = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩ n hn
    exact coeff_expand_of_not_dvd p hp ψ hn
  · intro h
    refine ⟨mk fun n ↦ φ.coeff (p * n), ?_⟩
    ext n
    rw [coeff_expand]
    split_ifs with hd
    · rw [coeff_mk, Nat.mul_div_cancel' hd]
    · exact (h n hd).symm

/-- The substitution `X ↦ X ^ p` on power series extends the one on polynomials. -/
theorem expand_coe_polynomial (hp : p ≠ 0) (f : R[X]) :
    expand (R := R) p hp (f : R⟦X⟧) = ((Polynomial.expand R p f : R[X]) : R⟦X⟧) := by
  ext n
  rw [coeff_expand]
  simp only [Polynomial.coeff_coe]
  rw [Polynomial.coeff_expand (Nat.pos_of_ne_zero hp)]

/-- Every power series is the sum, over the residue classes `j` of the exponent modulo `p`, of a
series in `X ^ p` times `X ^ j`. This exhibits `R⟦X⟧` as a free module of rank `p` over the
series in `X ^ p`. -/
theorem exists_sum_expand_mul_X_pow (hp : p ≠ 0) (φ : R⟦X⟧) :
    ∃ ψ : Fin p → R⟦X⟧, φ = ∑ j : Fin p, expand p hp (ψ j) * X ^ (j : ℕ) := by
  have hp' : 0 < p := Nat.pos_of_ne_zero hp
  refine ⟨fun j ↦ mk fun t ↦ φ.coeff (p * t + j), ?_⟩
  ext m
  have hdm := Nat.div_add_mod m p
  have key : ∀ j : Fin p,
      ((expand p hp (mk fun t ↦ φ.coeff (p * t + (j : ℕ))) * X ^ (j : ℕ)).coeff m)
        = if j = (⟨m % p, Nat.mod_lt _ hp'⟩ : Fin p) then φ.coeff m else 0 := by
    intro j
    rw [coeff_mul_X_pow']
    split_ifs with hle hj hj
    · subst hj
      rw [show m - (⟨m % p, Nat.mod_lt _ hp'⟩ : Fin p).val = p * (m / p) by simp; lia,
        coeff_expand_mul, coeff_mk, hdm]
    · refine coeff_expand_of_not_dvd p hp _ fun ⟨k, hk⟩ ↦ hj (Fin.ext ?_)
      have hmk : m = p * k + (j : ℕ) := by lia
      change (j : ℕ) = m % p
      rw [hmk, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    · exact absurd (hj ▸ Nat.mod_le m p) hle
    · rfl
  rw [map_sum, Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_ite_eq' Finset.univ _ _,
    ite_eq_left (Finset.mem_univ _)]

end PowerSeries
