module

public import Mathlib.RingTheory.PowerSeries.Order

@[expose] public section

/-!
# Dividing a power series by a power of `X`

Destined for `Mathlib/RingTheory/PowerSeries/Order.lean`, where `PowerSeries.divXPowOrder` is
the special case `k = φ.order.toNat`. No new import is needed.

* `PowerSeries.divXPow`: `φ / Xᵏ`, defined by shifting the coefficients down by `k`. It is junk
  unless `Xᵏ ∣ φ`, i.e. unless `k ≤ φ.order`.
* `PowerSeries.X_pow_mul_divXPow`: under that hypothesis it is a genuine quotient.

The Newton–Puiseux substitution (`ToMathlib/RingTheory/PowerSeries/NewtonPuiseux.lean`) divides
the coefficients of a polynomial by powers of `X` read off a Newton polygon, and those powers
are not the orders of the coefficients, so `divXPowOrder` does not suffice.
-/

namespace PowerSeries

variable {R : Type*} [Semiring R]

/-- `φ.divXPow k` is the power series obtained from `φ` by dividing out `X ^ k`, that is, by
shifting the coefficients down by `k`. It is a genuine quotient only when `k ≤ φ.order`
(`PowerSeries.X_pow_mul_divXPow`); otherwise the dropped coefficients are simply forgotten. -/
noncomputable def divXPow (φ : R⟦X⟧) (k : ℕ) : R⟦X⟧ := .mk fun n ↦ coeff (n + k) φ

@[simp]
theorem coeff_divXPow (φ : R⟦X⟧) (k n : ℕ) : coeff n (φ.divXPow k) = coeff (n + k) φ :=
  coeff_mk _ _

@[simp]
theorem divXPow_zero (φ : R⟦X⟧) : φ.divXPow 0 = φ := by ext n; simp

@[simp]
theorem zero_divXPow (k : ℕ) : (0 : R⟦X⟧).divXPow k = 0 := by ext n; simp

@[simp]
theorem constantCoeff_divXPow (φ : R⟦X⟧) (k : ℕ) :
    constantCoeff (φ.divXPow k) = coeff k φ := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_divXPow, zero_add]

theorem divXPowOrder_eq_divXPow (φ : R⟦X⟧) : divXPowOrder φ = φ.divXPow φ.order.toNat := rfl

theorem X_pow_mul_divXPow {φ : R⟦X⟧} {k : ℕ} (h : (k : ℕ∞) ≤ φ.order) :
    X ^ k * φ.divXPow k = φ := by
  ext n
  rw [coeff_X_pow_mul']
  split_ifs with hn
  · simp [Nat.sub_add_cancel hn]
  · push Not at hn
    exact (coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast hn) h)).symm

end PowerSeries
