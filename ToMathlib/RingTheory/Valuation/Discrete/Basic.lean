module

public import Mathlib.RingTheory.Valuation.Discrete.Basic

@[expose] public section

/-!
# A surjective `ℤᵐ⁰`-valued valuation is determined by its valuation subring

Destined for `Mathlib/RingTheory/Valuation/Discrete/Basic.lean`, at the end. The merge costs
nothing: the file is the one that already works with `ℤᵐ⁰`, `WithZero.exp` and
`Valuation.valuationSubring`, and everything used below elaborates against it alone.

Mathlib knows that two valuations with the same valuation subring are *equivalent*
(`Valuation.isEquiv_iff_valuationSubring`), and that two height-one primes of one Dedekind
domain with equivalent valuations are equal
(`IsDedekindDomain.HeightOneSpectrum.eq_of_valuation_isEquiv_valuation`). What was missing is the
normalized statement: an *equivalence* of `ℤᵐ⁰`-valued valuations is an *equality* as soon as
both are surjective, because the only order-preserving automorphism of `ℤ` is the identity. It
is what identifies the order of vanishing at the localization of a Dedekind domain at a
height-one prime with the adic valuation there.

* `Valuation.eq_of_forall_le_one_iff`;
* `Valuation.eq_of_valuationSubring_eq`.
-/

open WithZero

namespace Valuation

variable {K : Type*} [Field K]

/-- Two surjective `ℤᵐ⁰`-valued valuations on a field taking the same elements to values at most
one are equal. Without surjectivity only `Valuation.IsEquiv` follows: `w` and `w ^ 2` have the
same integers. -/
theorem eq_of_forall_le_one_iff {w₁ w₂ : Valuation K ℤᵐ⁰} (h₁ : Function.Surjective w₁)
    (h₂ : Function.Surjective w₂) (h : ∀ x : K, w₁ x ≤ 1 ↔ w₂ x ≤ 1) : w₁ = w₂ := by
  -- Read both valuations additively, through `WithZero.log`.
  have hne : ∀ (w : Valuation K ℤᵐ⁰) {x : K}, x ≠ 0 → w x ≠ 0 := fun w {_} hx ↦ w.ne_zero_iff.2 hx
  have hexp : ∀ (w : Valuation K ℤᵐ⁰) {x : K}, x ≠ 0 → exp (w x).log = w x := fun w {_} hx ↦
    exp_log (hne w hx)
  have hle : ∀ (w : Valuation K ℤᵐ⁰) {x : K}, x ≠ 0 → ((w x).log ≤ 0 ↔ w x ≤ 1) :=
    fun w {_} hx ↦ by
      conv_rhs => rw [← hexp w hx, show (1 : ℤᵐ⁰) = exp (0 : ℤ) from rfl]
      exact exp_le_exp.symm
  have hinv : ∀ (w : Valuation K ℤᵐ⁰) {x : K}, x ≠ 0 → (w x⁻¹).log = -(w x).log :=
    fun w {_} _ ↦ by rw [map_inv₀, log_inv]
  have hmul : ∀ (w : Valuation K ℤᵐ⁰) {x y : K}, x ≠ 0 → y ≠ 0 →
      (w (x * y)).log = (w x).log + (w y).log := fun w {_ _} hx hy ↦ by
    rw [map_mul, log_mul (hne w hx) (hne w hy)]
  have hzpow : ∀ (w : Valuation K ℤᵐ⁰) {x : K} (n : ℤ), x ≠ 0 →
      (w (x ^ n)).log = n * (w x).log := fun w {_} _ _ ↦ by
    rw [map_zpow₀, log_zpow, smul_eq_mul]
  have hkey : ∀ {x : K}, x ≠ 0 → ((w₁ x).log ≤ 0 ↔ (w₂ x).log ≤ 0) := fun hx ↦
    (hle w₁ hx).trans ((h _).trans (hle w₂ hx).symm)
  -- A function that is a unit at `w₁` is a unit at `w₂`, by applying the hypothesis to it and to
  -- its inverse.
  have hzero : ∀ {x : K}, x ≠ 0 → (w₁ x).log = 0 → (w₂ x).log = 0 := fun {x} hx hx0 ↦ by
    have hup := (hkey hx).1 hx0.le
    have hdn := (hkey (inv_ne_zero hx)).1 (by rw [hinv w₁ hx, hx0]; lia)
    rw [hinv w₂ hx] at hdn
    lia
  obtain ⟨π, hπ⟩ := h₁ (exp (-1 : ℤ))
  obtain ⟨ρ, hρ⟩ := h₂ (exp (-1 : ℤ))
  have hπ0 : π ≠ 0 := w₁.ne_zero_iff.1 (by rw [hπ]; exact exp_ne_zero)
  have hρ0 : ρ ≠ 0 := w₂.ne_zero_iff.1 (by rw [hρ]; exact exp_ne_zero)
  have hfπ : (w₁ π).log = -1 := by rw [hπ, log_exp]
  have hgρ : (w₂ ρ).log = -1 := by rw [hρ, log_exp]
  -- Dividing by a power of the `w₁`-uniformizer `π` shows that `w₂` is a power of `w₁`.
  have hgen : ∀ {x : K}, x ≠ 0 → (w₂ x).log = -(w₁ x).log * (w₂ π).log := fun {x} hx ↦ by
    have hy : x * π ^ (w₁ x).log ≠ 0 := mul_ne_zero hx (zpow_ne_zero _ hπ0)
    have hfy : (w₁ (x * π ^ (w₁ x).log)).log = 0 := by
      rw [hmul w₁ hx (zpow_ne_zero _ hπ0), hzpow w₁ _ hπ0, hfπ]; lia
    have hgy := hzero hy hfy
    rw [hmul w₂ hx (zpow_ne_zero _ hπ0), hzpow w₂ _ hπ0] at hgy
    rw [eq_neg_of_add_eq_zero_left hgy, neg_mul]
  -- The exponent is one, because `w₂` is surjective too.
  have hprod : (w₁ ρ).log * (w₂ π).log = 1 := by
    have := hgen hρ0
    rw [hgρ, neg_mul] at this
    exact neg_inj.1 this.symm
  have hgπle : (w₂ π).log ≤ 0 := (hkey hπ0).1 (by rw [hfπ]; lia)
  have hgπ : (w₂ π).log = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hprod with ⟨-, h'⟩ | ⟨-, h'⟩ <;> lia
  refine Valuation.ext fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← hexp w₁ hx, ← hexp w₂ hx, hgen hx, hgπ]
    congr 1
    lia

/-- A surjective `ℤᵐ⁰`-valued valuation on a field is determined by its valuation subring. -/
theorem eq_of_valuationSubring_eq {w₁ w₂ : Valuation K ℤᵐ⁰} (h₁ : Function.Surjective w₁)
    (h₂ : Function.Surjective w₂) (h : w₁.valuationSubring = w₂.valuationSubring) : w₁ = w₂ :=
  eq_of_forall_le_one_iff h₁ h₂ fun x ↦ by
    rw [← w₁.mem_valuationSubring_iff, ← w₂.mem_valuationSubring_iff, h]

end Valuation
