module

public import FiniteFreeCurves.Equality.EntropyConcavity
public import FiniteFreeCurves.Equality.Stam
public import ToMathlib.Algebra.Module.Torsion.Free

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Theorem 4.4: the entropy-power inequality and its equality case

Book §8.2.4, paper Theorem 4.4 and eq. (61)–(63); together with `Equality/Stam.lean` this is
paper Theorem 1.5. The inequality and its equality case are both obtained from entropy
concavity by *normalising the two inputs separately*: with `A = 𝒩(α) > 0`, `B = 𝒩(β) > 0`,

  `P = A^{-1/2} α`,  `Q = B^{-1/2} β`,  `a = A/(A+B)`,  `b = B/(A+B)`,

one has `𝒩(P) = 𝒩(Q) = 1`, hence `χ[P] = χ[Q] = 0`, and dilation covariance of the root map
(`rootMap_smul`) gives the paper's eq. (63),

  `Ω(√a P, √b Q) = (A+B)^{-1/2} Ω(α, β)`.

Entropy concavity for `P` and `Q` then says that the entropy of the left side is `≥ 0`, that is
that its entropy power is `≥ 1`, that is `𝒩(Ω(α,β)) ≥ A + B`; and equality is equality in
concavity, which Theorem 4.3 identifies. Undoing the two normalisations with
`isHermiteRoots_smul_iff` turns "`P` and `Q` are Hermite of a *common* parameter `τ`" into "`α`
and `β` are Hermite of the *independent* parameters `Aτ` and `Bτ`" — the asymmetry between
Theorem 4.3 and Theorem 4.4 is exactly these two normalisations. In the converse direction the
common parameter is recovered because the entropy power of a Hermite root vector is proportional
to its parameter (`IsHermiteRoots.entropyPower_eq`), so `τ_α/A = τ_β/B`.

`invFisher_eq_iff_entropyPower_eq` is paper Theorem 1.5 proper: the two equality cases have the
same answer, so equality in the Stam inequality and equality in the entropy-power inequality
hold for the same pairs of inputs. The three main statements go through entropy concavity and
through Proposition 4.1, hence through a determinantal pencil; since
`records/20260921_131407` (H6) that pencil is the **Hermitian** one, which is proved, so
`#print axioms` reports no `sorryAx` for `entropyPower_add_le`, `entropyPower_eq_iff` or
`invFisher_eq_iff_entropyPower_eq`. The six preparatory lemmas — the normalisation
`entropy_inv_sqrt_entropyPower_smul`, eq. (63) itself `rootMap_sqrt_smul_inv_sqrt_smul`, the
positivity `entropyPower_add_pos` of the scale factor `A + B` and the weights
`entropyPower_div_add_div` built from it, and the two about the single dilation by
`(A+B)^{-1/2}`, `entropyPower_inv_sqrt_smul_rootMap` and `injective_inv_sqrt_smul_rootMap` —
are unconditional.
-/

open Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ}

/-- Normalising a simple root vector to entropy power `1` makes its entropy vanish. -/
theorem entropy_inv_sqrt_entropyPower_smul (hn : 2 ≤ n) (hα : Function.Injective α) :
    entropy ((Real.sqrt (entropyPower α))⁻¹ • α) = 0 := by
  have hA := entropyPower_pos hn hα
  have hs : (0 : ℝ) < (Real.sqrt (entropyPower α))⁻¹ := by positivity
  have hinj : Function.Injective ((Real.sqrt (entropyPower α))⁻¹ • α) := hα.const_smul hs.ne'
  have hone : entropyPower ((Real.sqrt (entropyPower α))⁻¹ • α) = 1 := by
    rw [entropyPower_smul hn, inv_pow, Real.sq_sqrt hA.le, inv_mul_cancel₀ hA.ne']
  rw [entropyPower_eq_exp hinj, Real.exp_eq_one_iff] at hone
  linarith

/-- Paper eq. (63): the two separate normalisations combine into the single dilation by
`(A+B)^{-1/2}` of the convolution. -/
theorem rootMap_sqrt_smul_inv_sqrt_smul (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    rootMap (Real.sqrt (entropyPower α / (entropyPower α + entropyPower β)) •
          (Real.sqrt (entropyPower α))⁻¹ • α)
        (Real.sqrt (entropyPower β / (entropyPower α + entropyPower β)) •
          (Real.sqrt (entropyPower β))⁻¹ • β)
      = (Real.sqrt (entropyPower α + entropyPower β))⁻¹ • rootMap α β := by
  have hA := entropyPower_pos hn hα
  have hB := entropyPower_pos hn hβ
  have hnorm : ∀ x : ℝ, 0 < x →
      Real.sqrt (x / (entropyPower α + entropyPower β)) * (Real.sqrt x)⁻¹
        = (Real.sqrt (entropyPower α + entropyPower β))⁻¹ := fun x hx ↦ by
    rw [Real.sqrt_div hx.le, div_mul_eq_mul_div, mul_inv_cancel₀ (Real.sqrt_pos.2 hx).ne',
      one_div]
  rw [smul_smul, smul_smul, hnorm _ hA, hnorm _ hB,
    rootMap_smul (by positivity : (0 : ℝ) ≤ (Real.sqrt (entropyPower α + entropyPower β))⁻¹)]

/-- The entropy powers of two simple root vectors of degree at least two have positive sum.
It is the denominator of the two weights of paper eq. (62) and the scale factor `A + B` of
eq. (63), so every statement below needs it. -/
theorem entropyPower_add_pos (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) : 0 < entropyPower α + entropyPower β :=
  add_pos (entropyPower_pos hn hα) (entropyPower_pos hn hβ)

/-- The two weights `A/(A+B)`, `B/(A+B)` of paper eq. (62) sum to `1`. -/
theorem entropyPower_div_add_div (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    entropyPower α / (entropyPower α + entropyPower β)
      + entropyPower β / (entropyPower α + entropyPower β) = 1 := by
  have hS := entropyPower_add_pos hn hα hβ
  field_simp

/-- The dilation of paper eq. (63) divides the entropy power by `A + B`. -/
theorem entropyPower_inv_sqrt_smul_rootMap (hn : 2 ≤ n) (α β : Fin n → ℝ) :
    entropyPower ((Real.sqrt (entropyPower α + entropyPower β))⁻¹ • rootMap α β)
      = (entropyPower α + entropyPower β)⁻¹ * entropyPower (rootMap α β) := by
  rw [entropyPower_smul hn, inv_pow,
    Real.sq_sqrt (add_nonneg (entropyPower_nonneg α) (entropyPower_nonneg β))]

/-- The dilated convolution of paper eq. (63) is simple. -/
theorem injective_inv_sqrt_smul_rootMap (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    Function.Injective ((Real.sqrt (entropyPower α + entropyPower β))⁻¹ • rootMap α β) := by
  have hS := entropyPower_add_pos hn hα hβ
  have hs : (Real.sqrt (entropyPower α + entropyPower β))⁻¹ ≠ 0 := by positivity
  exact (injective_rootMap_of_injective_left hα β).const_smul hs

/-- Paper eq. (4)/(61): the finite free entropy-power inequality for simple inputs. Degree at
least two is needed: in degree `n ≤ 1` every entropy power is `1`. -/
theorem entropyPower_add_le (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    entropyPower α + entropyPower β ≤ entropyPower (rootMap α β) := by
  have hA := entropyPower_pos hn hα
  have hB := entropyPower_pos hn hβ
  have hS := entropyPower_add_pos hn hα hβ
  have hsA : (Real.sqrt (entropyPower α))⁻¹ ≠ 0 := by positivity
  have hsB : (Real.sqrt (entropyPower β))⁻¹ ≠ 0 := by positivity
  have hconc := entropy_concave (hα.const_smul hsA) (hβ.const_smul hsB)
    (by positivity) (by positivity) (entropyPower_div_add_div hn hα hβ)
  rw [entropy_inv_sqrt_entropyPower_smul hn hα, entropy_inv_sqrt_entropyPower_smul hn hβ,
    rootMap_sqrt_smul_inv_sqrt_smul hn hα hβ] at hconc
  have hexp : (1 : ℝ) ≤ entropyPower ((Real.sqrt (entropyPower α + entropyPower β))⁻¹
      • rootMap α β) := by
    rw [entropyPower_eq_exp (injective_inv_sqrt_smul_rootMap hn hα hβ), ← Real.exp_zero]
    exact Real.exp_le_exp.2 (by linarith)
  rw [entropyPower_inv_sqrt_smul_rootMap hn] at hexp
  have h := mul_le_mul_of_nonneg_left hexp hS.le
  rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hS.ne', one_mul] at h

/-- Paper Theorem 4.4: equality in the finite free entropy-power inequality holds exactly when
both inputs are translated Hermite polynomials, of arbitrary positive scales. -/
theorem entropyPower_eq_iff (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    entropyPower (rootMap α β) = entropyPower α + entropyPower β ↔
      ∃ τa τb : ℝ, 0 < τa ∧ 0 < τb ∧ IsHermiteRoots α τa ∧ IsHermiteRoots β τb := by
  have hA := entropyPower_pos hn hα
  have hB := entropyPower_pos hn hβ
  have hS := entropyPower_add_pos hn hα hβ
  have hsA : (0 : ℝ) < (Real.sqrt (entropyPower α))⁻¹ := by positivity
  have hsB : (0 : ℝ) < (Real.sqrt (entropyPower β))⁻¹ := by positivity
  have hPinj : Function.Injective ((Real.sqrt (entropyPower α))⁻¹ • α) := hα.const_smul hsA.ne'
  have hQinj : Function.Injective ((Real.sqrt (entropyPower β))⁻¹ • β) := hβ.const_smul hsB.ne'
  have hinj := injective_inv_sqrt_smul_rootMap hn hα hβ
  have hiff := entropy_concave_eq_iff hn hPinj hQinj (div_pos hA hS) (div_pos hB hS)
    (entropyPower_div_add_div hn hα hβ)
  rw [entropy_inv_sqrt_entropyPower_smul hn hα, entropy_inv_sqrt_entropyPower_smul hn hβ,
    rootMap_sqrt_smul_inv_sqrt_smul hn hα hβ] at hiff
  -- the left-hand side of `hiff` is the equality in the entropy-power inequality
  have hNc := entropyPower_inv_sqrt_smul_rootMap hn α β
  have hLHS : (entropyPower (rootMap α β) = entropyPower α + entropyPower β) ↔
      entropyPower α / (entropyPower α + entropyPower β) * 0
          + entropyPower β / (entropyPower α + entropyPower β) * 0
        = entropy ((Real.sqrt (entropyPower α + entropyPower β))⁻¹ • rootMap α β) := by
    rw [mul_zero, mul_zero, add_zero]
    constructor
    · intro h
      have h1 : entropyPower ((Real.sqrt (entropyPower α + entropyPower β))⁻¹
          • rootMap α β) = 1 := by rw [hNc, h, inv_mul_cancel₀ hS.ne']
      rw [entropyPower_eq_exp hinj, Real.exp_eq_one_iff] at h1
      linarith
    · intro h
      have h1 : entropyPower ((Real.sqrt (entropyPower α + entropyPower β))⁻¹
          • rootMap α β) = 1 := by
        rw [entropyPower_eq_exp hinj, ← h]
        simp
      rwa [hNc, inv_mul_eq_div, div_eq_one_iff_eq hS.ne'] at h1
  rw [hLHS, hiff]
  constructor
  · rintro ⟨τ, hτ, hP, hQ⟩
    rw [isHermiteRoots_smul_iff hsA hτ.le, inv_pow, Real.sq_sqrt hA.le, div_inv_eq_mul] at hP
    rw [isHermiteRoots_smul_iff hsB hτ.le, inv_pow, Real.sq_sqrt hB.le, div_inv_eq_mul] at hQ
    exact ⟨τ * entropyPower α, τ * entropyPower β, by positivity, by positivity, hP, hQ⟩
  · rintro ⟨τa, τb, hτa, hτb, hHa, hHb⟩
    have hN : (0 : ℝ) < entropyPower (sortedRoots n (heatPoly n 1)) :=
      entropyPower_pos hn (injective_sortedRoots_heatPoly_one n)
    have hEA := hHa.entropyPower_eq hτa.le hn
    have hEB := hHb.entropyPower_eq hτb.le hn
    refine ⟨τa / entropyPower α, by positivity, ?_, ?_⟩
    · rw [isHermiteRoots_smul_iff hsA (by positivity), inv_pow, Real.sq_sqrt hA.le, div_inv_eq_mul,
        div_mul_cancel₀ _ hA.ne']
      exact hHa
    · rw [isHermiteRoots_smul_iff hsB (by positivity), inv_pow, Real.sq_sqrt hB.le, div_inv_eq_mul,
        show τa / entropyPower α * entropyPower β = τb from by
          rw [hEA, hEB]
          field_simp]
      exact hHb

/-- Paper Theorem 1.5: the Stam inequality and the entropy-power inequality have the same
equality case — the independently translated and positively scaled Hermite polynomials — so
equality holds in one exactly when it holds in the other. -/
theorem invFisher_eq_iff_entropyPower_eq (hn : 2 ≤ n) (hα : Function.Injective α)
    (hβ : Function.Injective β) :
    invFisher (rootMap α β) = invFisher α + invFisher β ↔
      entropyPower (rootMap α β) = entropyPower α + entropyPower β :=
  (stam_eq_iff hn hα hβ).trans (entropyPower_eq_iff hn hα hβ).symm

end FiniteFree
