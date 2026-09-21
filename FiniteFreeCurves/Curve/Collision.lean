module

public import FiniteFreeCurves.Curve.Form
public import FiniteFreeCurves.Convolution.Atoms
public import ToMathlib.Data.Fintype.Card

@[expose] public section

/-!
# Lemma 3.3: at most one real collision parameter

Book chapter 7 §1, paper Lemma 3.3. For simple inputs `α`, `β` and any velocity `w = u ⊕ v`,
at most one point `[y : t]` of `ℙ¹(ℝ)` carries a fiber of `h_w` with a repeated root.

`ℙ¹(ℝ)` does not appear in the statement: "at most one point" is rendered as "any two
parameters with a collision are proportional", `y₁ t₂ = y₂ t₁`. This avoids Mathlib's
`Projectivization` in a lemma that is used throughout the chapter, it is the form in which the
proof naturally ends (a linear form vanishing at two non-proportional points is zero), and it
makes the degenerate parameter `(0, 0)` — whose fiber is `xⁿ`, repeated for trivial reasons —
harmless instead of an extra hypothesis: `y₁ t₂ = y₂ t₁` holds as soon as one of the two
parameters is `(0, 0)`, so the `(y, t) ≠ 0` hypotheses of the book's first draft are not
needed.

The proof is the paper's incidence count. Fujie's theorem, in the form
`exists_collision_blocks_of_not_nodup` (`Convolution/Atoms.lean`), turns a repeated root of the
fiber at `(y, t)` into two *blocks* — a set of indices on which the moving first input
`yα + tu` takes one and the same value, and a set on which the moving second input does — with
at least `n + 2` elements together. Two blocks of the *same* input at two non-proportional
parameters share at most one index (`card_add_card_le_of_mul_ne_mul`), because two indices
`i ≠ j` in both would make the linear form `(y, t) ↦ y(αᵢ - αⱼ) + t(uᵢ - uⱼ)`, whose
`y`-coefficient is nonzero because `α` is simple, vanish at two non-proportional points. So the
two first-input blocks have at most `n + 1` elements together, likewise the two second-input
blocks, and `2n + 4 ≤ 2n + 2`.

The projective phrasing is not decoration. The parameter `[0 : 1]`, where the two inputs are
`u` and `v` themselves, *can* carry the collision — it does exactly when
`P_u ⊞[n] P_v` has a repeated root, which is what happens for a pure translation, and then the
output roots collide "at infinity" and nowhere else. An affine statement would miss that case,
and Section 7 of the paper needs it counted. `collision_time_unique` is the specialisation to
the affine chart `y = 1`, phrased in the convolution vocabulary in which `Curve/Rigidity.lean`
and `Curve/Split.lean` work; it says only that there is at most one *finite* collision time.
-/

open Polynomial Finset

namespace FiniteFree

variable {n : ℕ} {α β u v : Fin n → ℝ}

/-- The incidence count for one of the two inputs: at two non-proportional parameters, the
blocks on which the moving vector `y ρ + t ω` is constant meet in at most one index, so their
sizes add up to at most `n + 1`. The simplicity of `ρ` is what makes the linear form
`(y, t) ↦ y(ρᵢ - ρⱼ) + t(ωᵢ - ωⱼ)` nonzero for `i ≠ j`.

No vocabulary of this project occurs in the statement, but it is not a general fact about
finsets either: it is the incidence step of paper Lemma 3.3, and it stays here with its
consumer. What *is* general in it — two finsets of a fintype that meet in at most one point
have at most `card + 1` elements together — is
`Finset.card_add_card_le_fintypeCard_add_card_inter` in `ToMathlib/Data/Fintype/Card.lean`. -/
theorem card_add_card_le_of_mul_ne_mul {ρ ω : Fin n → ℝ} (hρ : Function.Injective ρ)
    {y₁ t₁ y₂ t₂ : ℝ} (hne : y₁ * t₂ ≠ y₂ * t₁) (a₁ a₂ : ℝ) :
    #{i | (y₁ • ρ + t₁ • ω) i = a₁} + #{i | (y₂ • ρ + t₂ • ω) i = a₂} ≤ n + 1 := by
  have key : ∀ I J : Finset (Fin n), #(I ∩ J) ≤ 1 → #I + #J ≤ n + 1 := fun I J h ↦ by
    have := Finset.card_add_card_le_fintypeCard_add_card_inter I J
    rw [Fintype.card_fin] at this
    lia
  refine key _ _ (card_le_one.2 fun i hi j hj ↦ ?_)
  simp only [mem_inter, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hi hj
  refine hρ (sub_eq_zero.1 ?_)
  have h : (y₁ * t₂ - y₂ * t₁) * (ρ i - ρ j) = 0 := by
    linear_combination t₂ * hi.1 - t₂ * hj.1 - t₁ * hi.2 + t₁ * hj.2
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)

/-- Paper Lemma 3.3, Milestone `ms:lemma33`: uniqueness of the real collision parameter. Two
parameters at which the fiber of `h_w` has a repeated root are proportional; equivalently, at
most one point of `ℙ¹(ℝ)` carries a singular fiber. -/
theorem collision_param_unique (hα : Function.Injective α) (hβ : Function.Injective β)
    {y₁ t₁ y₂ t₂ : ℝ} (hc₁ : ¬ (curvePoly α β u v y₁ t₁).roots.Nodup)
    (hc₂ : ¬ (curvePoly α β u v y₂ t₂).roots.Nodup) :
    y₁ * t₂ = y₂ * t₁ := by
  by_contra hne
  obtain ⟨a₁, b₁, h₁⟩ := exists_collision_blocks_of_not_nodup hc₁
  obtain ⟨a₂, b₂, h₂⟩ := exists_collision_blocks_of_not_nodup hc₂
  have hA := card_add_card_le_of_mul_ne_mul (ω := u) hα hne a₁ a₂
  have hB := card_add_card_le_of_mul_ne_mul (ω := v) hβ hne b₁ b₂
  lia

/-- Paper Lemma 3.3 in the affine chart `y = 1`: the output roots of the moving inputs
`α + tu`, `β + tv` collide at no more than one time. -/
theorem collision_time_unique (hα : Function.Injective α) (hβ : Function.Injective β)
    {t₁ t₂ : ℝ} (hc₁ : ¬ (rootPoly (α + t₁ • u) ⊞[n] rootPoly (β + t₁ • v)).roots.Nodup)
    (hc₂ : ¬ (rootPoly (α + t₂ • u) ⊞[n] rootPoly (β + t₂ • v)).roots.Nodup) :
    t₁ = t₂ := by
  have h := collision_param_unique (u := u) (v := v) hα hβ (y₁ := 1) (t₁ := t₁) (y₂ := 1)
    (t₂ := t₂) (by rwa [curvePoly_one]) (by rwa [curvePoly_one])
  rw [one_mul, one_mul] at h
  exact h.symm

end FiniteFree
