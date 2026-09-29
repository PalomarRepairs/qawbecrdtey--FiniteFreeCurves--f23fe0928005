module

public import FiniteFreeCurves.Curve.Collision
public import FiniteFreeCurves.Geometry.LocalEquation
public import FiniteFreeCurves.Tangent.Simplicity

@[expose] public section

/-!
# Paper Theorem 7.1: the real singularities of a finite free curve are ordinary

Book chapter 11 §1.1. For simple root vectors `α`, `β` and a velocity `w = u ⊕ v`, the real
singular points of the curve `C_w = V(h_w)` are *ordinary* multiple points with *totally real*
tangent cones, and they all lie in a single fiber of the projection `[x : y : t] ↦ [y : t]`.

## The chart, and why chapter 10 applies verbatim

The fiber of `h_w` at `(y, t) = (1, 0)` is `P_α ⊞[n] P_β`, which is simple-rooted because `α`
is (Fujie), so no singular point lies over `[1 : 0]`. Every singular parameter is therefore
`[-c : 1]` for a real `c`, and the curve is examined in the chart `t = 1` with the local
coordinate `Y = y + c`. There the moving inputs are

  `(y α + u, y β + v) = ((u - cα) + Yα, (v - cβ) + Yβ)`,

which is exactly the affine family of chapter 10 — base configurations `u - cα`, `v - cβ` and
velocities `α`, `β` — with the chart coordinate `Y` in the role of the chapter's parameter `ε`
(`curvePoly_sub_smul`). Nothing has to be redone: the tangent convolution of
`Tangent/Convolution.lean` computes the limit, and paper Lemma 6.2
(`Tangent/Simplicity.lean`) supplies the simplicity of the tangent polynomial, its hypothesis
"one simple fiber" being met at `Y = 1` by paper Lemma 3.3
(`simpleRooted_curvePoly_of_ne`: the collision is at `Y = 0` and there is only one).

## Reading the tangent cone

`homogeneousComponent_localEq` is the theorem. At a root `x₀` of multiplicity `r ≥ 2` of the
collision fiber, Fujie's atom theorem produces the colliding pair `(a, b)` with
`a + b = x₀` and blocks of total size `n + r`, so the tangent degree of chapter 10 *is* `r`;
paper eq. (72) then says that the rescaled fibers `Y ↦ h_w(x₀ + Yz, -c + Y, 1) / Yʳ` are the
values of `rescaledPoly`, whose limit at `Y = 0` is `κ · Q(z)` with `κ = tangentConst ≠ 0` and
`Q = tangentPoly` monic of degree `r`. Feeding that limit to
`IsLocalEquation.homogeneousComponent_eq_of_tendsto` gives: the homogeneous components of the
local equation below degree `r` vanish, and the degree-`r` one is

  `κ · ∏_{ℓ < r} (X - ζ_ℓ Y)`,

the homogenisation of `κ Q`. The tangent cone is a product of `r` *distinct real* linear forms
because `Q` is simple-rooted by paper Lemma 6.2, and `ζ` is its increasing root vector; so the
multiple point is ordinary and totally real, which is paper Theorem 7.1.

Two companion statements close the picture. `two_le_rootMultiplicity_of_homogeneousComponent`
is the converse: a point whose local equation has neither a constant nor a linear part is a
repeated root of its own fiber, so the theorem accounts for *every* real singular point and no
smooth point is missed. `eq_of_two_le_rootMultiplicity` is the last sentence of the theorem:
all real singular points lie over one parameter, which is paper Lemma 3.3 read through
`not_nodup_roots_curvePoly`.

The discriminant never appears — this project has no discriminant of a polynomial — and
neither does the paper's continuity-of-roots argument: `tendsto_eval_rescaledPoly` is a limit
of a polynomial family in `Y`, not of its roots.
-/

open Polynomial Finset Filter Topology

namespace FiniteFree

variable {n : ℕ} {α β u v : Fin n → ℝ}

/-! ### The chart `t = 1` around a singular parameter -/

/-- In the chart `t = 1` with the local coordinate `Y = y + c`, the fibers of `h_w` are the
affine family of chapter 10 with base configurations `u - cα`, `v - cβ` and velocities
`α`, `β`. This is the only computation that relates the curve to the tangent convolution. -/
theorem curvePoly_sub_smul (α β u v : Fin n → ℝ) (c Y : ℝ) :
    curvePoly α β u v (Y - c) 1 =
      rootPoly ((u - c • α) + Y • α) ⊞[n] rootPoly ((v - c • β) + Y • β) := by
  have h : ∀ ρ ω : Fin n → ℝ, (Y - c) • ρ + (1 : ℝ) • ω = ω - c • ρ + Y • ρ := fun ρ ω ↦ by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    ring
  rw [curvePoly, h, h]

/-- A fiber of `h_w` with a repeated root is a *collision* fiber in the sense of paper
Lemma 3.3: read as a multiset, its roots have a repetition. This is the bridge between the
root multiplicity in which paper Theorem 7.1 is stated and the `Multiset.Nodup` in which
`Curve/Collision.lean` states Lemma 3.3. -/
theorem not_nodup_roots_curvePoly {y x : ℝ}
    (hx : 2 ≤ (curvePoly α β u v y 1).rootMultiplicity x) :
    ¬ (curvePoly α β u v y 1).roots.Nodup :=
  Polynomial.not_nodup_roots_of_one_lt_rootMultiplicity (x := x) (by lia)

/-- Paper Lemma 3.3 in the chart `t = 1`: every parameter other than the collision one carries
a simple-rooted fiber. This is what supplies the "one simple fiber" hypothesis of paper
Lemma 6.2 at the parameter `Y = 1`. -/
theorem simpleRooted_curvePoly_of_ne (hα : Function.Injective α) (hβ : Function.Injective β)
    {y₀ y : ℝ} (hcol : ¬ (curvePoly α β u v y₀ 1).roots.Nodup) (hy : y ≠ y₀) :
    SimpleRooted (curvePoly α β u v y 1) := by
  refine ⟨realRooted_curvePoly α β u v y 1, ?_⟩
  by_contra hnd
  exact hy (by simpa using collision_param_unique hα hβ hnd hcol)

/-! ### Paper Theorem 7.1 -/

/-- Paper Theorem 7.1, Milestone `ms:thm71`: every real singular point of the finite free curve
`C_w` is an ordinary multiple point with a totally real tangent cone. At a root `x₀` of
multiplicity `r ≥ 2` of the fiber over `[-c : 1]`, the local equation of the curve has no
homogeneous component below degree `r`, and its degree-`r` component — the tangent cone — is a
nonzero constant `κ` times a product of `r` *pairwise distinct real* linear forms
`X - ζ_ℓ Y`.

The constant is the tangent constant `tangentConst` of paper eq. (71) and the slopes `ζ` are
the (simple, real) roots of the tangent polynomial `tangentPoly` of paper eq. (70), for the
colliding pair `(a, b)` that Fujie's atom theorem produces. -/
theorem homogeneousComponent_localEq (hα : Function.Injective α) (hβ : Function.Injective β)
    {c x₀ : ℝ} {G : MvPolynomial (Fin 2) ℝ}
    (hG : IsLocalEquation (curvePoly α β u v) x₀ (-c) G)
    (hr : 2 ≤ (curvePoly α β u v (-c) 1).rootMultiplicity x₀) :
    (∀ d < (curvePoly α β u v (-c) 1).rootMultiplicity x₀,
        MvPolynomial.homogeneousComponent d G = 0) ∧
      ∃ κ : ℝ, κ ≠ 0 ∧ ∃ ζ : Fin ((curvePoly α β u v (-c) 1).rootMultiplicity x₀) → ℝ,
        StrictMono ζ ∧
          MvPolynomial.homogeneousComponent
              ((curvePoly α β u v (-c) 1).rootMultiplicity x₀) G =
            MvPolynomial.C κ *
              ∏ ℓ, (MvPolynomial.X 0 - MvPolynomial.C (ζ ℓ) * MvPolynomial.X 1) := by
  -- the chart: the fibers through the singular parameter are an affine family of chapter 10
  obtain ⟨γ, δ, hfib⟩ : ∃ γ δ : Fin n → ℝ, ∀ Y : ℝ,
      curvePoly α β u v (-c + Y) 1 = rootPoly (γ + Y • α) ⊞[n] rootPoly (δ + Y • β) :=
    ⟨u - c • α, v - c • β, fun Y ↦ by
      rw [show -c + Y = Y - c by ring, curvePoly_sub_smul]⟩
  have hbase : curvePoly α β u v (-c) 1 = rootPoly γ ⊞[n] rootPoly δ := by
    have h := hfib 0
    simpa using h
  have hcol : ¬ (curvePoly α β u v (-c) 1).roots.Nodup := not_nodup_roots_curvePoly hr
  have hsimp1 : SimpleRooted (rootPoly (γ + (1 : ℝ) • α) ⊞[n] rootPoly (δ + (1 : ℝ) • β)) := by
    rw [← hfib 1]
    exact simpleRooted_curvePoly_of_ne hα hβ hcol (by intro h; linarith)
  -- Fujie's atom theorem: the colliding pair, and the tangent degree
  have hr' : 2 ≤ (rootPoly γ ⊞[n] rootPoly δ).rootMultiplicity x₀ := hbase ▸ hr
  obtain ⟨a, b, hab, -, -, hmul⟩ := exists_atom_of_two_le_rootMultiplicity_conv
    (realRooted_rootPoly γ) (realRooted_rootPoly δ) (natDegree_rootPoly γ)
    (natDegree_rootPoly δ) hr'
  rw [← hbase, ← card_block, ← card_block] at hmul
  set r := (curvePoly α β u v (-c) 1).rootMultiplicity x₀
  have hn : n ≤ #(block γ a) + #(block δ b) := by lia
  have hrd : tangentDegree γ δ a b = r := by simp only [tangentDegree]; lia
  -- the tangent polynomial: monic of degree `r`, simple-rooted by paper Lemma 6.2
  have hQdeg : (tangentPoly γ δ α β a b).natDegree = r := by
    rw [natDegree_tangentPoly, hrd]
  have hQsimp : SimpleRooted (tangentPoly γ δ α β a b) := simpleRooted_tangentPoly hsimp1 a b
  -- the increasing root vector of `Q`, introduced opaquely so that a later rewrite of `Q`
  -- cannot reach inside it
  obtain ⟨ζ, hζmono, hζQ⟩ : ∃ ζ : Fin r → ℝ, StrictMono ζ ∧
      rootPoly ζ = tangentPoly γ δ α β a b :=
    ⟨sortedRoots r (tangentPoly γ δ α β a b),
      (strictMono_sortedRoots_iff hQdeg hQsimp.realRooted).2 hQsimp.nodup,
      rootPoly_sortedRoots (tangentPoly_monic γ δ α β a b) hQdeg
        (realRooted_tangentPoly γ δ α β a b)⟩
  -- paper eq. (72): the rescaled fibers converge to `κ · Q`
  have hlim : ∀ z : ℝ, Tendsto
      (fun Y ↦ (curvePoly α β u v (-c + Y) 1).eval (x₀ + Y * z) / Y ^ r) (𝓝[≠] (0 : ℝ))
      (𝓝 (tangentConst γ δ a b * (tangentPoly γ δ α β a b).eval z)) := fun z ↦ by
    refine ((tendsto_eval_rescaledPoly γ δ α β a b hn z).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Y hY
    have hY0 : Y ≠ 0 := by simpa using hY
    rw [hfib Y, ← hab, eval_conv_eq γ δ α β a b hn hY0 z, hrd,
      mul_div_cancel_left₀ _ (pow_ne_zero r hY0)]
  -- the tangent cone, as a binary form
  have h1 : ∀ ℓ : Fin r, (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (ζ ℓ) *
      MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := fun ℓ ↦
    (MvPolynomial.isHomogeneous_X ℝ 0).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have hsum : (∑ _ℓ : Fin r, 1) = r := by simp
  have hprod : (∏ ℓ : Fin r, (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C (ζ ℓ) *
      MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ)).IsHomogeneous (∑ _ℓ : Fin r, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun ℓ _ ↦ h1 ℓ
  rw [hsum] at hprod
  have hFval : ∀ z : ℝ, MvPolynomial.eval ![z, 1]
      (MvPolynomial.C (tangentConst γ δ a b) * ∏ ℓ : Fin r, (MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C (ζ ℓ) * MvPolynomial.X 1))
      = tangentConst γ δ a b * (tangentPoly γ δ α β a b).eval z := fun z ↦ by
    rw [map_mul, MvPolynomial.eval_C, map_prod, ← hζQ, eval_rootPoly]
    exact congrArg _ (Finset.prod_congr rfl fun ℓ _ ↦ by simp)
  obtain ⟨hlow, htop⟩ :=
    hG.homogeneousComponent_eq_of_tendsto hlim (hprod.C_mul (tangentConst γ δ a b)) hFval
  exact ⟨hlow, tangentConst γ δ a b, tangentConst_ne_zero γ δ a b, ζ, hζmono, htop⟩

/-- Paper Theorem 7.1, the converse half: a point whose local equation has neither a constant
nor a linear part is a repeated root of its own fiber. Together with
`homogeneousComponent_localEq` this says that the theorem accounts for every real singular
point of `C_w` in the chart `t = 1`, and that no smooth point is mistaken for one. -/
theorem two_le_rootMultiplicity_of_homogeneousComponent {y₀ x₀ : ℝ}
    {G : MvPolynomial (Fin 2) ℝ} (hG : IsLocalEquation (curvePoly α β u v) x₀ y₀ G)
    (h0 : MvPolynomial.homogeneousComponent 0 G = 0)
    (h1 : MvPolynomial.homogeneousComponent 1 G = 0) :
    2 ≤ (curvePoly α β u v y₀ 1).rootMultiplicity x₀ := by
  have hne : curvePoly α β u v y₀ 1 ≠ 0 := (curvePoly_monic α β u v y₀ 1).ne_zero
  have e0 := hG.coeff_taylor 0
  have e1 := hG.coeff_taylor 1
  rw [h0, taylor_coeff_zero, map_zero] at e0
  rw [h1, taylor_coeff_one, map_zero] at e1
  have h := (one_lt_rootMultiplicity_iff_isRoot hne).2 ⟨e0, e1⟩
  lia

/-- Paper Theorem 7.1, last sentence: all the real singular points of `C_w` lie over one
parameter. In the chart `t = 1` that is: two repeated output roots, in whatever fibers, occur
at the same parameter. This is paper Lemma 3.3 (`collision_param_unique`) with `t = 1`. -/
theorem eq_of_two_le_rootMultiplicity (hα : Function.Injective α) (hβ : Function.Injective β)
    {y₁ y₂ x₁ x₂ : ℝ} (h₁ : 2 ≤ (curvePoly α β u v y₁ 1).rootMultiplicity x₁)
    (h₂ : 2 ≤ (curvePoly α β u v y₂ 1).rootMultiplicity x₂) : y₁ = y₂ := by
  simpa using collision_param_unique hα hβ (not_nodup_roots_curvePoly h₁)
    (not_nodup_roots_curvePoly h₂)

/-- The local equation of `h_w` exists at every point of the chart `t = 1`: the form in which
paper Theorem 7.1 is read for a *given* point of the curve. It is
`IsMonicTernaryForm.exists_isLocalEquation` for the monic ternary form `h_w`, and
`IsLocalEquation.unique` says that the equation it produces is the only one. -/
theorem exists_isLocalEquation_curvePoly (α β u v : Fin n → ℝ) (x₀ y₀ : ℝ) :
    ∃ G, IsLocalEquation (curvePoly α β u v) x₀ y₀ G :=
  (isMonicTernaryForm_curvePoly α β u v).exists_isLocalEquation x₀ y₀

end FiniteFree
