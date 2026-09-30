module

public import FiniteFreeCurves.Score.Quadrature
public import FiniteFreeCurves.Score.RootMap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The Hermite coupling spectrum (paper Appendix A)

The paper's Appendix A computes the Jacobian of the root map at a pair of Hermite
configurations. For `τ, σ > 0` let `h⁽τ⁾` be the root vector of `H_{n,τ}` and

  `E_{n;τ,σ} = D₁Ω(h⁽τ⁾, h⁽σ⁾)`   (eq. (103), `hermiteCoupling`),

the partial derivative of `Ω` in its first argument. Theorem A.1 says that the `n` vectors

  `v⁽ᵐ'τ⁾ᵢ = -H_{n,τ}⁽ᵐ⁾(h⁽τ⁾ᵢ) / H_{n,τ}'(h⁽τ⁾ᵢ)`,  `1 ≤ m ≤ n`   (eq. (104), `hermiteMode`),

form an orthogonal eigenbasis with `E_{n;τ,σ} v⁽ᵐ'τ⁾ = (τ/(τ+σ))^{(m-1)/2} v⁽ᵐ'τ⁾`, so that
`E_{n;τ,σ}` is symmetric positive definite with spectrum
`{(τ/(τ+σ))^{(m-1)/2} : 1 ≤ m ≤ n}`; at `σ = τ` this is `{1, 2^{-1/2}, …, 2^{-(n-1)/2}}`
(eq. (107)), which proves the conjecture of [Has26].

## The eigenvalue equation is a parameter shift

The proof splits into two halves that are independent of each other, and the first carries no
analysis of the eigenvalue at all.

`hermiteCoupling_hermiteMode` is the geometric half, paper eq. (110): the coupling carries the
`m`-th mode *at parameter `τ`* to the `m`-th mode *at parameter `τ + σ`*, with no scalar in
sight. The reason is that the perturbed family `H_{n,τ} + t H_{n,τ}⁽ᵐ⁾` convolves with
`H_{n,σ}` to the very same family at parameter `τ + σ`: convolution with `H_{n,σ}` is the heat
operator (paper eq. (109), `conv_heatPoly`), which is linear and commutes with `∂ᵐ`
(`conv_heatPoly_add_smul`). Both ends of the chain rule are then implicit differentiation of
that one family — `hasDerivAt_sortedRoots_heatPoly_add`, an instance of the smooth-roots theorem
of `Polynomial/SmoothRoots.lean` whose degree hypothesis holds for *every* `t`, since the
perturbation has degree `< n` (`natDegree_heatPoly_add_smul`).

`pow_smul_hermiteMode` is the scalar half, paper eq. (111): dilating the heat parameter by `c²`
scales the `m`-th mode by `c¹⁻ᵐ`. Here the Appell property `H_{n,τ}⁽ᵐ⁾ = (n)ₘ H_{n-m,τ}`
(`iterate_derivative_heatPoly`, `Score/Hermite.lean`) turns both modes into ratios of heat
polynomials, `H_{a,c²τ}(c x) = cᵃ H_{a,τ}(x)` is `Polynomial.scaleRoots` (`eval_heatPoly_mul`, in
`Score/Hermite.lean`, with `sortedRoots_heatPoly_sq_mul` for the roots),
and the exponent bookkeeping is `(m-1) + (n-m) = n-1`. Putting the two halves together with
`c = √((τ+σ)/τ)` gives eq. (105), `hermiteCoupling_hermiteMode_eq_smul`; the eigenvalue is
written `√(τ/(τ+σ)) ^ (m-1)` so that no real power appears.

## Orthogonality is Gauss–Hermite quadrature

`sum_hermiteMode_mul_hermiteMode` is paper eq. (112). Through the Appell property the inner
product `⟨v⁽ᵐ'τ⁾, v⁽ˡ'τ⁾⟩` is `(n)ₘ(n)ₗ` times the discrete sum
`∑ᵢ H_{n-m,τ}(hᵢ) H_{n-l,τ}(hᵢ) / H_{n,τ}'(hᵢ)²`, which `Score/Quadrature.lean` evaluates: it is
Gauss–Hermite quadrature applied to a product of two heat polynomials of degree `< n`, so it is
the Gaussian moment `δ_{m,l} (n-m)! τ^{n-m}` divided by `n! τⁿ⁻¹`. The diagonal value is
`τᵐ⁻¹ ‖v⁽ᵐ'τ⁾‖² = (n)ₘ` (`sum_sq_hermiteMode`), which also shows the modes are nonzero.

Orthogonality plus nonvanishing gives linear independence (`linearIndependent_hermiteModes`) and
hence a basis (`hermiteModeBasis`); expanding in that basis gives symmetry
(`sum_hermiteCoupling_mul`), positive definiteness (`sum_hermiteCoupling_mul_self_pos`), the
spectrum (`exists_ne_zero_hermiteCoupling_eq_smul_iff`, paper eq. (106)) and the contraction
`‖E w‖² ≤ (τ/(τ+σ)) ‖w‖²` on the centered hyperplane (`sum_sq_hermiteCoupling_le`), the paper's
"operator norm `√(τ/(τ+σ))` on `1⊥`". The first mode is the constant vector `-1`
(`hermiteMode_one`), which is why the centered hyperplane is exactly the span of the remaining
modes.

## What is not here

Paper eq. (113)–(114), the identification `E_{n;τ,σ} = exp(-Aₙ log((τ+σ)/τ))` with `Aₙ` the
classical inverse-square-gap matrix of the Hermite zeros, is not formalized: it needs the
uniqueness of solutions of a *matrix* ODE and `Matrix.exp`, neither of which the rest of this
project uses, and it proves nothing that the eigenbasis above does not already give. Appendix B
(local convergence of normalized self-convolution in root distance) is `Outlook/Convergence.lean`;
Appendix C (geometric interpretations) is not formalized (book, ch. 17).

Since `Fin n → ℝ` carries the *sup* norm in this project (a design decision; book, ch. 3), every
statement about Euclidean length here is written out as a sum of squares, exactly as in
`Outlook/Stability.lean` and `Contraction/Transport.lean`.
-/

open Polynomial Finset Filter Topology Module
open scoped ContDiff

namespace FiniteFree

variable {n m : ℕ} {τ σ : ℝ}

/-! ### The modes and the coupling operator -/

/-- Paper eq. (104): the `m`-th Hermite mode at parameter `τ`,
`v⁽ᵐ'τ⁾ᵢ = -H_{n,τ}⁽ᵐ⁾(h⁽τ⁾ᵢ) / H_{n,τ}'(h⁽τ⁾ᵢ)`. -/
noncomputable def hermiteMode (n m : ℕ) (τ : ℝ) : Fin n → ℝ := fun i ↦
  -(derivative^[m] (heatPoly n τ)).eval (sortedRoots n (heatPoly n τ) i) /
    (derivative (heatPoly n τ)).eval (sortedRoots n (heatPoly n τ) i)

/-- Paper eq. (103): the coupling operator `E_{n;τ,σ} = D₁Ω(h⁽τ⁾, h⁽σ⁾)`, the partial Jacobian
of the root map in its first argument at a pair of Hermite root vectors. -/
noncomputable def hermiteCoupling (n : ℕ) (τ σ : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (jacobian (sortedRoots n (heatPoly n τ)) (sortedRoots n (heatPoly n σ))).comp
    (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ))

theorem hermiteCoupling_apply (n : ℕ) (τ σ : ℝ) (u : Fin n → ℝ) :
    hermiteCoupling n τ σ u =
      jacobian (sortedRoots n (heatPoly n τ)) (sortedRoots n (heatPoly n σ)) (u, 0) := rfl

/-! ### The perturbed family `H_{n,τ} + t H_{n,τ}⁽ᵐ⁾` -/

/-- For `m ≥ 1` the `m`-th derivative of `H_{n,τ}` has no term in degree `n`. -/
theorem coeff_iterate_derivative_heatPoly_self (hm : 1 ≤ m) (τ : ℝ) :
    (derivative^[m] (heatPoly n τ)).coeff n = 0 := by
  rw [iterate_derivative_heatPoly, coeff_smul, smul_eq_mul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 hm]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt (p := heatPoly (n - m) τ) (n := n)
      (by rw [natDegree_heatPoly]; lia), mul_zero]

/-- The perturbation `H_{n,τ} + t H_{n,τ}⁽ᵐ⁾` keeps the leading coefficient of `H_{n,τ}`. -/
theorem coeff_heatPoly_add_smul_self (hm : 1 ≤ m) (τ t : ℝ) :
    (heatPoly n τ + t • derivative^[m] (heatPoly n τ)).coeff n = 1 := by
  rw [coeff_add, coeff_smul, coeff_iterate_derivative_heatPoly_self hm, smul_zero, add_zero]
  have hlead := (heatPoly_monic (K := ℝ) n τ).coeff_natDegree
  rwa [natDegree_heatPoly] at hlead

/-- The perturbation is monic of degree `n` for every `t`, so the smooth-roots theorem applies
to it with no hypothesis on `t`. -/
theorem natDegree_heatPoly_add_smul (hm : 1 ≤ m) (τ t : ℝ) :
    (heatPoly n τ + t • derivative^[m] (heatPoly n τ)).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine (natDegree_add_le _ _).trans (max_le (natDegree_heatPoly n τ).le ?_)
    refine (natDegree_smul_le _ _).trans ?_
    rw [iterate_derivative_heatPoly]
    exact (natDegree_smul_le _ _).trans (by rw [natDegree_heatPoly]; lia)
  · rw [coeff_heatPoly_add_smul_self hm]
    norm_num

theorem monic_heatPoly_add_smul (hm : 1 ≤ m) (τ t : ℝ) :
    (heatPoly n τ + t • derivative^[m] (heatPoly n τ)).Monic := by
  rw [Monic, leadingCoeff, natDegree_heatPoly_add_smul hm, coeff_heatPoly_add_smul_self hm]

theorem contDiff_coeff_heatPoly_add_smul (τ : ℝ) (m k : ℕ) :
    ContDiff ℝ ω fun t : ℝ ↦ (heatPoly n τ + t • derivative^[m] (heatPoly n τ)).coeff k := by
  have heq : (fun t : ℝ ↦ (heatPoly n τ + t • derivative^[m] (heatPoly n τ)).coeff k) =
      fun t : ℝ ↦ (heatPoly n τ).coeff k + t * (derivative^[m] (heatPoly n τ)).coeff k := by
    funext t
    simp
  rw [heq]
  exact contDiff_const.add (contDiff_id.mul contDiff_const)

/-- Near `t = 0` the perturbed polynomial still has `n` distinct real roots. -/
theorem eventually_simpleRooted_heatPoly_add_smul (hτ : 0 < τ) (hm : 1 ≤ m) :
    ∀ᶠ t in 𝓝 (0 : ℝ), SimpleRooted (heatPoly n τ + t • derivative^[m] (heatPoly n τ)) :=
  eventually_simpleRooted (k := ω)
    (P := fun t : ℝ ↦ heatPoly n τ + t • derivative^[m] (heatPoly n τ)) (by simp)
    (fun k ↦ (contDiff_coeff_heatPoly_add_smul τ m k).contDiffAt)
    (fun t ↦ natDegree_heatPoly_add_smul hm τ t)
    (by simpa using simpleRooted_heatPoly (n := n) hτ)

/-- Paper eq. (104) as a velocity: implicit differentiation of `H_{n,τ} + t H_{n,τ}⁽ᵐ⁾` at
`t = 0` moves the `i`-th root with speed `v⁽ᵐ'τ⁾ᵢ`. -/
theorem hasDerivAt_sortedRoots_heatPoly_add (hτ : 0 < τ) (hm : 1 ≤ m) :
    HasDerivAt (fun t : ℝ ↦ sortedRoots n (heatPoly n τ + t • derivative^[m] (heatPoly n τ)))
      (hermiteMode n m τ) 0 := by
  have hP0 : heatPoly n τ + (0 : ℝ) • derivative^[m] (heatPoly n τ) = heatPoly n τ := by simp
  have hcoeff : ∀ k, ContDiffAt ℝ ω
      (fun t : ℝ ↦ (heatPoly n τ + t • derivative^[m] (heatPoly n τ)).coeff k) 0 :=
    fun k ↦ (contDiff_coeff_heatPoly_add_smul τ m k).contDiffAt
  have h := hasDerivAt_sortedRoots (n := n) (k := ω) (t₀ := 0)
    (P := fun t : ℝ ↦ heatPoly n τ + t • derivative^[m] (heatPoly n τ)) (by simp) hcoeff
    (fun t ↦ natDegree_heatPoly_add_smul hm τ t) (by rw [hP0]; exact simpleRooted_heatPoly hτ)
  refine h.congr_deriv ?_
  funext i
  have hd : deriv (fun t : ℝ ↦ (heatPoly n τ + t • derivative^[m] (heatPoly n τ)).eval
      (sortedRoots n (heatPoly n τ + (0 : ℝ) • derivative^[m] (heatPoly n τ)) i)) 0 =
      (derivative^[m] (heatPoly n τ)).eval (sortedRoots n (heatPoly n τ) i) := by
    rw [hP0]
    refine HasDerivAt.deriv ?_
    have : (fun t : ℝ ↦ (heatPoly n τ + t • derivative^[m] (heatPoly n τ)).eval
        (sortedRoots n (heatPoly n τ) i)) = fun t : ℝ ↦
        (heatPoly n τ).eval (sortedRoots n (heatPoly n τ) i) +
          t * (derivative^[m] (heatPoly n τ)).eval (sortedRoots n (heatPoly n τ) i) := by
      funext t
      simp
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      ((derivative^[m] (heatPoly n τ)).eval (sortedRoots n (heatPoly n τ) i))).const_add
      ((heatPoly n τ).eval (sortedRoots n (heatPoly n τ) i))
  rw [hd, hP0, hermiteMode, div_eq_inv_mul, mul_neg, neg_mul]

/-! ### The coupling shifts the parameter -/

/-- The zeroth mode is the zero vector: `H_{n,τ}` vanishes at its roots. -/
theorem hermiteMode_zero (n : ℕ) (hτ : 0 ≤ τ) : hermiteMode n 0 τ = 0 := by
  funext i
  rw [hermiteMode]
  simp [eval_heatPoly_sortedRoots hτ]

/-- Paper eq. (109) on the perturbed family: convolving with `H_{n,σ}` is the heat operator,
which commutes with `∂ᵐ`, so the family at parameter `τ` is carried to the family at `τ + σ`. -/
theorem conv_heatPoly_add_smul (hm : 1 ≤ m) (τ σ t : ℝ) :
    (heatPoly n τ + t • derivative^[m] (heatPoly n τ)) ⊞[n] heatPoly n σ =
      heatPoly n (τ + σ) + t • derivative^[m] (heatPoly n (τ + σ)) := by
  have hop : heatOp n σ (heatPoly n τ) = heatPoly n (τ + σ) := by
    rw [← conv_heatPoly (natDegree_heatPoly n τ).le, heatPoly_conv_heatPoly]
  rw [conv_heatPoly (natDegree_heatPoly_add_smul hm τ t).le, map_add, map_smul,
    ← iterate_derivative_heatOp, hop]

/-- Paper eq. (110): the coupling operator carries the `m`-th mode at parameter `τ` to the
`m`-th mode at parameter `τ + σ`. This is the whole content of the eigenvalue equation: the
perturbation `H_{n,τ} + t H_{n,τ}⁽ᵐ⁾` convolves with `H_{n,σ}` to the *same* perturbation at
parameter `τ + σ`, so the input velocity `v⁽ᵐ'τ⁾` is carried to the output velocity
`v⁽ᵐ'τ⁺σ⁾`. -/
theorem hermiteCoupling_hermiteMode (hτ : 0 < τ) (hσ : 0 ≤ σ) (m : ℕ) :
    hermiteCoupling n τ σ (hermiteMode n m τ) = hermiteMode n m (τ + σ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hermiteMode_zero n hτ.le, hermiteMode_zero n (by linarith : (0 : ℝ) ≤ τ + σ), map_zero]
  have hτσ : 0 < τ + σ := by linarith
  have hP0 : heatPoly n τ + (0 : ℝ) • derivative^[m] (heatPoly n τ) = heatPoly n τ := by simp
  -- the input curve and its velocity
  have hpair : HasDerivAt (fun t : ℝ ↦
      ((sortedRoots n (heatPoly n τ + t • derivative^[m] (heatPoly n τ)),
        sortedRoots n (heatPoly n σ)) : (Fin n → ℝ) × (Fin n → ℝ)))
      (hermiteMode n m τ, 0) 0 :=
    (hasDerivAt_sortedRoots_heatPoly_add hτ hm).prodMk (hasDerivAt_const _ _)
  have hbase : SimpleRooted (rootPoly (sortedRoots n (heatPoly n τ)) ⊞[n]
      rootPoly (sortedRoots n (heatPoly n σ))) := by
    rw [rootPoly_sortedRoots_heatPoly hτ.le, rootPoly_sortedRoots_heatPoly hσ,
      heatPoly_conv_heatPoly]
    exact simpleRooted_heatPoly hτσ
  -- the chain rule through `Ω`
  have hchain : HasDerivAt (fun t : ℝ ↦
      rootMap (sortedRoots n (heatPoly n τ + t • derivative^[m] (heatPoly n τ)))
        (sortedRoots n (heatPoly n σ))) (hermiteCoupling n τ σ (hermiteMode n m τ)) 0 := by
    simpa [Function.comp_def, hermiteCoupling_apply] using
      (hasFDerivAt_rootMap hbase).comp_hasDerivAt_of_eq (0 : ℝ) hpair (by rw [hP0])
  -- the output curve is the same family at parameter `τ + σ`
  have hout : (fun t : ℝ ↦
      sortedRoots n (heatPoly n (τ + σ) + t • derivative^[m] (heatPoly n (τ + σ)))) =ᶠ[𝓝 0]
      fun t : ℝ ↦ rootMap (sortedRoots n (heatPoly n τ + t • derivative^[m] (heatPoly n τ)))
        (sortedRoots n (heatPoly n σ)) := by
    filter_upwards [eventually_simpleRooted_heatPoly_add_smul hτ hm] with t ht
    rw [rootMap, rootPoly_sortedRoots (monic_heatPoly_add_smul hm τ t)
      (natDegree_heatPoly_add_smul hm τ t) ht.realRooted, rootPoly_sortedRoots_heatPoly hσ,
      conv_heatPoly_add_smul hm]
  exact (hchain.congr_of_eventuallyEq hout).unique
    (hasDerivAt_sortedRoots_heatPoly_add hτσ hm)

/-! ### Dilation: how the modes depend on `τ` -/

/-- Beyond degree `n` the modes vanish, since `H_{n,τ}⁽ᵐ⁾ = 0`. -/
theorem hermiteMode_of_lt (h : n < m) (τ : ℝ) : hermiteMode n m τ = 0 := by
  funext i
  rw [hermiteMode, iterate_derivative_heatPoly, Nat.descFactorial_eq_zero_iff_lt.2 h]
  simp

/-- Paper eq. (111) in the form the eigenvalue equation needs: dilating the heat parameter by
`c²` scales the `m`-th mode by `c¹⁻ᵐ`. Both sides use the Appell property
`H_{n,τ}⁽ᵐ⁾ = (n)ₘ H_{n-m,τ}`, after which the dilation is the functional equation
`H_{a,c²τ}(c x) = cᵃ H_{a,τ}(x)` and the exponent bookkeeping is `(m-1) + (n-m) = n-1`. -/
theorem pow_smul_hermiteMode {c : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hm : 1 ≤ m) :
    c ^ (m - 1) • hermiteMode n m (c ^ 2 * τ) = hermiteMode n m τ := by
  rcases le_or_gt m n with hmn | hmn
  · funext i
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
    have hDe : (heatPoly (n - 1) τ).eval (sortedRoots n (heatPoly n τ) i) ≠ 0 := by
      have hne := eval_derivative_heatPoly_ne_zero hτ i
      rw [derivative_heatPoly', eval_smul, smul_eq_mul] at hne
      exact fun h0 ↦ hne (by rw [h0, mul_zero])
    have hpow : c ^ (m - 1) * c ^ (n - m) = c ^ (n - 1) := by
      rw [← pow_add]
      congr 1
      lia
    have hcpow : c ^ (n - 1) ≠ 0 := pow_ne_zero _ hc.ne'
    rw [Pi.smul_apply, smul_eq_mul, hermiteMode, hermiteMode,
      sortedRoots_heatPoly_sq_mul hτ.le hc.le, Pi.smul_apply, smul_eq_mul,
      iterate_derivative_heatPoly, iterate_derivative_heatPoly,
      derivative_heatPoly', derivative_heatPoly']
    simp only [eval_smul, smul_eq_mul, eval_heatPoly_mul]
    field_simp
    linear_combination (-(n.descFactorial m : ℝ) *
      (heatPoly (n - m) τ).eval (sortedRoots n (heatPoly n τ) i)) * hpow
  · rw [hermiteMode_of_lt hmn, hermiteMode_of_lt hmn, smul_zero]

/-! ### The eigenvalue equation -/

/-- Paper eq. (105): `v⁽ᵐ'τ⁾` is an eigenvector of `E_{n;τ,σ}` with eigenvalue
`(τ/(τ+σ))^{(m-1)/2}`, written as `√(τ/(τ+σ))` to the power `m - 1`. -/
theorem hermiteCoupling_hermiteMode_eq_smul (hτ : 0 < τ) (hσ : 0 ≤ σ) (hm : 1 ≤ m) :
    hermiteCoupling n τ σ (hermiteMode n m τ) =
      Real.sqrt (τ / (τ + σ)) ^ (m - 1) • hermiteMode n m τ := by
  have hτσ : 0 < τ + σ := by linarith
  have hcpos : 0 < Real.sqrt ((τ + σ) / τ) := Real.sqrt_pos.2 (by positivity)
  have hc2 : Real.sqrt ((τ + σ) / τ) ^ 2 * τ = τ + σ := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hkey := pow_smul_hermiteMode (n := n) (m := m) (c := Real.sqrt ((τ + σ) / τ)) hτ hcpos hm
  rw [hc2] at hkey
  have hmul : Real.sqrt (τ / (τ + σ)) * Real.sqrt ((τ + σ) / τ) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show τ / (τ + σ) * ((τ + σ) / τ) = 1 by field_simp]
    exact Real.sqrt_one
  rw [hermiteCoupling_hermiteMode hτ hσ m, ← hkey, smul_smul, ← mul_pow, hmul, one_pow, one_smul]

/-- Paper eq. (107): at equal parameters the `m`-th eigenvalue is `2^{-(m-1)/2}`. -/
theorem hermiteCoupling_self_hermiteMode (hτ : 0 < τ) (hm : 1 ≤ m) :
    hermiteCoupling n τ τ (hermiteMode n m τ) = (Real.sqrt 2)⁻¹ ^ (m - 1) • hermiteMode n m τ := by
  rw [hermiteCoupling_hermiteMode_eq_smul hτ hτ.le hm,
    show τ / (τ + τ) = (2 : ℝ)⁻¹ by field_simp; ring, Real.sqrt_inv]

/-- Paper Theorem A.1, last step of the proof: the first mode is the constant vector `-1`, the
translation direction, so the remaining modes span `1⊥`. -/
theorem hermiteMode_one (hτ : 0 < τ) : hermiteMode n 1 τ = fun _ ↦ -1 := by
  funext i
  rw [hermiteMode]
  simp only [Function.iterate_one]
  rw [neg_div, div_self (eval_derivative_heatPoly_ne_zero hτ i)]

/-- Paper Example A.2: the second mode is the radial direction `-h⁽τ⁾/τ`, along which a
configuration dilates. The Hermite equation `τ H'' - X H' + n H = 0` reads `τ H''(hᵢ) = hᵢ H'(hᵢ)`
at a root. -/
theorem hermiteMode_two (hτ : 0 < τ) :
    hermiteMode n 2 τ = fun i ↦ -(sortedRoots n (heatPoly n τ) i / τ) := by
  funext i
  have hne := eval_derivative_heatPoly_ne_zero hτ i
  have hroot := eval_heatPoly_sortedRoots (n := n) hτ.le i
  have hode := congrArg (Polynomial.eval (sortedRoots n (heatPoly n τ) i)) (heatPoly_ode n τ)
  simp only [eval_add, eval_sub, eval_mul, eval_smul, eval_X, smul_eq_mul, eval_zero,
    hroot, mul_zero, add_zero] at hode
  rw [hermiteMode]
  simp only [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id_eq]
  field_simp
  linear_combination -hode

/-- The radial direction is the second mode, so the coupling scales it by `√(τ/(τ+σ))`: the
dilation `h⁽τ⁾ ↦ √((τ+σ)/τ) h⁽τ⁾` carries `H_{n,τ}` to `H_{n,τ+σ}`. -/
theorem hermiteCoupling_sortedRoots_heatPoly (hτ : 0 < τ) (hσ : 0 ≤ σ) :
    hermiteCoupling n τ σ (sortedRoots n (heatPoly n τ)) =
      Real.sqrt (τ / (τ + σ)) • sortedRoots n (heatPoly n τ) := by
  have hv : (fun i ↦ -(sortedRoots n (heatPoly n τ) i / τ)) =
      (-τ⁻¹ : ℝ) • sortedRoots n (heatPoly n τ) := by
    funext i
    simp [div_eq_inv_mul]
  have h2 := hermiteCoupling_hermiteMode_eq_smul (n := n) (m := 2) hτ hσ (by lia)
  rw [hermiteMode_two hτ, hv, map_smul, pow_one] at h2
  exact smul_right_injective (Fin n → ℝ) (show (-τ⁻¹ : ℝ) ≠ 0 by simpa using hτ.ne')
    (show (-τ⁻¹ : ℝ) • _ = (-τ⁻¹ : ℝ) • _ by rw [h2, smul_comm])

/-! ### Orthogonality of the modes -/

/-- Paper eq. (112): the modes are mutually orthogonal for the Euclidean inner product, and
`τᵐ⁻¹ ‖v⁽ᵐ'τ⁾‖² = (n)ₘ`. Through the Appell property this is Gauss–Hermite quadrature applied
to `H_{n-m,τ} H_{n-l,τ}` (`Score/Quadrature.lean`). -/
theorem sum_hermiteMode_mul_hermiteMode (hτ : 0 < τ) {l : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hl : 1 ≤ l) (hln : l ≤ n) :
    τ ^ (m - 1) * ∑ i, hermiteMode n m τ i * hermiteMode n l τ i =
      if m = l then (n.descFactorial m : ℝ) else 0 := by
  have hn : 1 ≤ n := le_trans hm hmn
  have hfacne : ((n.factorial : ℝ) * τ ^ (n - 1)) ≠ 0 := by
    have : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    positivity
  have hprod : ∀ i : Fin n, hermiteMode n m τ i * hermiteMode n l τ i =
      (n.descFactorial m : ℝ) * (n.descFactorial l : ℝ) *
        ((heatPoly (n - m) τ).eval (sortedRoots n (heatPoly n τ) i) *
          (heatPoly (n - l) τ).eval (sortedRoots n (heatPoly n τ) i) /
            ((derivative (heatPoly n τ)).eval (sortedRoots n (heatPoly n τ) i)) ^ 2) := by
    intro i
    have hD := eval_derivative_heatPoly_ne_zero hτ i
    rw [hermiteMode, hermiteMode, iterate_derivative_heatPoly, iterate_derivative_heatPoly]
    simp only [eval_smul, smul_eq_mul]
    field_simp
  have hS : ∑ i, (heatPoly (n - m) τ).eval (sortedRoots n (heatPoly n τ) i) *
        (heatPoly (n - l) τ).eval (sortedRoots n (heatPoly n τ) i) /
          ((derivative (heatPoly n τ)).eval (sortedRoots n (heatPoly n τ) i)) ^ 2 =
      (if n - m = n - l then (((n - m).factorial : ℝ) * τ ^ (n - m)) else 0) /
        ((n.factorial : ℝ) * τ ^ (n - 1)) := by
    rw [eq_div_iff hfacne, ← sum_eval_heatPoly_mul_div_sq hτ hn (by lia : n - m < n)
      (by lia : n - l < n)]
    ring
  rw [sum_congr rfl fun i _ ↦ hprod i, ← mul_sum, hS]
  rcases eq_or_ne m l with rfl | hml
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    have hfd : (((n - m).factorial : ℝ)) * (n.descFactorial m : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hmn
    have hpow : τ ^ (m - 1) * τ ^ (n - m) = τ ^ (n - 1) := by
      rw [← pow_add]
      congr 1
      lia
    field_simp
    linear_combination ((n.descFactorial m : ℝ) * τ ^ (n - 1)) * hfd +
      ((n.descFactorial m : ℝ) * (n.descFactorial m : ℝ) * ((n - m).factorial : ℝ)) * hpow
  · rw [ite_eq_right hml, ite_eq_right (by lia : ¬ n - m = n - l)]
    simp

/-- The squared Euclidean norm of the `m`-th mode: `τᵐ⁻¹ ‖v⁽ᵐ'τ⁾‖² = (n)ₘ`. -/
theorem sum_sq_hermiteMode (hτ : 0 < τ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    τ ^ (m - 1) * ∑ i, hermiteMode n m τ i ^ 2 = (n.descFactorial m : ℝ) := by
  have h := sum_hermiteMode_mul_hermiteMode hτ hm hmn hm hmn
  rw [ite_eq_left rfl] at h
  rw [← h]
  exact congrArg _ (sum_congr rfl fun i _ ↦ pow_two _)

/-- The modes of order `1 ≤ m ≤ n` are nonzero. -/
theorem sum_sq_hermiteMode_pos (hτ : 0 < τ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    0 < ∑ i, hermiteMode n m τ i ^ 2 := by
  have h := sum_sq_hermiteMode hτ hm hmn
  have hd : (0 : ℝ) < (n.descFactorial m : ℝ) := by
    have : n.descFactorial m ≠ 0 := fun hc ↦ absurd (Nat.descFactorial_eq_zero_iff_lt.1 hc) (by lia)
    exact_mod_cast Nat.pos_of_ne_zero this
  nlinarith [pow_pos hτ (m - 1), sum_nonneg fun i (_ : i ∈ univ) ↦ sq_nonneg (hermiteMode n m τ i)]

/-- The `m`-th mode is nonzero for `1 ≤ m ≤ n`. -/
theorem hermiteMode_ne_zero (hτ : 0 < τ) (hm : 1 ≤ m) (hmn : m ≤ n) : hermiteMode n m τ ≠ 0 := by
  intro h
  have hpos := sum_sq_hermiteMode_pos hτ hm hmn
  rw [h] at hpos
  simp at hpos

/-- Paper eq. (120): every mode beyond the first is centered, being orthogonal to `v⁽¹⁾ = -1`. -/
theorem sum_hermiteMode (hτ : 0 < τ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∑ i, hermiteMode n m τ i = 0 := by
  have h := sum_hermiteMode_mul_hermiteMode hτ (m := m) (l := 1) (by lia) hmn le_rfl (by lia)
  rw [ite_eq_right (by lia : ¬ m = 1), hermiteMode_one hτ] at h
  simp only [mul_neg, mul_one, sum_neg_distrib] at h
  rw [neg_eq_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hτ.ne')

/-- Paper eq. (120): every mode but the second is orthogonal to the configuration `h⁽τ⁾`, which
is `-τ v⁽²⁾` by `hermiteMode_two`. Together with `sum_hermiteMode` this says that the modes
`m ≥ 3` are tangent to the normalized root manifold of paper eq. (116). -/
theorem sum_hermiteMode_mul_sortedRoots_heatPoly (hτ : 0 < τ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hm2 : m ≠ 2) : ∑ i, hermiteMode n m τ i * sortedRoots n (heatPoly n τ) i = 0 := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hroot : ∀ i, sortedRoots n (heatPoly n τ) i = -(τ * hermiteMode n 2 τ i) := fun i ↦ by
    simp only [hermiteMode_two hτ]
    field_simp
  have h0 : ∑ i, hermiteMode n m τ i * hermiteMode n 2 τ i = 0 := by
    by_cases h2n : 2 ≤ n
    · have h := sum_hermiteMode_mul_hermiteMode hτ hm hmn (by lia : 1 ≤ 2) h2n
      rw [ite_eq_right hm2] at h
      exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hτ0)
    · rw [hermiteMode_of_lt (by lia : n < 2) τ]
      simp
  have hrw : ∑ i, hermiteMode n m τ i * sortedRoots n (heatPoly n τ) i =
      -(τ * ∑ i, hermiteMode n m τ i * hermiteMode n 2 τ i) := by
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [hroot i]; ring
  rw [hrw, h0, mul_zero, neg_zero]

/-! ### The modes as an orthogonal basis -/

/-- The `n` modes of order `1, …, n`, indexed by `Fin n`. -/
noncomputable def hermiteModes (n : ℕ) (τ : ℝ) (k : Fin n) : Fin n → ℝ :=
  hermiteMode n (k.1 + 1) τ

/-- Paper eq. (112) indexed by `Fin n`: the modes are pairwise orthogonal. -/
theorem sum_hermiteModes_mul (hτ : 0 < τ) (k l : Fin n) :
    ∑ i, hermiteModes n τ k i * hermiteModes n τ l i =
      if k = l then ∑ i, hermiteModes n τ k i ^ 2 else 0 := by
  rcases eq_or_ne k l with rfl | hkl
  · rw [ite_eq_left rfl]
    exact sum_congr rfl fun i _ ↦ (pow_two _).symm
  · rw [ite_eq_right hkl]
    have h := sum_hermiteMode_mul_hermiteMode (n := n) (m := k.1 + 1) (l := l.1 + 1) hτ
      (by lia) k.isLt (by lia) l.isLt
    rw [ite_eq_right (by simpa [Fin.val_inj] using hkl : ¬ k.1 + 1 = l.1 + 1)] at h
    have hτp : τ ^ (k.1 + 1 - 1) ≠ 0 := pow_ne_zero _ hτ.ne'
    exact (mul_eq_zero.1 h).resolve_left hτp

theorem sum_sq_hermiteModes_pos (hτ : 0 < τ) (k : Fin n) :
    0 < ∑ i, hermiteModes n τ k i ^ 2 :=
  sum_sq_hermiteMode_pos hτ (by lia) k.isLt

theorem hermiteModes_ne_zero (hτ : 0 < τ) (k : Fin n) : hermiteModes n τ k ≠ 0 := by
  intro h
  have := sum_sq_hermiteModes_pos hτ k
  rw [h] at this
  simp at this

/-- Paper eq. (105) indexed by `Fin n`. -/
theorem hermiteCoupling_hermiteModes (hτ : 0 < τ) (hσ : 0 ≤ σ) (k : Fin n) :
    hermiteCoupling n τ σ (hermiteModes n τ k) =
      Real.sqrt (τ / (τ + σ)) ^ k.1 • hermiteModes n τ k := by
  simpa [hermiteModes] using
    hermiteCoupling_hermiteMode_eq_smul (n := n) (m := k.1 + 1) hτ hσ (by lia)

/-- Paper Theorem A.1: the `n` modes are linearly independent, hence a basis of `ℝⁿ`. An
orthogonal family of nonzero vectors is independent: pair a vanishing combination with one
mode. -/
theorem linearIndependent_hermiteModes (hτ : 0 < τ) :
    LinearIndependent ℝ (hermiteModes n τ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have happ : ∀ i, ∑ l, g l * hermiteModes n τ l i = 0 := by
    intro i
    have := congrFun hg i
    simpa using this
  have hpair : ∑ i, (∑ l, g l * hermiteModes n τ l i) * hermiteModes n τ k i = 0 := by
    rw [sum_congr rfl fun i _ ↦ by rw [happ i, zero_mul]]
    simp
  rw [sum_congr rfl fun i _ ↦ sum_mul _ _ _, sum_comm] at hpair
  rw [sum_congr rfl fun l _ ↦ (by simp only [mul_assoc, ← mul_sum] :
    ∑ i, g l * hermiteModes n τ l i * hermiteModes n τ k i =
      g l * ∑ i, hermiteModes n τ l i * hermiteModes n τ k i),
    sum_eq_single k] at hpair
  · rw [sum_hermiteModes_mul hτ, ite_eq_left rfl] at hpair
    exact (mul_eq_zero.1 hpair).resolve_right (sum_sq_hermiteModes_pos hτ k).ne'
  · intro l _ hlk
    rw [sum_hermiteModes_mul hτ, ite_eq_right hlk, mul_zero]
  · intro h
    exact absurd (mem_univ k) h

/-- Paper Theorem A.1: the modes form a basis of `ℝⁿ`. -/
noncomputable def hermiteModeBasis (n : ℕ) (τ : ℝ) (hτ : 0 < τ) : Basis (Fin n) ℝ (Fin n → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' (hermiteModes n τ)
    (linearIndependent_hermiteModes hτ) (by simp)

@[simp]
theorem coe_hermiteModeBasis (n : ℕ) (τ : ℝ) (hτ : 0 < τ) :
    ⇑(hermiteModeBasis n τ hτ) = hermiteModes n τ :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- Every vector is a combination of the modes. -/
theorem exists_sum_smul_hermiteModes (hτ : 0 < τ) (u : Fin n → ℝ) :
    ∃ c : Fin n → ℝ, u = ∑ k, c k • hermiteModes n τ k := by
  refine ⟨fun k ↦ (hermiteModeBasis n τ hτ).repr u k, ?_⟩
  have h := (hermiteModeBasis n τ hτ).sum_repr u
  rw [coe_hermiteModeBasis] at h
  exact h.symm

/-! ### Symmetry, positive definiteness, and the spectrum -/

/-- Pairing two combinations of the modes: orthogonality kills the off-diagonal terms. -/
theorem sum_mul_of_sum_smul_hermiteModes (hτ : 0 < τ) (c d : Fin n → ℝ) :
    ∑ i, (∑ k, c k • hermiteModes n τ k) i * (∑ l, d l • hermiteModes n τ l) i =
      ∑ k, c k * d k * ∑ i, hermiteModes n τ k i ^ 2 := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have step : ∀ i : Fin n,
      (∑ k, c k * hermiteModes n τ k i) * (∑ l, d l * hermiteModes n τ l i) =
        ∑ k, ∑ l, c k * d l * (hermiteModes n τ k i * hermiteModes n τ l i) := fun i ↦ by
    rw [sum_mul_sum]
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring
  rw [sum_congr rfl fun i _ ↦ step i, sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm, sum_eq_single k]
  · rw [← mul_sum, sum_hermiteModes_mul hτ, ite_eq_left rfl]
  · intro l _ hlk
    rw [← mul_sum, sum_hermiteModes_mul hτ, ite_eq_right (Ne.symm hlk), mul_zero]
  · intro hk
    exact absurd (mem_univ k) hk

/-- The `k`-th mode coordinate of a vector, read off by pairing with the `k`-th mode. -/
theorem sum_mul_hermiteModes_eq (hτ : 0 < τ) (c : Fin n → ℝ) (k : Fin n) :
    ∑ i, (∑ l, c l • hermiteModes n τ l) i * hermiteModes n τ k i =
      c k * ∑ i, hermiteModes n τ k i ^ 2 := by
  have hd : ∑ l, (if l = k then (1 : ℝ) else 0) • hermiteModes n τ l = hermiteModes n τ k := by
    simp
  have hpair := sum_mul_of_sum_smul_hermiteModes hτ c fun l ↦ if l = k then (1 : ℝ) else 0
  rw [hd] at hpair
  rw [hpair, sum_eq_single k]
  · rw [ite_eq_left rfl, mul_one]
  · intro l _ hlk
    rw [ite_eq_right hlk, mul_zero, zero_mul]
  · intro hk
    exact absurd (mem_univ k) hk

/-- The coupling operator in mode coordinates: it multiplies the `k`-th coordinate by
`(τ/(τ+σ))^{k/2}`. -/
theorem hermiteCoupling_sum_smul_hermiteModes (hτ : 0 < τ) (hσ : 0 ≤ σ) (c : Fin n → ℝ) :
    hermiteCoupling n τ σ (∑ k, c k • hermiteModes n τ k) =
      ∑ k, (c k * Real.sqrt (τ / (τ + σ)) ^ k.1) • hermiteModes n τ k := by
  rw [map_sum]
  exact sum_congr rfl fun k _ ↦ by
    rw [map_smul, hermiteCoupling_hermiteModes hτ hσ, smul_smul]

/-- Paper Theorem A.1: `E_{n;τ,σ}` is symmetric for the Euclidean inner product. The modes are
an orthogonal eigenbasis, so the two pairings are the same diagonal sum. -/
theorem sum_hermiteCoupling_mul (hτ : 0 < τ) (hσ : 0 ≤ σ) (u v : Fin n → ℝ) :
    ∑ i, hermiteCoupling n τ σ u i * v i = ∑ i, u i * hermiteCoupling n τ σ v i := by
  obtain ⟨c, rfl⟩ := exists_sum_smul_hermiteModes hτ u
  obtain ⟨d, rfl⟩ := exists_sum_smul_hermiteModes hτ v
  rw [hermiteCoupling_sum_smul_hermiteModes hτ hσ, hermiteCoupling_sum_smul_hermiteModes hτ hσ,
    sum_mul_of_sum_smul_hermiteModes hτ, sum_mul_of_sum_smul_hermiteModes hτ]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Paper Theorem A.1: `E_{n;τ,σ}` is positive definite. -/
theorem sum_hermiteCoupling_mul_self_pos (hτ : 0 < τ) (hσ : 0 ≤ σ) {u : Fin n → ℝ} (hu : u ≠ 0) :
    0 < ∑ i, hermiteCoupling n τ σ u i * u i := by
  obtain ⟨c, rfl⟩ := exists_sum_smul_hermiteModes hτ u
  obtain ⟨k₀, hk₀⟩ : ∃ k, c k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hu (by simp [hcon])
  rw [hermiteCoupling_sum_smul_hermiteModes hτ hσ, sum_mul_of_sum_smul_hermiteModes hτ]
  have hpos : ∀ k : Fin n, 0 < Real.sqrt (τ / (τ + σ)) ^ k.1 :=
    fun k ↦ pow_pos (Real.sqrt_pos.2 (by positivity)) _
  have hfac : ∀ k : Fin n, c k * Real.sqrt (τ / (τ + σ)) ^ k.1 * c k *
      ∑ i, hermiteModes n τ k i ^ 2 =
      c k ^ 2 * (Real.sqrt (τ / (τ + σ)) ^ k.1 * ∑ i, hermiteModes n τ k i ^ 2) := fun k ↦ by ring
  refine sum_pos' (fun k _ ↦ ?_) ⟨k₀, mem_univ k₀, ?_⟩
  · rw [hfac k]
    exact mul_nonneg (sq_nonneg _)
      (mul_nonneg (hpos k).le (sum_sq_hermiteModes_pos hτ k).le)
  · rw [hfac k₀]
    exact mul_pos (sq_pos_of_ne_zero hk₀) (mul_pos (hpos k₀) (sum_sq_hermiteModes_pos hτ k₀))

/-- Paper eq. (106): the eigenvalues of `E_{n;τ,σ}` are exactly the `n` numbers
`(τ/(τ+σ))^{(m-1)/2}`, `1 ≤ m ≤ n`. For a finite-dimensional space this is the spectrum. -/
theorem exists_ne_zero_hermiteCoupling_eq_smul_iff (hτ : 0 < τ) (hσ : 0 ≤ σ) (μ : ℝ) :
    (∃ u : Fin n → ℝ, u ≠ 0 ∧ hermiteCoupling n τ σ u = μ • u) ↔
      ∃ k : Fin n, μ = Real.sqrt (τ / (τ + σ)) ^ k.1 := by
  constructor
  · rintro ⟨u, hu, heq⟩
    obtain ⟨c, rfl⟩ := exists_sum_smul_hermiteModes hτ u
    rw [hermiteCoupling_sum_smul_hermiteModes hτ hσ] at heq
    obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hu (by simp [hcon])
    have hzero : ∑ l, (c l * Real.sqrt (τ / (τ + σ)) ^ l.1 - μ * c l) • hermiteModes n τ l = 0 := by
      simp only [sub_smul, sum_sub_distrib]
      rw [heq, smul_sum]
      simp only [smul_smul]
      exact sub_self _
    have hcoef := Fintype.linearIndependent_iff.1 (linearIndependent_hermiteModes hτ) _ hzero k
    refine ⟨k, ?_⟩
    have hfac : (Real.sqrt (τ / (τ + σ)) ^ k.1 - μ) * c k = 0 := by linear_combination hcoef
    exact (sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hk)).symm
  · rintro ⟨k, rfl⟩
    exact ⟨hermiteModes n τ k, hermiteModes_ne_zero hτ k, hermiteCoupling_hermiteModes hτ hσ k⟩

/-- Paper Theorem A.1, last clause, in the sharpest form the eigenbasis gives: a vector
orthogonal to the first `j` modes is a combination of the modes `m > j`, whose eigenvalues are
at most `√(τ/(τ+σ))^j`, so the coupling contracts its Euclidean norm by `(τ/(τ+σ))^{j/2}`.
The project's `Fin n → ℝ` carries the *sup* norm (the same reason the split distance of
`Outlook/Stability.lean` is written out by hand), so the statement is an inequality between
sums of squares rather than one about `‖·‖`. -/
theorem sum_sq_hermiteCoupling_le_pow (hτ : 0 < τ) (hσ : 0 ≤ σ) {j : ℕ} {u : Fin n → ℝ}
    (hu : ∀ m, 1 ≤ m → m ≤ j → ∑ i, u i * hermiteMode n m τ i = 0) :
    ∑ i, hermiteCoupling n τ σ u i ^ 2 ≤ (τ / (τ + σ)) ^ j * ∑ i, u i ^ 2 := by
  have hτσ : 0 < τ + σ := by linarith
  have hq0 : (0 : ℝ) ≤ τ / (τ + σ) := by positivity
  have hq1 : τ / (τ + σ) ≤ 1 := (div_le_one hτσ).2 (by linarith)
  obtain ⟨c, rfl⟩ := exists_sum_smul_hermiteModes hτ u
  -- the coefficients of the first `j` modes vanish
  have hzero : ∀ k : Fin n, k.1 + 1 ≤ j → c k = 0 := by
    intro k hk
    have hpair := sum_mul_hermiteModes_eq hτ c k
    have hLHS : ∑ i, (∑ l, c l • hermiteModes n τ l) i * hermiteModes n τ k i = 0 :=
      hu (k.1 + 1) (by lia) hk
    rw [hLHS] at hpair
    exact (mul_eq_zero.1 hpair.symm).resolve_right (sum_sq_hermiteModes_pos hτ k).ne'
  -- both sides in mode coordinates
  have hsq : ∀ e : Fin n → ℝ, ∑ i, (∑ k, e k • hermiteModes n τ k) i ^ 2 =
      ∑ k, e k * e k * ∑ i, hermiteModes n τ k i ^ 2 := fun e ↦ by
    rw [← sum_mul_of_sum_smul_hermiteModes hτ e e]
    exact sum_congr rfl fun i _ ↦ pow_two _
  rw [hermiteCoupling_sum_smul_hermiteModes hτ hσ, hsq, hsq, mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  have hlam : Real.sqrt (τ / (τ + σ)) ^ k.1 * Real.sqrt (τ / (τ + σ)) ^ k.1 =
      (τ / (τ + σ)) ^ k.1 := by
    rw [← pow_add, ← two_mul, pow_mul, Real.sq_sqrt hq0]
  by_cases hk : k.1 + 1 ≤ j
  · rw [hzero k hk]
    simp
  · have hpow : (τ / (τ + σ)) ^ k.1 ≤ (τ / (τ + σ)) ^ j :=
      pow_le_pow_of_le_one hq0 hq1 (by lia)
    have hexp : c k * Real.sqrt (τ / (τ + σ)) ^ k.1 * (c k * Real.sqrt (τ / (τ + σ)) ^ k.1) *
        ∑ i, hermiteModes n τ k i ^ 2 =
        (τ / (τ + σ)) ^ k.1 * (c k * c k * ∑ i, hermiteModes n τ k i ^ 2) := by
      rw [← hlam]; ring
    rw [hexp]
    exact mul_le_mul_of_nonneg_right hpow
      (mul_nonneg (mul_self_nonneg (c k)) (sum_sq_hermiteModes_pos hτ k).le)

/-- Paper Theorem A.1, last clause: on the centered hyperplane `1⊥` the coupling contracts the
Euclidean norm by `√(τ/(τ+σ))`, which is its operator norm there (attained at the second mode).
The first mode is the constant vector (`hermiteMode_one`), so `1⊥` is the span of the rest. -/
theorem sum_sq_hermiteCoupling_le (hτ : 0 < τ) (hσ : 0 ≤ σ) {u : Fin n → ℝ} (hu : ∑ i, u i = 0) :
    ∑ i, hermiteCoupling n τ σ u i ^ 2 ≤ τ / (τ + σ) * ∑ i, u i ^ 2 := by
  refine le_of_le_of_eq (sum_sq_hermiteCoupling_le_pow (j := 1) hτ hσ fun m hm1 hm2 ↦ ?_) ?_
  · obtain rfl : m = 1 := le_antisymm hm2 hm1
    simp only [hermiteMode_one hτ, mul_neg, mul_one, sum_neg_distrib, hu, neg_zero]
  · rw [pow_one]

/-- The form paper Appendix B needs: on the tangent space to the normalized root manifold of
paper eq. (116) — the vectors orthogonal to both `1` and `h⁽τ⁾` — the coupling contracts by
`τ/(τ+σ)`, one factor `√(τ/(τ+σ))` better than on `1⊥` alone, because the radial direction
`h⁽τ⁾` is the second mode (`hermiteMode_two`). -/
theorem sum_sq_hermiteCoupling_le_sq (hτ : 0 < τ) (hσ : 0 ≤ σ) {u : Fin n → ℝ}
    (hu : ∑ i, u i = 0) (hu' : ∑ i, u i * sortedRoots n (heatPoly n τ) i = 0) :
    ∑ i, hermiteCoupling n τ σ u i ^ 2 ≤ (τ / (τ + σ)) ^ 2 * ∑ i, u i ^ 2 := by
  refine sum_sq_hermiteCoupling_le_pow (j := 2) hτ hσ fun m hm1 hm2 ↦ ?_
  obtain rfl | rfl : m = 1 ∨ m = 2 := by lia
  · simp only [hermiteMode_one hτ, mul_neg, mul_one, sum_neg_distrib, hu, neg_zero]
  · have hterm : ∀ i, u i * -(sortedRoots n (heatPoly n τ) i / τ) =
        -(u i * sortedRoots n (heatPoly n τ) i) / τ := fun i ↦ by ring
    simp only [hermiteMode_two hτ, hterm, ← sum_div]
    rw [sum_neg_distrib, hu', neg_zero, zero_div]

end FiniteFree
