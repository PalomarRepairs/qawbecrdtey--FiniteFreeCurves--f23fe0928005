module

public import FiniteFreeCurves.Contraction.Frozen
public import FiniteFreeCurves.Score.Transport
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-!
# The one-sided root Jacobian is positive doubly stochastic

Paper Theorem 5.1 (book, ch. 14). Holding `β` fixed, the derivative of the output roots in the
input roots is the matrix

  `Eᵢⱼ = ∂Ω(α, β)ᵢ / ∂αⱼ`   (`jacobianLeft`),

and the theorem is that `E` is doubly stochastic with **every** entry strictly positive, as soon
as `α` is simple and `q = P_β` is not a point mass. The three parts are independent:

* the row sums are `1` because translating `α` translates the output (`rootMap_add_const`);
* the column sums are `1` because the output roots add up to `∑α + ∑β` (`sum_rootMap`);
* the entries are positive by the one-root pencil of `Contraction/Frozen.lean`. Implicit
  differentiation along `t ↦ Ω(update α j t, β)` gives `Eᵢⱼ = bⱼ(γᵢ)/r'(γᵢ)`
  (`jacobianLeft_eq_div`), and since `r = aⱼ - αⱼ bⱼ` vanishes at `γᵢ` the Wronskian satisfies
  `W(bⱼ, aⱼ)(γᵢ) = bⱼ(γᵢ) r'(γᵢ)`, so that

    `Eᵢⱼ = W(bⱼ, aⱼ)(γᵢ) / r'(γᵢ)²`,

  positive because `W(bⱼ, aⱼ)` is (`eval_wronskian_pencil_pos`). This is shorter than the paper's
  route, which gets nonnegativity from [GVSS26, Lemma 3.4] by approximating `β` with simple vectors
  and then argues separately that no entry vanishes, and it needs no interlacing argument.

The paper's "`q` is not a point mass" is `¬ ∃ b, β = fun _ ↦ b` here; `rootPoly_eq_pow_iff`
turns it into `∀ b, P_β ≠ (X - b)^n`, the form `Contraction/Frozen.lean` uses. No hypothesis
`2 ≤ n` is needed: in degree `n ≤ 1` every `β` is constant, so the hypothesis is already empty —
`jacobianLeft_pos` dispatches `n = 0` with `Fin.elim0`, and where `2 ≤ n` is genuinely wanted
downstream it comes from `Fintype.two_le_card_of_not_const` (`Contraction/Score.lean`).

Paper Example 5.4, the closed form of the weights for `q = xⁿ(x - b)`, is
`Contraction/Mixing.lean`.
-/

open Polynomial Finset Matrix
open scoped ContDiff

namespace FiniteFree

variable {n : ℕ}

/-! ### The matrix `E = D₁Ω` -/

/-- The one-sided root Jacobian `E = D₁Ω(α, β)` of paper Theorem 5.1, as a matrix: its `(i, j)`
entry is the velocity of the `i`-th output root when the `j`-th input root moves. -/
noncomputable def jacobianLeft (α β : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ jacobian α β (Pi.single j 1, 0) i

/-- The defining formula for an entry of `E`. -/
theorem jacobianLeft_apply (α β : Fin n → ℝ) (i j : Fin n) :
    jacobianLeft α β i j = jacobian α β (Pi.single j 1, 0) i := rfl

/-- `E` is the matrix of the one-sided Jacobian: `E *ᵥ u = D₁Ω u`. Both sides are linear in
`u`, so it is enough to check it on the standard basis, where it is the definition. -/
theorem jacobianLeft_mulVec (α β u : Fin n → ℝ) :
    jacobianLeft α β *ᵥ u = jacobian α β (u, 0) := by
  have hu : u = ∑ j, u j • (Pi.single j 1 : Fin n → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single u]
    exact Finset.sum_congr rfl fun j _ ↦ funext fun k ↦ by simp [Pi.single_apply, mul_ite]
  calc jacobianLeft α β *ᵥ u = ∑ j, u j • jacobian α β (Pi.single j 1, 0) := by
        funext i
        simp only [mulVec, dotProduct, jacobianLeft_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    _ = jacobian α β ((ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin n → ℝ)) u) := by
        conv_rhs => rw [hu]
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul]; rfl
    _ = jacobian α β (u, 0) := rfl

/-- Score transport in matrix form: `E s(α) = s(γ)` (paper eq. (25), one-sided). -/
theorem jacobianLeft_mulVec_score {α : Fin n → ℝ} (hα : Function.Injective α) (β : Fin n → ℝ) :
    jacobianLeft α β *ᵥ score α = score (rootMap α β) := by
  rw [jacobianLeft_mulVec]
  exact jacobian_score_left hα (simpleRooted_conv_of_injective_left hα β)

/-! ### Row and column sums -/

/-- Translating `α` translates every output root: `D₁Ω 1 = 1`. -/
theorem jacobian_one_zero {α β : Fin n → ℝ}
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) : jacobian α β (1, 0) = 1 := by
  refine (hasDerivAt_rootMap_line hout 1 0).unique ?_
  have heq : (fun t : ℝ ↦ rootMap (α + t • (1 : Fin n → ℝ)) (β + t • (0 : Fin n → ℝ)))
      = fun t : ℝ ↦ fun i ↦ rootMap α β i + t := by
    funext t
    rw [smul_zero, add_zero, show α + t • (1 : Fin n → ℝ) = fun i ↦ α i + t from
      funext fun i ↦ by simp, rootMap_add_const]
  rw [heq]
  exact hasDerivAt_pi.2 fun i ↦ by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (rootMap α β i)

/-- Paper Theorem 5.1: the rows of `E` sum to `1`. -/
theorem sum_row_jacobianLeft {α β : Fin n → ℝ}
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) (i : Fin n) :
    ∑ j, jacobianLeft α β i j = 1 := by
  have h : jacobianLeft α β *ᵥ 1 = 1 := by rw [jacobianLeft_mulVec, jacobian_one_zero hout]
  simpa [mulVec, dotProduct] using congrFun h i

/-- Paper Theorem 5.1: the columns of `E` sum to `1`, because the output roots add up to
`∑α + ∑β`. -/
theorem sum_col_jacobianLeft {α β : Fin n → ℝ}
    (hout : SimpleRooted (rootPoly α ⊞[n] rootPoly β)) (j : Fin n) :
    ∑ i, jacobianLeft α β i j = 1 := by
  have hline := hasDerivAt_rootMap_line hout (Pi.single j 1) 0
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i, rootMap (α + t • Pi.single j 1) (β + t • (0 : Fin n → ℝ)) i)
      (∑ i, jacobianLeft α β i j) 0 := by
    have h := HasDerivAt.sum (u := (univ : Finset (Fin n)))
      fun i _ ↦ hasDerivAt_pi.1 hline i
    rwa [Finset.sum_fn] at h
  have heq : (fun t : ℝ ↦ ∑ i, rootMap (α + t • Pi.single j 1) (β + t • (0 : Fin n → ℝ)) i)
      = fun t : ℝ ↦ (∑ i, α i + ∑ i, β i) + t := by
    funext t
    have h1 : ∑ i, ((α + t • Pi.single j 1 : Fin n → ℝ)) i = ∑ i, α i + t := by
      simp [Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq']
    rw [smul_zero, add_zero, sum_rootMap, h1]
    ring
  rw [heq] at hsum
  exact hsum.unique (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (∑ i, α i + ∑ i, β i))

/-! ### Implicit differentiation along the one-root pencil -/

section Succ

variable {α β : Fin (n + 1) → ℝ}

/-- Moving the `j`-th input root is a curve through `α`, and its velocity is the `j`-th column
of `E`. -/
theorem hasDerivAt_rootMap_update
    (hout : SimpleRooted (rootPoly α ⊞[n + 1] rootPoly β)) (j : Fin (n + 1)) :
    HasDerivAt (fun t : ℝ ↦ rootMap (Function.update α j t) β)
      (fun i ↦ jacobianLeft α β i j) (α j) := by
  have hline := hasDerivAt_rootMap_line hout (Pi.single j 1) (0 : Fin (n + 1) → ℝ)
  have h := hline.scomp_of_eq (α j) ((hasDerivAt_id (α j)).sub_const (α j)) (by simp)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · simp only [Function.comp_apply, smul_zero, add_zero]
    congr 1
    funext k
    rcases eq_or_ne k j with rfl | hk
    · simp
    · simp [hk]
  · funext i
    simp [jacobianLeft_apply]

/-- Implicit differentiation of the one-root pencil: the `(i, j)` entry of `E` is
`bⱼ(γᵢ)/r'(γᵢ)`, the paper's formula just before eq. (67). -/
theorem jacobianLeft_eq_div (hα : Function.Injective α) (i j : Fin (n + 1)) :
    jacobianLeft α β i j =
      (pencilSlope (rootPoly β) α j).eval (rootMap α β i) /
        (derivative (rootPoly α ⊞[n + 1] rootPoly β)).eval (rootMap α β i) := by
  have hout : SimpleRooted (rootPoly α ⊞[n + 1] rootPoly β) :=
    simpleRooted_conv_of_injective_left hα β
  have hupd : Function.update α j (α j) = α := Function.update_eq_self j α
  have hpen := conv_rootPoly_update (rootPoly β) α j
  -- the family `t ↦ r_t` has polynomial coefficients and constant degree `n + 1`
  have hcoeff : ∀ m, ContDiffAt ℝ ω
      (fun t : ℝ ↦ (rootPoly (Function.update α j t) ⊞[n + 1] rootPoly β).coeff m) (α j) := by
    intro m
    have hfun : (fun t : ℝ ↦ (rootPoly (Function.update α j t) ⊞[n + 1] rootPoly β).coeff m)
        = fun t : ℝ ↦ (pencilConst (rootPoly β) α j).coeff m -
            t * (pencilSlope (rootPoly β) α j).coeff m := by
      funext t
      rw [hpen t, coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [hfun]
    exact contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)
  have hdeg : ∀ t : ℝ, (rootPoly (Function.update α j t) ⊞[n + 1] rootPoly β).natDegree = n + 1 :=
    fun t ↦ natDegree_rootPoly_conv _ _
  have h := hasDerivAt_sortedRoots
    (P := fun t : ℝ ↦ rootPoly (Function.update α j t) ⊞[n + 1] rootPoly β) (t₀ := α j)
    (k := ω) (by simp) hcoeff hdeg (by rwa [hupd])
  rw [hupd] at h
  have hd : ∀ i : Fin (n + 1), deriv (fun t : ℝ ↦
      (rootPoly (Function.update α j t) ⊞[n + 1] rootPoly β).eval (rootMap α β i)) (α j)
      = -(pencilSlope (rootPoly β) α j).eval (rootMap α β i) := by
    intro i
    have hfun : (fun t : ℝ ↦
        (rootPoly (Function.update α j t) ⊞[n + 1] rootPoly β).eval (rootMap α β i))
        = fun t : ℝ ↦ (pencilConst (rootPoly β) α j).eval (rootMap α β i) -
            t * (pencilSlope (rootPoly β) α j).eval (rootMap α β i) := by
      funext t
      rw [hpen t, eval_sub, eval_smul, smul_eq_mul]
    rw [hfun]
    simp
  have h2 : HasDerivAt (fun t : ℝ ↦ rootMap (Function.update α j t) β)
      (fun i ↦ (pencilSlope (rootPoly β) α j).eval (rootMap α β i) /
        (derivative (rootPoly α ⊞[n + 1] rootPoly β)).eval (rootMap α β i)) (α j) := by
    have hγ : sortedRoots (n + 1) (rootPoly α ⊞[n + 1] rootPoly β) = rootMap α β := rfl
    refine h.congr_deriv (funext fun i ↦ ?_)
    rw [hγ, hd i, div_eq_inv_mul]
    ring
  exact congrFun ((hasDerivAt_rootMap_update hout j).unique h2) i

end Succ

/-! ### Paper Theorem 5.1 -/

/-- Paper Theorem 5.1: every entry of the one-sided root Jacobian is strictly positive, as soon
as `α` is simple and `β` is not constant. The entry is `W(bⱼ, aⱼ)(γᵢ)/r'(γᵢ)²` for the Wronskian
of the one-root pencil, which never vanishes. -/
theorem jacobianLeft_pos {α β : Fin n → ℝ} (hα : Function.Injective α)
    (hβ : ¬ ∃ b : ℝ, β = fun _ ↦ b) (i j : Fin n) : 0 < jacobianLeft α β i j := by
  match n, α, β, hα, hβ, i, j with
  | 0, _, _, _, _, i, _ => exact i.elim0
  | m + 1, α, β, hα, hβ, i, j =>
    have hpm : ∀ b : ℝ, rootPoly β ≠ (X - C b) ^ (m + 1) := fun b h ↦
      hβ ⟨b, (rootPoly_eq_pow_iff β b).1 h⟩
    have hinj : Function.Injective (rootMap α β) := injective_rootMap_of_injective_left hα β
    -- `r = P_γ` vanishes at `γᵢ` and its derivative does not
    have hr0 : (rootPoly α ⊞[m + 1] rootPoly β).eval (rootMap α β i) = 0 := by
      rw [← rootPoly_rootMap α β, eval_rootPoly]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    have hr' : (derivative (rootPoly α ⊞[m + 1] rootPoly β)).eval (rootMap α β i) ≠ 0 := by
      rw [← rootPoly_rootMap α β]
      exact eval_derivative_rootPoly_ne_zero hinj i
    -- `aⱼ(γᵢ) = αⱼ bⱼ(γᵢ)`, so the Wronskian at `γᵢ` is `bⱼ(γᵢ) r'(γᵢ)`
    have hA : (pencilConst (rootPoly β) α j).eval (rootMap α β i)
        = α j * (pencilSlope (rootPoly β) α j).eval (rootMap α β i) := by
      have h := congrArg (Polynomial.eval (rootMap α β i)) (conv_rootPoly_eq_pencil
        (rootPoly β) α j)
      rw [hr0, eval_sub, eval_smul, smul_eq_mul] at h
      linarith
    have hW : (Polynomial.wronskian (pencilSlope (rootPoly β) α j)
          (pencilConst (rootPoly β) α j)).eval (rootMap α β i)
        = (pencilSlope (rootPoly β) α j).eval (rootMap α β i) *
          (derivative (rootPoly α ⊞[m + 1] rootPoly β)).eval (rootMap α β i) := by
      rw [conv_rootPoly_eq_pencil (rootPoly β) α j, Polynomial.wronskian]
      simp only [derivative_sub, derivative_smul, eval_sub, eval_mul, eval_smul, smul_eq_mul, hA]
      ring
    rw [jacobianLeft_eq_div hα i j,
      show (pencilSlope (rootPoly β) α j).eval (rootMap α β i) /
          (derivative (rootPoly α ⊞[m + 1] rootPoly β)).eval (rootMap α β i)
        = (Polynomial.wronskian (pencilSlope (rootPoly β) α j)
            (pencilConst (rootPoly β) α j)).eval (rootMap α β i) /
          (derivative (rootPoly α ⊞[m + 1] rootPoly β)).eval (rootMap α β i) ^ 2 from by
        rw [hW, sq, mul_div_mul_right _ _ hr']]
    exact div_pos (eval_wronskian_pencil_pos j hα (realRooted_rootPoly β) (rootPoly_monic β)
      (natDegree_rootPoly β) hpm _) (sq_pos_iff.2 hr')

/-- Paper Theorem 5.1: the one-sided root Jacobian is doubly stochastic. -/
theorem jacobianLeft_mem_doublyStochastic {α β : Fin n → ℝ} (hα : Function.Injective α)
    (hβ : ¬ ∃ b : ℝ, β = fun _ ↦ b) : jacobianLeft α β ∈ doublyStochastic ℝ (Fin n) :=
  mem_doublyStochastic_iff_sum.2
    ⟨fun i j ↦ (jacobianLeft_pos hα hβ i j).le,
      fun i ↦ sum_row_jacobianLeft (simpleRooted_conv_of_injective_left hα β) i,
      fun j ↦ sum_col_jacobianLeft (simpleRooted_conv_of_injective_left hα β) j⟩

end FiniteFree
