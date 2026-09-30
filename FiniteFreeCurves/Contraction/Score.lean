module

public import FiniteFreeCurves.Contraction.Jacobian
public import ToMathlib.Algebra.BigOperators.Group.Finset.Basic
public import ToMathlib.Analysis.Convex.DoublyStochasticMatrix
public import ToMathlib.Analysis.Convex.SpecificFunctions.Basic
public import ToMathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Strict score monotonicity

Paper Theorem 5.2 (book, ch. 14): for `γ = Ω(α, β)` with `α` simple and every `p > 1`,

  `‖s(γ)‖ₚ ≤ ‖s(α)‖ₚ`,  with equality if and only if `q = P_β` is a point mass.

One-sided score transport (`jacobianLeft_mulVec_score`, paper eq. (25)) writes `s(γ) = E s(α)`
for the matrix `E` of `Contraction/Jacobian.lean`, which is doubly stochastic with strictly
positive entries. The score is not constant — it sums to zero (`sum_score`) and is nonzero
(`score_ne_zero`) — so the strict Jensen inequality for the strictly convex `x ↦ |x|ᵖ`
(`sum_lt_sum_of_mem_doublyStochastic`, `strictConvexOn_abs_rpow`) gives the strict inequality.

The statements are the `p`-th powers `∑ᵢ |s(γ)ᵢ|ᵖ`, which is what the proof produces; the
paper's norms are `score_rootMap_lpNorm_lt`, one `Real.rpow_lt_rpow` away.

A point mass `q = (x - b)ⁿ` translates every root of `P_α` by `b`, so it changes the score only
by a permutation (`exists_perm_score_rootMap_const`) and every `ℓᵖ` norm is preserved: this is
the other half of the equality case, and the two are packaged as
`sum_abs_score_rootMap_rpow_eq_iff`. No hypothesis `2 ≤ n` appears, because "not a point mass"
already implies it (`Fintype.two_le_card_of_not_const`).
-/

open Polynomial Finset Matrix

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ}

/-- The score of a simple root vector in degree at least two is not constant: its coordinates
sum to zero and it is nonzero. -/
theorem exists_score_ne (hα : Function.Injective α) (hn : 2 ≤ n) :
    ∃ i j, score α i ≠ score α j :=
  Fintype.exists_ne_of_sum_eq_zero (sum_score α) (score_ne_zero hα hn)

/-- Paper Theorem 5.2, the strict half: convolution with a factor that is not a point mass
strictly decreases every `ℓᵖ` norm of the score, `p > 1`. -/
theorem sum_abs_score_rootMap_rpow_lt (hα : Function.Injective α)
    (hβ : ¬ ∃ b : ℝ, β = fun _ ↦ b) {p : ℝ} (hp : 1 < p) :
    ∑ i, |score (rootMap α β) i| ^ p < ∑ i, |score α i| ^ p := by
  rw [← jacobianLeft_mulVec_score hα β]
  exact sum_lt_sum_of_mem_doublyStochastic (jacobianLeft_mem_doublyStochastic hα hβ)
    (jacobianLeft_pos hα hβ) (strictConvexOn_abs_rpow hp) (fun _ ↦ Set.mem_univ _)
    (exists_score_ne hα (by simpa using Fintype.two_le_card_of_not_const hβ))

/-- Convolution with the point mass `(x - b)ⁿ` translates every root of `P_α` by `b`, so it
permutes the score. -/
theorem exists_perm_score_rootMap_const (α : Fin n → ℝ) (b : ℝ) :
    ∃ π : Equiv.Perm (Fin n), score (rootMap α fun _ ↦ b) = score α ∘ π := by
  obtain ⟨π, hπ⟩ := exists_comp_perm_of_rootPoly_eq
    ((rootPoly_rootMap α _).trans (conv_rootPoly_const α b))
  refine ⟨π, ?_⟩
  rw [hπ, score_comp_perm, score_add_const]

/-- Paper Theorem 5.2, the point-mass case: every `ℓᵖ` norm of the score is unchanged. -/
theorem sum_abs_score_rootMap_rpow_const (α : Fin n → ℝ) (b p : ℝ) :
    ∑ i, |score (rootMap α fun _ ↦ b) i| ^ p = ∑ i, |score α i| ^ p := by
  obtain ⟨π, hπ⟩ := exists_perm_score_rootMap_const α b
  rw [hπ]
  exact Equiv.sum_comp π fun i ↦ |score α i| ^ p

/-- Paper Theorem 5.2: convolution never increases an `ℓᵖ` norm of the score, `p > 1`. -/
theorem sum_abs_score_rootMap_rpow_le (hα : Function.Injective α) {p : ℝ} (hp : 1 < p) :
    ∑ i, |score (rootMap α β) i| ^ p ≤ ∑ i, |score α i| ^ p := by
  by_cases hβ : ∃ b : ℝ, β = fun _ ↦ b
  · obtain ⟨b, rfl⟩ := hβ
    exact (sum_abs_score_rootMap_rpow_const α b p).le
  · exact (sum_abs_score_rootMap_rpow_lt hα hβ hp).le

/-- Paper Theorem 5.2, the equality case: an `ℓᵖ` norm of the score is preserved exactly when
the fixed factor is a point mass. -/
theorem sum_abs_score_rootMap_rpow_eq_iff (hα : Function.Injective α) {p : ℝ} (hp : 1 < p) :
    ∑ i, |score (rootMap α β) i| ^ p = ∑ i, |score α i| ^ p ↔ ∃ b : ℝ, β = fun _ ↦ b := by
  refine ⟨fun h ↦ by_contra fun hβ ↦ (sum_abs_score_rootMap_rpow_lt hα hβ hp).ne h, ?_⟩
  rintro ⟨b, rfl⟩
  exact sum_abs_score_rootMap_rpow_const α b p

/-- Paper Theorem 5.2 in the paper's own normalization: `‖s(γ)‖ₚ < ‖s(α)‖ₚ`. -/
theorem score_rootMap_lpNorm_lt (hα : Function.Injective α) (hβ : ¬ ∃ b : ℝ, β = fun _ ↦ b)
    {p : ℝ} (hp : 1 < p) :
    (∑ i, |score (rootMap α β) i| ^ p) ^ (1 / p) < (∑ i, |score α i| ^ p) ^ (1 / p) :=
  Real.rpow_lt_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (sum_abs_score_rootMap_rpow_lt hα hβ hp) (one_div_pos.2 (zero_lt_one.trans hp))

end FiniteFree
