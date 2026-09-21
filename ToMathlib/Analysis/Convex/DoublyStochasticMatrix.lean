module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

/-!
# Strict Jensen inequality for a doubly stochastic matrix with positive entries

Destined for `Mathlib/Analysis/Convex/DoublyStochasticMatrix.lean`; the merge would cost no new
import. `Mathlib/Analysis/Convex/Jensen.lean` is already reached from there transitively —
`DoublyStochasticMatrix → LinearAlgebra/Matrix/Stochastic → LinearAlgebra/Matrix/Permutation →
Analysis/CStarAlgebra/Matrix → … → Analysis/MeanInequalities → Analysis/Convex/Jensen` — and
not the other way round, so there is no cycle either. The explicit `Jensen` import below is
what this file needs; the destination does not need it added.

A doubly stochastic matrix `E` averages: each coordinate of `E *ᵥ x` is a convex combination of
the coordinates of `x`, with weights the corresponding row, and the columns also sum to `1`,
so the double sum `∑ᵢ ∑ⱼ Eᵢⱼ f (xⱼ)` collapses to `∑ⱼ f (xⱼ)`. Jensen's inequality therefore
gives `∑ᵢ f ((E *ᵥ x) i) ≤ ∑ᵢ f (x i)` for convex `f`, and *strictly* when `f` is strictly
convex, every entry of `E` is positive and `x` is not constant
(`sum_lt_sum_of_mem_doublyStochastic`).

This is the mechanism behind paper Theorem 5.2 and Theorem 5.3 in
`FiniteFreeCurves/Contraction/`: the one-sided Jacobian of the root map is a positive doubly
stochastic matrix, so it strictly contracts every non-constant vector in every `ℓᵖ` norm with
`p > 1`.
-/

open Finset Matrix

/-- **Strict Jensen inequality** for a doubly stochastic matrix with strictly positive entries:
for a strictly convex `f` and a non-constant `x`, averaging strictly decreases `∑ᵢ f (xᵢ)`. -/
theorem sum_lt_sum_of_mem_doublyStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Matrix ι ι ℝ} (hE : E ∈ doublyStochastic ℝ ι) (hpos : ∀ i j, 0 < E i j) {s : Set ℝ}
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f) {x : ι → ℝ} (hx : ∀ i, x i ∈ s)
    (hne : ∃ i j, x i ≠ x j) : ∑ i, f ((E *ᵥ x) i) < ∑ i, f (x i) := by
  obtain ⟨i₀, j₀, hij⟩ := hne
  have key : ∀ i : ι, f ((E *ᵥ x) i) < ∑ j, E i j * f (x j) := fun i ↦ by
    have h := hf.map_sum_lt (t := (univ : Finset ι)) (w := E i) (p := x) (fun j _ ↦ hpos i j)
      (sum_row_of_mem_doublyStochastic hE i) (fun j _ ↦ hx j)
      ⟨i₀, mem_univ _, j₀, mem_univ _, hij⟩
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using h
  calc ∑ i, f ((E *ᵥ x) i) < ∑ i, ∑ j, E i j * f (x j) :=
        sum_lt_sum_of_nonempty ⟨i₀, mem_univ i₀⟩ fun i _ ↦ key i
    _ = ∑ j, (∑ i, E i j) * f (x j) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ (sum_mul _ _ _).symm
    _ = ∑ j, f (x j) := sum_congr rfl fun j _ ↦ by
        rw [sum_col_of_mem_doublyStochastic hE j, one_mul]
