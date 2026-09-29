module

public import HeltonVinnikov.HermitianDegree
public import HeltonVinnikov.HermitianMain
public import HeltonVinnikov.Reduction

@[expose] public section

/-!
# The Hermitian Helton–Vinnikov theorem

The second interface statement of the Helton–Vinnikov subproject, and the one that is
**unconditional**: a ternary form of degree `n`, monic in `x` and hyperbolic in the
`x`-direction, is `det (xI - yA - tB)` for *Hermitian* `A`, `B` over `ℂ`. It is proved here from
`HeltonVinnikov.hanselka_hermitian` (`HeltonVinnikov/HermitianMain.lean`, milestone H5), which
rests on nothing — `#print axioms` gives `[propext, Classical.choice, Quot.sound]` — so neither
does this.

The theorem is older and independently known (Dubrovin 1985; Vinnikov 1993; Plaumann–Vinzant
2013; Grinshpan–Kaliuzhnyi-Verbovetskyi–Vinnikov–Woerdeman 2016); Hanselka sketches the
Hermitian variant in §7 of his thesis. It is *not* the Helton–Vinnikov theorem
(`FiniteFree.heltonVinnikov`, `HeltonVinnikov/Statement.lean`), whose conclusion is a real
**symmetric** pencil and which rests on Hanselka's Theorem 4.1 — the package's single `sorry`
until G6 of `records/20260922_013530` proved it. The two statements therefore coexist: the
subproject rule forbids a second copy of the interface statement, and this is a different
theorem with its own proof, not a copy.

What it buys is the defect identity of paper Theorem 1.1: every step of
`FiniteFreeCurves/Curve/Defect.lean` below `defect_eq_offDiagEnergy` works for a Hermitian
pencil in a unitary eigenbasis, so `defect_nonneg` and `defect_eq_zero_iff` — and with them
Corollary 3.2, Corollary 1.3, all of the equality chapter and the four `optimalDirection`
theorems of the geometry chapter — become unconditional.

## The proof

The three steps are those of `FiniteFree.heltonVinnikov`, with the Hermitian half of each:

1. `exists_bivariate` (`Reduction.lean`) dehomogenises at `t = 1` — this step is about the form
   alone and is shared verbatim;
2. `hanselka_hermitian` produces a Hermitian `M` over `ℂ[x]` with
   `M.charpoly = f.map (algebraMap ℝ[X] ℂ[X])`, and `natDegree_le_one_of_transpose_map`
   (`HermitianDegree.lean`) says that the degree bounds on the two top coefficients force the
   entries of `M` to be linear, whence `M = A.map C + X • B.map C` with `A`, `B` Hermitian
   (`Matrix.exists_transpose_map_map_C_add_X_smul`, in `ToMathlib`);
3. `representsOver_of_forall_charpoly` (`Reduction.lean`) rehomogenises. It is stated over any
   `ℝ`-algebra that is a domain, so the same lemma serves both chains.

"Hermitian over `ℂ[x]`" is `Mᵀ.map Polynomial.complexConjEnd = M` — Mathlib has no `Star`
instance on `Polynomial` — while over `ℂ` it is Mathlib's `Matrix.IsHermitian`; the bridge is
`Polynomial.complexConjEnd_eq_mapRingHom`.
-/

open Polynomial
open scoped Matrix

namespace FiniteFree

/-- **The Hermitian Helton–Vinnikov theorem**: a ternary form of degree `n`, monic in `x` and
hyperbolic in the `x`-direction, is `det (xI - yA - tB)` for Hermitian `A`, `B` over `ℂ`.
Unlike `FiniteFree.heltonVinnikov`, whose matrices are real symmetric, this is unconditional. -/
theorem heltonVinnikovHermitian {n : ℕ} {h : ℝ → ℝ → ℝ[X]} (hform : IsMonicTernaryForm n h)
    (hhyp : ∀ y t, RealRooted (h y t)) :
    ∃ A B : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧ B.IsHermitian ∧
      RepresentsOver ℂ A B h := by
  obtain ⟨f, hfm, hfn, hfdeg, hfmap⟩ := HeltonVinnikov.exists_bivariate hform
  have hfr : HeltonVinnikov.RealRootedFamily f := fun a ↦ by rw [hfmap a]; exact hhyp a 1
  obtain ⟨M, hMherm, hMchar⟩ := HeltonVinnikov.hanselka_hermitian hfm hfn hfr
  have hdeg : ∀ k, (M.charpoly.coeff k).natDegree = (f.coeff k).natDegree := fun k ↦ by
    rw [hMchar, Polynomial.coeff_map, Polynomial.algebraMap_real_complex]
    exact Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective _
  have h₁ : (M.charpoly.coeff (n - 1)).natDegree ≤ 1 := by
    rw [hdeg]; exact (hfdeg (n - 1)).trans (by lia)
  have h₂ : (M.charpoly.coeff (n - 2)).natDegree ≤ 2 := by
    rw [hdeg]; exact (hfdeg (n - 2)).trans (by lia)
  obtain ⟨A, B, hA, hB, hM⟩ := Matrix.exists_transpose_map_map_C_add_X_smul (starRingEnd ℂ)
    (by rwa [← Polynomial.complexConjEnd_eq_mapRingHom])
    (HeltonVinnikov.natDegree_le_one_of_transpose_map hMherm h₁ h₂)
  -- `Matrix.conjTranspose` *is* `Mᵀ.map star`, and `starRingEnd ℂ` is `star`, so `hA` and `hB`
  -- are already the two `IsHermitian` proofs: no bridge lemma is needed.
  refine ⟨B, A, hB, hA, HeltonVinnikov.representsOver_of_forall_charpoly hform fun y ↦ ?_⟩
  have hcomp : (Polynomial.evalRingHom (algebraMap ℝ ℂ y)).comp (algebraMap ℝ[X] ℂ[X])
      = (algebraMap ℝ ℂ).comp (Polynomial.evalRingHom y) := by
    refine RingHom.ext fun p ↦ ?_
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom,
      Polynomial.algebraMap_real_complex]
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hspec : M.map (Polynomial.evalRingHom (algebraMap ℝ ℂ y)) = A + y • B := by
    rw [hM, ← algebraMap_smul ℂ y B]
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, smul_eq_mul]
  rw [add_comm, ← hspec, Matrix.charpoly_map, hMchar, Polynomial.map_map, hcomp,
    ← Polynomial.map_map, hfmap y]

end FiniteFree
