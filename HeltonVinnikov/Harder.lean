module

public import HeltonVinnikov.Codifferent
public import Mathlib.Analysis.Real.Sqrt
public import ToMathlib.LinearAlgebra.SesquilinearForm.Harder

@[expose] public section

/-!
# Harder–Djoković for the scaled trace form

The book's Milestone `ms:hv-harder`: Hanselka's Theorem 1.2 (arXiv:1610.06634, Harder–Djoković)
applied where his proof of Theorem 1 uses it (his §5). The theorem itself — a unimodular
symmetric bilinear form on a free `k[x]`-module of finite rank has an orthogonal basis, and the
diagonal entries of any such basis are nonzero constants — is a fact about Mathlib's objects and
lives in `ToMathlib/LinearAlgebra/SesquilinearForm/Harder.lean`
(`LinearMap.BilinForm.exists_basis_iIsOrtho_isUnit`, the `σ = RingHom.id` case of the
sesquilinear `LinearMap.exists_basis_isOrthoᵢ_isUnit`), proved along Djoković's reduction
(`ToMathlib/LinearAlgebra/SesquilinearForm/{DominantDiagonal,Reduction}.lean`); the Hermitian
case of the same theorem is what `HeltonVinnikov/HermitianHarder.lean` uses.

* `exists_basis_scaledTraceForm_eq_ite_C`: for `c I² = Δ`, the free `ℝ[x]`-module `I` has a
  basis of size `deg_t f` that is orthogonal for the scaled trace form `β(a, b) = Tr(abc)`, with
  nonzero real constants on the diagonal.
* `exists_basis_scaledTraceForm_eq_ite_one`: if moreover `β` is nonnegative at one real point
  — Milestone `ms:hv-main` derives that at `0` from Sylvester's theorem (`ms:hv-sylvester`)
  when `c` is a sum of squares, in `nonneg_eval_scaledTraceForm` — those constants are positive
  and the basis can be rescaled to an orthonormal one, Hanselka's basis `𝓑`.
-/

namespace HeltonVinnikov

open Polynomial Module FractionalIdeal
open scoped nonZeroDivisors

variable {f : ℝ[X][X]} [Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]
  {I : FractionalIdeal (Normalization f)⁰ (CurveField f)} {c : CurveField f}

/-- Harder–Djoković for the scaled trace form: for `c I² = Δ`, the free `ℝ[x]`-module `I` has a
basis of size `deg_t f`, orthogonal for `β(a, b) = Tr(abc)`, with nonzero real constants on the
diagonal. -/
theorem exists_basis_scaledTraceForm_eq_ite_C (h : spanSingleton _ c * I ^ 2 = codifferent f) :
    ∃ (b : Basis (Fin f.natDegree) ℝ[X]
        ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]))
      (d : Fin f.natDegree → ℝ), (∀ i, d i ≠ 0) ∧
        ∀ i j, scaledTraceForm h (b i) (b j) = if i = j then C (d i) else 0 := by
  obtain ⟨hI, -⟩ := ne_zero_of_spanSingleton_mul_sq_eq_dual_one ℝ[X] (RatFunc ℝ) h
  obtain ⟨b, hb, hu⟩ := LinearMap.BilinForm.exists_basis_iIsOrtho_isUnit
    ⟨scaledTraceForm_comm h⟩ (bijective_scaledTraceForm h)
  choose d hd using fun i => Polynomial.isUnit_iff.1 (hu i)
  let e := finCongr (finrank_fractionalIdeal I hI)
  refine ⟨b.reindex e, fun i => d (e.symm i), fun i => (hd _).1.ne_zero, fun i j => ?_⟩
  simp only [Basis.reindex_apply]
  split_ifs with hij
  · rw [hij, (hd _).2]
  · exact LinearMap.BilinForm.iIsOrtho_def.1 hb _ _ fun h' => hij (e.symm.injective h')

/-- If the scaled trace form is nonnegative at one real point `a` (Hanselka has it at every
real point), `I` has an orthonormal `ℝ[x]`-basis for it (his basis `𝓑`, §5): the constants of
`exists_basis_scaledTraceForm_eq_ite_C` are then positive and can be divided out. -/
theorem exists_basis_scaledTraceForm_eq_ite_one (h : spanSingleton _ c * I ^ 2 = codifferent f)
    {a : ℝ} (hpos : ∀ x, 0 ≤ (scaledTraceForm h x x).eval a) :
    ∃ b : Basis (Fin f.natDegree) ℝ[X]
        ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]),
      ∀ i j, scaledTraceForm h (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨b, d, hd, hb⟩ := exists_basis_scaledTraceForm_eq_ite_C h
  have hd' : ∀ i, 0 < d i := fun i =>
    lt_of_le_of_ne (by simpa [hb i i] using hpos (b i)) (hd i).symm
  let w : Fin f.natDegree → ℝ[X]ˣ := fun i => Units.map (C : ℝ →+* ℝ[X]).toMonoidHom
    (Units.mk0 (Real.sqrt (d i))⁻¹ (inv_ne_zero (Real.sqrt_pos.2 (hd' i)).ne'))
  refine ⟨b.unitsSMul w, fun i j => ?_⟩
  rw [Basis.unitsSMul_apply, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def,
    LinearMap.map_smul₂, map_smul, hb, smul_eq_mul, smul_eq_mul]
  split_ifs with hij
  · subst hij
    have hw : ((w i : ℝ[X]ˣ) : ℝ[X]) = C (Real.sqrt (d i))⁻¹ := rfl
    rw [hw, ← C_mul, ← C_mul, ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (hd' i).le,
      inv_mul_cancel₀ (hd i), C_1]
  · simp

end HeltonVinnikov
