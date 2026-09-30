module

public import HeltonVinnikov.ClassGroup
public import HeltonVinnikov.Harder
public import HeltonVinnikov.Irreducible
public import ToMathlib.LinearAlgebra.Basis.Bilinear

@[expose] public section

/-!
# Assembly of Hanselka's theorem

The last step of Hanselka's proof of his Theorem 1 (arXiv:1610.06634, §5; book, ch. 21), which puts
the chain together. For `f ∈ ℝ[x][t]` monic, irreducible over `K = ℝ(x)` and real rooted, with
`L = K[t]/(f)`, `B` the integral closure of `ℝ[x]` in `L` and `Δ` the codifferent of `B | ℝ[x]`:

* `HeltonVinnikov/ClassGroup.lean` writes `Δ = c I²` with `c ∈ L` a sum of squares and `I` a
  nonzero fractional ideal of `B`;
* the scaled trace form `β(a, b) = Tr_{L|K}(abc)` on `I` is then positive semidefinite at the
  real point `0` (`nonneg_eval_scaledTraceForm`) — this is where real rootedness enters, through
  `nonneg_toLex_trace_mul_self` (`HeltonVinnikov/Unramified.lean`) and behind it Sylvester's
  theorem (`HeltonVinnikov/Sylvester.lean`);
* so Harder–Djoković (`HeltonVinnikov/Harder.lean`) gives an `ℝ[x]`-basis of `I` orthonormal
  for `β`;
* in that basis the matrix of multiplication by `t̄` is symmetric, because multiplication by an
  element of `B` is self-adjoint for `β`, and its characteristic polynomial is `f`, because an
  `ℝ[x]`-basis of `I` is a `K`-basis of `L` (`exists_isSymm_charpoly_eq_of_basis`);
* `HeltonVinnikov/Irreducible.lean` removes the irreducibility.

The positivity is the only step of the assembly that is not bookkeeping. Hanselka reads it off his
Corollary 3.1 at every point of the real spectrum of `ℝ[x]`, generic points included; here it is
needed at one real point only, but for every `y ∈ I`, and such a `y` lies in `L`, not in the ring
`ℝ[x][t]/(f)` to which Sylvester's theorem applies. The library argues in the ordered field `ℝ⸨x⸩`:
the trace form of `ℝ⸨x⸩[t]/(f)` is positive semidefinite there
(`AdjoinRoot.nonneg_toLex_trace_mul_self`, from Sylvester by approximation), hence so is
`Tr(c y y) = ∑ Tr((cᵢ y) (cᵢ y))` for a sum of squares `c = ∑ cᵢ²`, by induction over `IsSumSq`
(`nonneg_toLex_trace_mul_mul_self`), and a polynomial that is nonnegative in `ℝ⸨x⸩` has a
nonnegative constant coefficient. Clearing denominators and continuity would work as well: for
`d ∈ ℝ[x]` with every `d cᵢ y` in `ℝ[x][t]/(f)`, `d² Tr(c y²) = ∑ Tr((d cᵢ y)²)` is nonnegative at
every real point by Sylvester, so the polynomial `Tr(c y²)` is nonnegative off the zeros of `d`,
hence everywhere.

What is left over is Hanselka's Theorem 4.1, `IsClassGroupDivisible`: the `2`-divisibility of
the class group of the complexified curve, the one input of the chain that needs the geometry
of the curve. `hanselka_of_isClassGroupDivisible` proves Hanselka's theorem from it, and
`HeltonVinnikov/Hanselka.lean` supplies it from the divisibility of the Jacobian
(`FunctionField.isPicZeroDivisible`, proved in `ToMathlib/NumberTheory/FunctionField/`).
-/

namespace HeltonVinnikov

open Polynomial Module FractionalIdeal
open scoped nonZeroDivisors LaurentSeries PowerSeries

set_option maxHeartbeats 1000000 in
-- `ClassGroup (ComplexNormalization f)` is the class group of a nested integral closure,
-- `B[i] ⊆ L(i)` over `B ⊆ L`, which is slow to elaborate and slower to find instances for
set_option synthInstance.maxHeartbeats 1000000 in
/-- **Hanselka's Theorem 4.1** (arXiv:1610.06634) for the curves his proof of Theorem 1 meets:
the class group of `B[i]`, the coordinate ring of the complexified normalized curve, is
`2`-divisible — every class is a square. Hanselka deduces it from the surjectivity of
multiplication by `2` on the Jacobian of a smooth projective curve over `ℂ`, which Mathlib has
no vocabulary for; it is stated here as a predicate and **proved** in
`HeltonVinnikov/Hanselka.lean` (`HeltonVinnikov.classGroupDivisible`), from the divisibility of
the Jacobian built in `ToMathlib/NumberTheory/FunctionField/` (`FunctionField.isPicZeroDivisible`).
-/
def IsClassGroupDivisible : Prop :=
  ∀ (f : ℝ[X][X]) [Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]
    [Fact (Irreducible (X ^ 2 + 1 : (CurveField f)[X]))]
    (C : ClassGroup (ComplexNormalization f)), ∃ D, D ^ 2 = C

variable {f : ℝ[X][X]} [Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]

section Positivity

/-- The scaled trace form `(a, b) ↦ Tr(abc)` is positive semidefinite over `ℝ⸨x⸩` when `c` is a
sum of squares, because `Tr(c y y) = ∑ Tr((cᵢ y) (cᵢ y))` and `ℝ⸨x⸩` is an ordered field. -/
theorem nonneg_toLex_trace_mul_mul_self (hf : f.Monic) (hr : RealRootedFamily f)
    {φ : RatFunc ℝ →+* ℝ⸨X⸩}
    (hφ : ∀ p : ℝ[X], φ (algebraMap ℝ[X] (RatFunc ℝ) p) = algebraMap ℝ[X] ℝ⸨X⸩ p)
    {c : CurveField f} (hc : IsSumSq c) (y : CurveField f) :
    0 ≤ toLex (φ (Algebra.trace (RatFunc ℝ) (CurveField f) (c * y * y))) := by
  induction hc with
  | zero => simp
  | @sq_add a s _ ih =>
    rw [show (a * a + s) * y * y = (a * y) * (a * y) + s * y * y by ring, map_add, map_add,
      toLex_add]
    exact add_nonneg (nonneg_toLex_trace_mul_self hf hr hφ _) ih

/-- **Hanselka's positivity** (his §5): for `c I² = Δ` with `c` a sum of squares, the scaled
trace form on `I` is positive semidefinite at the real point `0`, which is the hypothesis of
Harder–Djoković (`HeltonVinnikov/Harder.lean`). Its values are polynomials, and a polynomial that is
nonnegative in `ℝ⸨x⸩` has a nonnegative constant coefficient. -/
theorem nonneg_eval_scaledTraceForm (hf : f.Monic) (hr : RealRootedFamily f)
    {c : CurveField f} (hc : IsSumSq c)
    {I : FractionalIdeal (Normalization f)⁰ (CurveField f)}
    (h : spanSingleton _ c * I ^ 2 = codifferent f)
    (x : (I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]) :
    0 ≤ (scaledTraceForm h x x).eval 0 := by
  have hmain := nonneg_toLex_trace_mul_mul_self hf hr
    (RatFunc.toLaurentSeries_algebraMap (F := ℝ)) hc (x : CurveField f)
  rw [← algebraMap_scaledTraceForm_apply h x x, RatFunc.toLaurentSeries_algebraMap] at hmain
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  have hnn := LaurentSeries.nonneg_coeff_zero_of_nonneg_toLex
    (q := ((scaledTraceForm h x x : ℝ[X]) : ℝ⟦X⟧)) hmain
  rwa [Polynomial.coeff_coe] at hnn

end Positivity

section Matrix

/-- Multiplication by `t̄` has characteristic polynomial `f` in every `ℝ(x)`-basis of `L`,
because `L = ℝ(x)[t]/(f)` and the characteristic polynomial does not depend on the basis. -/
theorem charpoly_leftMulMatrix_root (hf : f.Monic) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι (RatFunc ℝ) (CurveField f)) :
    (Algebra.leftMulMatrix b (AdjoinRoot.root (f.map (algebraMap ℝ[X] (RatFunc ℝ))))).charpoly
      = f.map (algebraMap ℝ[X] (RatFunc ℝ)) := by
  have hG : (f.map (algebraMap ℝ[X] (RatFunc ℝ))).Monic := hf.map _
  have hmin : minpoly (RatFunc ℝ) (AdjoinRoot.root (f.map (algebraMap ℝ[X] (RatFunc ℝ))))
      = f.map (algebraMap ℝ[X] (RatFunc ℝ)) := by
    rw [AdjoinRoot.minpoly_root hG.ne_zero, hG.leadingCoeff, inv_one, map_one, mul_one]
  have hpb := charpoly_leftMulMatrix (R := RatFunc ℝ) (S := CurveField f)
    (AdjoinRoot.powerBasis hG.ne_zero)
  rw [AdjoinRoot.powerBasis_gen, hmin, ← Algebra.toMatrix_lmul_eq,
    LinearMap.charpoly_toMatrix] at hpb
  rw [← Algebra.toMatrix_lmul_eq, LinearMap.charpoly_toMatrix]
  exact hpb

/-- **The last step of Hanselka's proof** (his §5): in an `ℝ[x]`-basis of `I` orthonormal for the
scaled trace form, the matrix of multiplication by `t̄` is symmetric with characteristic
polynomial `f`.

It is symmetric because multiplication by an element of `B` is self-adjoint for the form
(`scaledTraceForm_smul_left`), so that its entries `β(t̄ bⱼ, bᵢ)` are symmetric in `i` and `j`;
and its characteristic polynomial is `f` because `I` is a lattice in `L`, so that the basis is
also a basis of `L` over `ℝ(x)`, where multiplication by `t̄` has characteristic polynomial
`f` (`charpoly_leftMulMatrix_root`). -/
theorem exists_isSymm_charpoly_eq_of_basis (hf : f.Monic) {c : CurveField f}
    {I : FractionalIdeal (Normalization f)⁰ (CurveField f)} (hI : I ≠ 0)
    (h : spanSingleton _ c * I ^ 2 = codifferent f)
    (b : Basis (Fin f.natDegree) ℝ[X]
      ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]))
    (hb : ∀ i j, scaledTraceForm h (b i) (b j) = if i = j then 1 else 0) :
    ∃ M : Matrix (Fin f.natDegree) (Fin f.natDegree) ℝ[X], M.IsSymm ∧ M.charpoly = f := by
  obtain ⟨θ, hθ⟩ : ∃ θ : Normalization f,
      (θ : CurveField f) = AdjoinRoot.root (f.map (algebraMap ℝ[X] (RatFunc ℝ))) :=
    ⟨⟨_, isIntegral_root hf⟩, rfl⟩
  -- multiplication by `t̄`, an `ℝ[x]`-linear endomorphism of `I`
  obtain ⟨T, hT⟩ : ∃ T : ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X])
      →ₗ[ℝ[X]] ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]),
      ∀ x, T x = θ • x :=
    ⟨DistribSMul.toLinearMap ℝ[X] _ θ, fun _ ↦ rfl⟩
  refine ⟨LinearMap.toMatrix b b T, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
      LinearMap.BilinForm.repr_eq_apply b hb, LinearMap.BilinForm.repr_eq_apply b hb, hT, hT,
      scaledTraceForm_smul_left, scaledTraceForm_comm]
  · -- `I` is a lattice in `L`, so its `ℝ[x]`-basis is an `ℝ(x)`-basis of `L`
    have hloc : IsLocalizedModule ℝ[X]⁰
        ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]).subtype :=
      Submodule.isLocalizedModule_subtype (by
        simpa using FractionalIdeal.span_eq_top ℝ[X] (RatFunc ℝ) hI)
    obtain ⟨bK, hbK, hbKrepr⟩ : ∃ bK : Basis (Fin f.natDegree) (RatFunc ℝ) (CurveField f),
        (∀ i, bK i = (b i : CurveField f)) ∧
        ∀ (x : (I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]) i,
          bK.repr (x : CurveField f) i = algebraMap ℝ[X] (RatFunc ℝ) (b.repr x i) :=
      ⟨b.ofIsLocalizedModule (RatFunc ℝ) ℝ[X]⁰
          ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]).subtype,
        fun i ↦ b.ofIsLocalizedModule_apply (RatFunc ℝ) ℝ[X]⁰ _ i,
        fun x i ↦ b.ofIsLocalizedModule_repr_apply (RatFunc ℝ) ℝ[X]⁰ _ x i⟩
    have hmap : (LinearMap.toMatrix b b T).map (algebraMap ℝ[X] (RatFunc ℝ))
        = Algebra.leftMulMatrix bK (AdjoinRoot.root (f.map (algebraMap ℝ[X] (RatFunc ℝ)))) := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.map_apply, LinearMap.toMatrix_apply, ← hbKrepr,
        Algebra.leftMulMatrix_eq_repr_mul]
      refine congrArg (fun z ↦ bK.repr z i) ?_
      rw [hbK, ← hθ, hT]
      rfl
    apply Polynomial.map_injective (algebraMap ℝ[X] (RatFunc ℝ))
      (IsFractionRing.injective ℝ[X] (RatFunc ℝ))
    rw [← Matrix.charpoly_map, hmap]
    exact charpoly_leftMulMatrix_root hf bK

end Matrix

/-- **Hanselka's theorem for an irreducible `f`**, from the divisibility of the class group of
the complexified curve: the steps of the chain, assembled. -/
theorem hanselka_irreducible (hdiv : IsClassGroupDivisible) (hf : f.Monic)
    (hr : RealRootedFamily f) :
    ∃ M : Matrix (Fin f.natDegree) (Fin f.natDegree) ℝ[X], M.IsSymm ∧ M.charpoly = f := by
  have := Fact.mk (irreducible_X_sq_add_one hf hr)
  obtain ⟨c, I, hc, hI, h⟩ := exists_spanSingleton_mul_sq_eq_codifferent hf hr (hdiv f)
  obtain ⟨b, hb⟩ := exists_basis_scaledTraceForm_eq_ite_one h
    (nonneg_eval_scaledTraceForm hf hr hc h)
  exact exists_isSymm_charpoly_eq_of_basis hf hI h b hb

/-- **Hanselka's theorem** (arXiv:1610.06634, Theorem 1) from his Theorem 4.1: a monic
polynomial in `t` over `ℝ[x]` all of whose real specialisations are real rooted is the
characteristic polynomial of a symmetric matrix over `ℝ[x]`.

This is the statement of `HeltonVinnikov/Hanselka.lean`, which supplies the hypothesis. -/
theorem hanselka_of_isClassGroupDivisible (hdiv : IsClassGroupDivisible) {n : ℕ} {f : ℝ[X][X]}
    (hf : f.Monic) (hn : f.natDegree = n) (hr : RealRootedFamily f) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ[X], M.IsSymm ∧ M.charpoly = f := by
  refine hanselka_of_irreducible_ratFunc (fun hf hn hr hirr ↦ ?_) hf hn hr
  have := Fact.mk hirr
  subst hn
  exact hanselka_irreducible hdiv hf hr

end HeltonVinnikov
