module

public import HeltonVinnikov.HermitianHarder
public import HeltonVinnikov.Irreducible
public import Mathlib.RingTheory.Adjoin.PowerBasis
public import ToMathlib.LinearAlgebra.Basis.Bilinear

@[expose] public section

/-!
# Assembly of Hanselka's theorem, Hermitian form

The Hermitian counterpart of `HeltonVinnikov/Main.lean`, and the end of the Hermitian chain: for
`f ∈ ℝ[x][t]` monic and real rooted there is a Hermitian matrix over `ℂ[x]` — one with
`Mᵀ.map conj = M`, which is what `Matrix.IsHermitian` would say if Mathlib had a `Star` instance
on `ℂ[x]` — whose characteristic polynomial is `f`. **Nothing here is conditional**: unlike the
real symmetric statement, which needs Hanselka's Theorem 4.1, the Hermitian one costs only the
ideal theory of `HeltonVinnikov/HermitianSquare.lean`.

For `f` irreducible over `K = ℝ(x)`, with `L = K[t]/(f)`, `B` the integral closure of `ℝ[x]` in
`L`, `L(i)` and `B[i]` their complexifications:

* `HeltonVinnikov/HermitianSquare.lean` writes `Δ·B[i] = I* I` with `I` a nonzero fractional
  ideal of `B[i]`, and `HeltonVinnikov/HermitianCodifferent.lean` makes the Hermitian trace form
  `h(a, b) = Tr_{L(i)|ℂ(x)}(a* b)` unimodular on `I`;
* the form is positive semidefinite at the real point `0` (`nonneg_eval_hermTraceForm`) — this is
  where real rootedness enters;
* so `HeltonVinnikov/HermitianHarder.lean` gives a `ℂ[x]`-basis of `I` orthonormal for `h`;
* in that basis the matrix of multiplication by `t̄` is Hermitian, because multiplication by a
  conjugation-fixed element of `B[i]` is self-adjoint for `h`, and its characteristic polynomial
  is `f`, because a `ℂ[x]`-basis of `I` is a `ℂ(x)`-basis of `L(i)`
  (`exists_transpose_map_charpoly_eq_of_basis`);
* `reduction_to_irreducible` removes the irreducibility.

The positivity is again the only step that is not bookkeeping, and it is the real one in
disguise. `Tr(x̄ x)` is fixed by the conjugation of `ℂ[x]`, so it is a *real* polynomial
(`exists_algebraMap_eq_hermTraceForm_self`); and writing `x = u + i v` with `u` and `v` in `L`
(`exists_eq_add_root_mul`) and applying `Tr_{ℂ(x)|ℝ(x)}` to the defining equation of the form
turns it into `Tr_{L|ℝ(x)}(u²) + Tr_{L|ℝ(x)}(v²)` — the factor `2` that the two towers
`ℝ(x) ⊆ ℂ(x) ⊆ L(i)` and `ℝ(x) ⊆ L ⊆ L(i)` each contribute cancels
(`exists_algebraMap_eq_trace_add_trace`). Each summand is nonnegative over the ordered field
`ℝ⸨x⸩` by `nonneg_toLex_trace_mul_self` (Milestone `ms:hv-laurentsplit`), so the polynomial is,
and a polynomial nonnegative in `ℝ⸨x⸩` has a nonnegative constant coefficient. No Hermitian
analogue of Sylvester's theorem is needed.

That `t̄` generates `L(i)` over `ℂ(x)` (`adjoin_complexRoot_eq_top`) is what makes the
characteristic polynomial come out right: `L = ℝ(x)[t̄]`, `i ∈ ℂ(x)` and `L(i) = L ⊕ L i`, so
`ℂ(x)[t̄] = L(i)`, and the minimal polynomial of `t̄` over `ℂ(x)` is therefore `f` itself
(`minpoly_complexRoot`).
-/

namespace HeltonVinnikov

open Polynomial Module FractionalIdeal
open scoped Matrix nonZeroDivisors LaurentSeries PowerSeries

variable {f : ℝ[X][X]} [Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]

section Complexified

variable [Fact (Irreducible (X ^ 2 + 1 : (CurveField f)[X]))]

section Positivity

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- The Hermitian trace form takes **real** values on the diagonal: `Tr(x̄ x)` is fixed by the
conjugation of `ℂ[x]`, because the form is Hermitian, and a fixed polynomial is real. -/
theorem exists_algebraMap_eq_hermTraceForm_self
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) (x : complexLattice I) :
    ∃ p : ℝ[X], algebraMap ℝ[X] ℂ[X] p = hermTraceForm h x x := by
  obtain ⟨q, hq⟩ := Polynomial.exists_map_of_conj_eq (p := hermTraceForm h x x)
    (by rw [← Polynomial.complexConj_apply]; exact complexConj_hermTraceForm h x x)
  exact ⟨q, by rw [Polynomial.algebraMap_real_complex, hq]⟩

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- **The Hermitian trace form is a sum of two real trace forms.** For `x = u + i v` with `u` and
`v` in `L`, `Tr_{L(i)|ℂ(x)}(x̄ x) = Tr_{L|ℝ(x)}(u²) + Tr_{L|ℝ(x)}(v²)`.

Applying `Tr_{ℂ(x)|ℝ(x)}` to the defining equation of the form doubles the left-hand side, since
the value is real; and it turns the right-hand side into `Tr_{L(i)|ℝ(x)}(x̄ x)`, which the other
tower computes as `Tr_{L|ℝ(x)}(Tr_{L(i)|L}(u² + v²))`, doubling it as well. So no base change of
the trace along `L ⊆ L(i)` has to be proved. -/
theorem exists_algebraMap_eq_trace_add_trace
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) (x : complexLattice I) {p : ℝ[X]}
    (hp : algebraMap ℝ[X] ℂ[X] p = hermTraceForm h x x) :
    ∃ u v : CurveField f, algebraMap ℝ[X] (RatFunc ℝ) p
      = Algebra.trace (RatFunc ℝ) (CurveField f) (u * u)
        + Algebra.trace (RatFunc ℝ) (CurveField f) (v * v) := by
  obtain ⟨u, v, hx⟩ := exists_eq_add_root_mul f (x : ComplexCurveField f)
  refine ⟨u, v, ?_⟩
  have hconj : conjField f (x : ComplexCurveField f) * (x : ComplexCurveField f)
      = algebraMap (CurveField f) (ComplexCurveField f) (u * u + v * v) := by
    rw [hx]
    simp only [map_add, map_mul, conjField_root, conjField_algebraMap_curveField]
    linear_combination (-(algebraMap (CurveField f) (ComplexCurveField f) v) ^ 2) * root_sq f
  have hkey := congrArg (Algebra.trace (RatFunc ℝ) (RatFunc ℂ))
    ((congrArg (algebraMap ℂ[X] (RatFunc ℂ)) hp).trans (algebraMap_hermTraceForm h x x))
  rw [← IsScalarTower.algebraMap_apply ℝ[X] ℂ[X] (RatFunc ℂ),
    IsScalarTower.algebraMap_apply ℝ[X] (RatFunc ℝ) (RatFunc ℂ), Algebra.trace_algebraMap,
    RatFunc.finrank_complex, Algebra.trace_trace, ← Algebra.trace_trace (S := CurveField f),
    hconj, Algebra.trace_algebraMap, finrank_complexCurveField, map_nsmul, map_add,
    nsmul_eq_mul, nsmul_eq_mul] at hkey
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 two_ne_zero) hkey

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- **Hanselka's positivity, Hermitian form**: for `I* I = Δ(B[i]|ℂ[x])`, the Hermitian trace
form on `I` is positive semidefinite at the real point `0`, which is the hypothesis of
`exists_basis_hermTraceForm_eq_ite_one`. Its values are real polynomials, each a sum of two real
trace forms, and a polynomial that is nonnegative in `ℝ⸨x⸩` has a nonnegative constant
coefficient. -/
theorem nonneg_eval_hermTraceForm (hf : f.Monic) (hr : RealRootedFamily f)
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) (x : complexLattice I) :
    0 ≤ ((hermTraceForm h x x).eval ((0 : ℝ) : ℂ)).re := by
  obtain ⟨p, hp⟩ := exists_algebraMap_eq_hermTraceForm_self h x
  obtain ⟨u, v, huv⟩ := exists_algebraMap_eq_trace_add_trace h x hp
  have hnn : 0 ≤ toLex (algebraMap ℝ[X] ℝ⸨X⸩ p) := by
    rw [← RatFunc.toLaurentSeries_algebraMap (F := ℝ) p, huv, map_add, toLex_add]
    exact add_nonneg
      (nonneg_toLex_trace_mul_self hf hr (RatFunc.toLaurentSeries_algebraMap (F := ℝ)) u)
      (nonneg_toLex_trace_mul_self hf hr (RatFunc.toLaurentSeries_algebraMap (F := ℝ)) v)
  have h0 := LaurentSeries.nonneg_coeff_zero_of_nonneg_toLex (q := ((p : ℝ[X]) : ℝ⟦X⟧)) hnn
  rw [Polynomial.coeff_coe] at h0
  rwa [← hp, Complex.ofReal_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.algebraMap_real_complex, Polynomial.coeff_map, Complex.coe_algebraMap,
    Complex.ofReal_re]

end Positivity

section Matrix

variable (f)

/-- The root `t̄` of `f`, as an element of the complexified curve field `L(i)`. -/
noncomputable abbrev complexRoot : ComplexCurveField f :=
  algebraMap (CurveField f) (ComplexCurveField f)
    (AdjoinRoot.root (f.map (algebraMap ℝ[X] (RatFunc ℝ))))

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
theorem aeval_complexRoot : Polynomial.aeval (complexRoot f) f = 0 := by
  rw [show complexRoot f = IsScalarTower.toAlgHom ℝ[X] (CurveField f) (ComplexCurveField f)
      (AdjoinRoot.root (f.map (algebraMap ℝ[X] (RatFunc ℝ)))) from rfl,
    Polynomial.aeval_algHom_apply, Polynomial.aeval_def, eval₂_algebraMap_root, map_zero]

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
/-- **`t̄` generates `L(i)` over `ℂ(x)`.** `L` is generated over `ℝ(x)` by `t̄`
(`AdjoinRoot.adjoinRoot_eq_top`), so the `ℂ(x)`-algebra it generates contains `L`; it contains
`i`, because `i` lies in `ℂ(x)`; and `L(i) = L ⊕ L i`. -/
theorem adjoin_complexRoot_eq_top : Algebra.adjoin (RatFunc ℂ) {complexRoot f} = ⊤ := by
  have hL : ∀ u : CurveField f, algebraMap (CurveField f) (ComplexCurveField f) u
      ∈ Algebra.adjoin (RatFunc ℂ) {complexRoot f} := by
    intro u
    have hu : u ∈ Algebra.adjoin (RatFunc ℝ)
        ({AdjoinRoot.root (f.map (algebraMap ℝ[X] (RatFunc ℝ)))} : Set (CurveField f)) := by
      rw [AdjoinRoot.adjoinRoot_eq_top]
      trivial
    induction hu using Algebra.adjoin_induction with
    | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact Algebra.subset_adjoin rfl
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply (RatFunc ℝ) (CurveField f) (ComplexCurveField f),
        IsScalarTower.algebraMap_apply (RatFunc ℝ) (RatFunc ℂ) (ComplexCurveField f)]
      exact Subalgebra.algebraMap_mem _ _
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  have hi : AdjoinRoot.root (X ^ 2 + 1 : (CurveField f)[X])
      ∈ Algebra.adjoin (RatFunc ℂ) {complexRoot f} := by
    rw [← complexEmbedding_I f, ← algebraMap_complexPolynomial_C,
      IsScalarTower.algebraMap_apply ℂ[X] (RatFunc ℂ) (ComplexCurveField f)]
    exact Subalgebra.algebraMap_mem _ _
  refine top_unique fun z _ ↦ ?_
  obtain ⟨u, v, rfl⟩ := exists_eq_add_root_mul f z
  exact add_mem (hL u) (mul_mem hi (hL v))

variable {f}

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
/-- The minimal polynomial of `t̄` over `ℂ(x)` is `f` itself: it divides `f`, and it has degree
`[L(i) : ℂ(x)] = deg_t f` because `t̄` generates `L(i)` over `ℂ(x)`. -/
theorem minpoly_complexRoot (hf : f.Monic) :
    minpoly (RatFunc ℂ) (complexRoot f) = f.map (algebraMap ℝ[X] (RatFunc ℂ)) := by
  have hint : IsIntegral (RatFunc ℂ) (complexRoot f) := Algebra.IsIntegral.isIntegral _
  have hdeg : (f.map (algebraMap ℝ[X] (RatFunc ℂ))).natDegree
      = (minpoly (RatFunc ℂ) (complexRoot f)).natDegree := by
    rw [hf.natDegree_map, ← PowerBasis.ofAdjoinEqTop_dim hint (adjoin_complexRoot_eq_top f),
      ← PowerBasis.finrank, finrank_complexCurveField_complex]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hf.map _)
    (minpoly.dvd (RatFunc ℂ) (complexRoot f)
      (by rw [Polynomial.aeval_map_algebraMap (A := RatFunc ℂ), aeval_complexRoot])) hdeg.le).symm

set_option synthInstance.maxHeartbeats 1000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
/-- Multiplication by `t̄` has characteristic polynomial `f` in every `ℂ(x)`-basis of `L(i)`,
because `t̄` generates and the characteristic polynomial does not depend on the basis. -/
theorem charpoly_leftMulMatrix_complexRoot (hf : f.Monic) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι (RatFunc ℂ) (ComplexCurveField f)) :
    (Algebra.leftMulMatrix b (complexRoot f)).charpoly = f.map (algebraMap ℝ[X] (RatFunc ℂ)) := by
  have hint : IsIntegral (RatFunc ℂ) (complexRoot f) := Algebra.IsIntegral.isIntegral _
  have hpb := charpoly_leftMulMatrix (R := RatFunc ℂ) (S := ComplexCurveField f)
    (PowerBasis.ofAdjoinEqTop hint (adjoin_complexRoot_eq_top f))
  rw [PowerBasis.ofAdjoinEqTop_gen, minpoly_complexRoot hf, ← Algebra.toMatrix_lmul_eq,
    LinearMap.charpoly_toMatrix] at hpb
  rw [← Algebra.toMatrix_lmul_eq, LinearMap.charpoly_toMatrix]
  exact hpb

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- **The last step of Hanselka's proof, Hermitian form**: in a `ℂ[x]`-basis of `I` orthonormal
for the Hermitian trace form, the matrix of multiplication by `t̄` is Hermitian with
characteristic polynomial `f`.

It is Hermitian because multiplication by a conjugation-fixed element of `B[i]` — an element of
`B`, `t̄` included — is self-adjoint for the form (`hermTraceForm_smul_conj_eq`), so that
conjugating its entries `h(bᵢ, t̄ bⱼ)` transposes them; and its characteristic polynomial is `f`
because `I` is a lattice in `L(i)`, so that the basis is also a basis of `L(i)` over `ℂ(x)`,
where multiplication by `t̄` has characteristic polynomial `f`
(`charpoly_leftMulMatrix_complexRoot`). -/
theorem exists_transpose_map_charpoly_eq_of_basis (hf : f.Monic)
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f)
    (b : Basis (Fin f.natDegree) ℂ[X] (complexLattice I))
    (hb : ∀ i j, hermTraceForm h (b i) (b j) = if i = j then 1 else 0) :
    ∃ M : Matrix (Fin f.natDegree) (Fin f.natDegree) ℂ[X],
      Mᵀ.map Polynomial.complexConjEnd = M ∧ M.charpoly = f.map (algebraMap ℝ[X] ℂ[X]) := by
  have hb' : ∀ i j, hermForm h (b i) (b j) = if i = j then 1 else 0 := fun i j ↦
    (hermForm_apply h (b i) (b j)).trans (hb i j)
  obtain ⟨θ, hθc, hθ⟩ : ∃ θ : ComplexNormalization f, conj f θ = θ ∧
      (θ : ComplexCurveField f) = complexRoot f :=
    ⟨algebraMap (Normalization f) (ComplexNormalization f) ⟨_, isIntegral_root hf⟩,
      conj_algebraMap f _, rfl⟩
  -- multiplication by `t̄`, a `ℂ[x]`-linear endomorphism of `I`
  obtain ⟨T, hT⟩ : ∃ T : complexLattice I →ₗ[ℂ[X]] complexLattice I, ∀ y, T y = θ • y :=
    ⟨DistribSMul.toLinearMap ℂ[X] _ θ, fun _ ↦ rfl⟩
  refine ⟨LinearMap.toMatrix b b T, ?_, ?_⟩
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.repr_eq_apply (B := hermForm h) b hb',
      LinearMap.repr_eq_apply (B := hermForm h) b hb', hT, hT, hermForm_apply, hermForm_apply,
      Polynomial.complexConjEnd_apply, complexConj_hermTraceForm,
      hermTraceForm_smul_conj_eq h hθc]
  · -- `I` is a lattice in `L(i)`, so its `ℂ[x]`-basis is a `ℂ(x)`-basis of `L(i)`
    have hloc : IsLocalizedModule ℂ[X]⁰ (complexLattice I).subtype :=
      Submodule.isLocalizedModule_subtype (by
        simpa using FractionalIdeal.span_eq_top ℂ[X] (RatFunc ℂ) (ne_zero_of_conj_mul_eq h))
    obtain ⟨bK, hbK, hbKrepr⟩ : ∃ bK : Basis (Fin f.natDegree) (RatFunc ℂ) (ComplexCurveField f),
        (∀ i, bK i = (b i : ComplexCurveField f)) ∧
        ∀ (y : complexLattice I) i,
          bK.repr (y : ComplexCurveField f) i = algebraMap ℂ[X] (RatFunc ℂ) (b.repr y i) :=
      ⟨b.ofIsLocalizedModule (RatFunc ℂ) ℂ[X]⁰ (complexLattice I).subtype,
        fun i ↦ b.ofIsLocalizedModule_apply (RatFunc ℂ) ℂ[X]⁰ _ i,
        fun y i ↦ b.ofIsLocalizedModule_repr_apply (RatFunc ℂ) ℂ[X]⁰ _ y i⟩
    have hmap : (LinearMap.toMatrix b b T).map (algebraMap ℂ[X] (RatFunc ℂ))
        = Algebra.leftMulMatrix bK (complexRoot f) := by
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.map_apply, LinearMap.toMatrix_apply, ← hbKrepr,
        Algebra.leftMulMatrix_eq_repr_mul]
      refine congrArg (fun z ↦ bK.repr z i) ?_
      rw [hbK, ← hθ, hT]
      rfl
    apply Polynomial.map_injective (algebraMap ℂ[X] (RatFunc ℂ))
      (IsFractionRing.injective ℂ[X] (RatFunc ℂ))
    rw [← Matrix.charpoly_map, hmap, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact charpoly_leftMulMatrix_complexRoot hf bK

end Matrix

end Complexified

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- **Hanselka's theorem for an irreducible `f`, Hermitian form**: the milestones of the
Hermitian chain, assembled. -/
theorem hanselka_hermitian_irreducible (hf : f.Monic) (hr : RealRootedFamily f) :
    ∃ M : Matrix (Fin f.natDegree) (Fin f.natDegree) ℂ[X],
      Mᵀ.map Polynomial.complexConjEnd = M ∧ M.charpoly = f.map (algebraMap ℝ[X] ℂ[X]) := by
  have := Fact.mk (irreducible_X_sq_add_one hf hr)
  obtain ⟨I, _, h⟩ := exists_conj_mul_eq_complexCodifferent hf hr
  obtain ⟨b, hb⟩ := exists_basis_hermTraceForm_eq_ite_one h (nonneg_eval_hermTraceForm hf hr h)
  exact exists_transpose_map_charpoly_eq_of_basis hf h b hb

/-- **Hanselka's theorem, Hermitian form** (his thesis, Konstanz 2015, §7): a monic polynomial in
`t` over `ℝ[x]` all of whose real specialisations are real rooted is the characteristic
polynomial of a Hermitian matrix over `ℂ[x]`.

This is the Hermitian analogue of `hanselka`, and it is **unconditional** by a shorter route:
the class-group divisibility that the real symmetric statement needs — Hanselka's Theorem 4.1,
the package's one `sorry` until G6 of `records/20260922_013530` — is what the Hermitian route
avoids. -/
theorem hanselka_hermitian {n : ℕ} {f : ℝ[X][X]} (hf : f.Monic) (hn : f.natDegree = n)
    (hr : RealRootedFamily f) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ[X],
      Mᵀ.map Polynomial.complexConjEnd = M ∧ M.charpoly = f.map (algebraMap ℝ[X] ℂ[X]) := by
  refine reduction_to_irreducible (P := fun n f ↦ ∃ M : Matrix (Fin n) (Fin n) ℂ[X],
    Mᵀ.map Polynomial.complexConjEnd = M ∧ M.charpoly = f.map (algebraMap ℝ[X] ℂ[X]))
    ?_ ?_ ?_ hf hn hr
  · simp only [Polynomial.map_one]
    exact Matrix.exists_transpose_map_charpoly_eq_one _
  · intro a b g h hg hh
    simp only [Polynomial.map_mul]
    exact Matrix.exists_transpose_map_charpoly_eq_mul _ hg hh
  · intro m g hg hm hgr hirr
    have := Fact.mk ((hg.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℝ)).1 hirr)
    subst hm
    exact hanselka_hermitian_irreducible hg hgr

end HeltonVinnikov
