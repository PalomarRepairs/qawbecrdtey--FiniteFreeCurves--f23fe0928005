module

public import Mathlib.RingTheory.Trace.Basic
public import ToMathlib.FieldTheory.Extension
public import ToMathlib.LinearAlgebra.BilinearForm.Properties
public import ToMathlib.RingTheory.AdjoinRoot

@[expose] public section

/-!
# The trace of `R[X]/(f)` as a sum over the roots of `f`

Destined for `Mathlib/RingTheory/Trace/Basic.lean`, next to `PowerBasis.trace_gen_eq_sum_roots`,
of which the middle lemmas are the generalisation from the generator `root f` to an arbitrary
element `mk f g`. The merge costs three imports, `AdjoinRoot.equivProdOfIsCoprime`
(`ToMathlib/RingTheory/AdjoinRoot.lean`), `LinearMap.BilinForm.Nondegenerate.compLeft`
(`ToMathlib/LinearAlgebra/BilinearForm/Properties.lean`) and
`AlgHom.bijective_comp_of_splits` (`ToMathlib/FieldTheory/Extension.lean`, whose destination
`Mathlib/FieldTheory/Extension.lean` Mathlib's trace file already imports).

* `AdjoinRoot.trace_mk_eq_sum_coeff`: the trace of multiplication by `g` on `R[X]/(f)`, read
  off the power basis: `∑ j < deg f, coeff j ((g * X ^ j) %ₘ f)`, over any commutative ring.
* `AdjoinRoot.map_trace_mk`: the trace commutes with base change along a ring homomorphism
  `R →+* S`, because the formula above does (`Polynomial.map_modByMonic`).
* `AdjoinRoot.trace_mk_X_sub_C_pow`: on `R[X]/((X - a)^m)` the trace of `g` is `m • g(a)`,
  because `g - g(a)` is a multiple of the nilpotent `X - a` and the trace of a nilpotent element
  of a reduced ring is zero.
* `AdjoinRoot.trace_mk_eq_sum_roots`: for `f` monic and split over a field `K`,
  `trace (mk f g) = ∑_{z ∈ f.roots} g(z)`, the sum taken with multiplicity. By induction on the
  degree, splitting off the full multiplicity of one root with the Chinese remainder theorem.
* `AdjoinRoot.algebraMap_trace_mk_eq_sum_aroots`: the same after base change to a field `F` over
  which `f` splits, in the form of `PowerBasis.trace_gen_eq_sum_roots`.
* `Algebra.trace_eq_sum_algHom`: the trace of a finite separable extension is the sum over the
  `K`-embeddings into any field `F` in which all the minimal polynomials split, not only into an
  algebraically closed one (`trace_eq_sum_embeddings`).
* `Algebra.traceForm_compLeft_mulLeft_nondegenerate`: the scaled trace form `(x, y) ↦ Tr(xyc)`
  of a finite separable extension is nondegenerate for `c ≠ 0` (next to
  `traceForm_nondegenerate`).
-/

open Polynomial

namespace AdjoinRoot

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The trace of multiplication by `g` on `R[X]/(f)`, read off the power basis
`1, X, …, X ^ (deg f - 1)`. -/
theorem trace_mk_eq_sum_coeff {f : R[X]} (hf : f.Monic) (g : R[X]) :
    Algebra.trace R (AdjoinRoot f) (mk f g) =
      ∑ j ∈ Finset.range f.natDegree, ((g * X ^ j) %ₘ f).coeff j := by
  rw [Algebra.trace_eq_matrix_trace (powerBasis' hf).basis, Matrix.trace,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.basis_eq_pow,
    powerBasis'_gen, ← mk_X, ← map_pow, ← map_mul]
  exact modByMonicHom_mk hf _ ▸ powerBasisAux'_repr_apply_to_fun hf _ _

/-- The trace of `R[X]/(f)` commutes with base change along a ring homomorphism. -/
theorem map_trace_mk (φ : R →+* S) {f : R[X]} (hf : f.Monic) (g : R[X]) :
    φ (Algebra.trace R (AdjoinRoot f) (mk f g)) =
      Algebra.trace S (AdjoinRoot (f.map φ)) (mk (f.map φ) (g.map φ)) := by
  nontriviality S
  rw [trace_mk_eq_sum_coeff hf, trace_mk_eq_sum_coeff (hf.map φ), hf.natDegree_map φ, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← coeff_map, map_modByMonic _ hf, Polynomial.map_mul, Polynomial.map_pow, map_X]

/-- On `R[X]/((X - a) ^ m)` the trace of `g` is `m • g(a)`, for `R` reduced. -/
theorem trace_mk_X_sub_C_pow [IsReduced R] (a : R) (m : ℕ) (g : R[X]) :
    Algebra.trace R (AdjoinRoot ((X - C a) ^ m)) (mk _ g) = m • g.eval a := by
  nontriviality R
  have hm : ((X - C a) ^ m).Monic := (monic_X_sub_C a).pow m
  have := hm.free_adjoinRoot
  obtain ⟨h, hh⟩ := X_sub_C_dvd_sub_C_eval (a := a) (p := g)
  have hg : g = C (g.eval a) + (X - C a) * h := by rw [← hh]; ring
  have hnil : IsNilpotent (mk ((X - C a) ^ m) (X - C a) * mk _ h) :=
    (Commute.all _ _).isNilpotent_mul_right ⟨m, by rw [← map_pow, mk_self]⟩
  have hC : mk ((X - C a) ^ m) (C (g.eval a)) = algebraMap R _ (g.eval a) := rfl
  rw [hg, map_add, map_mul, LinearMap.map_add, hC, Algebra.trace_algebraMap,
    IsNilpotent.eq_zero (Algebra.isNilpotent_trace_of_isNilpotent hnil), add_zero,
    (powerBasis' hm).finrank, powerBasis'_dim, (monic_X_sub_C a).natDegree_pow,
    natDegree_X_sub_C, mul_one, eval_add, eval_mul, eval_C, eval_sub, eval_X, eval_C, sub_self,
    zero_mul, add_zero]

/-- For `f` monic and split over a field, the trace of `g` on `K[X]/(f)` is the sum of the
values of `g` at the roots of `f`, counted with multiplicity. -/
theorem trace_mk_eq_sum_roots {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) (hs : f.Splits)
    (g : K[X]) :
    Algebra.trace K (AdjoinRoot f) (mk f g) = (f.roots.map fun z ↦ g.eval z).sum := by
  suffices ∀ n, ∀ f : K[X], f.Monic → f.Splits → f.natDegree = n → ∀ g : K[X],
      Algebra.trace K (AdjoinRoot f) (mk f g) = (f.roots.map fun z ↦ g.eval z).sum from
    this _ f hf hs rfl g
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf hs hn g
  by_cases h0 : n = 0
  · subst h0
    obtain rfl := hf.natDegree_eq_zero.1 hn
    rw [trace_mk_eq_sum_coeff hf, natDegree_one, Finset.range_zero, Finset.sum_empty, roots_one]
    rfl
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (by
    rw [splits_iff_card_roots.1 hs, hn]; exact Nat.pos_of_ne_zero h0)
  obtain ⟨q, hfq, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf.ne_zero z
  have hmpos : 0 < f.rootMultiplicity z :=
    (rootMultiplicity_pos hf.ne_zero).2 (isRoot_of_mem_roots hz)
  generalize f.rootMultiplicity z = m at hfq hmpos
  subst hfq
  have hXm : ((X - C z) ^ m).Monic := (monic_X_sub_C z).pow m
  have hq : q.Monic := hXm.of_mul_monic_left hf
  have hqs : q.Splits := hs.of_dvd hf.ne_zero (dvd_mul_left q _)
  have hcop : IsCoprime ((X - C z) ^ m) q :=
    ((irreducible_X_sub_C z).coprime_iff_not_dvd.2 hndvd).pow_left
  have hqn : q.natDegree < n := by
    rw [← hn, hXm.natDegree_mul hq, (monic_X_sub_C z).natDegree_pow, natDegree_X_sub_C]
    lia
  have := hXm.free_adjoinRoot
  have := hXm.finite_adjoinRoot
  have := hq.free_adjoinRoot
  have := hq.finite_adjoinRoot
  rw [← Algebra.trace_eq_of_algEquiv (equivProdOfIsCoprime hcop), equivProdOfIsCoprime_mk,
    Algebra.trace_prod_apply, trace_mk_X_sub_C_pow, ih _ hqn q hq hqs rfl g,
    roots_mul hf.ne_zero, roots_pow, roots_X_sub_C, Multiset.map_add, Multiset.sum_add,
    Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton, Multiset.sum_singleton]

/-- For `f` monic over a field `K` and split over an extension `F`, the trace of `g` on
`K[X]/(f)` is the sum of the values of `g` at the roots of `f` in `F`, counted with
multiplicity. The case `g = X` is `PowerBasis.trace_gen_eq_sum_roots`. -/
theorem algebraMap_trace_mk_eq_sum_aroots {K F : Type*} [Field K] [Field F] [Algebra K F]
    {f : K[X]} (hf : f.Monic) (hs : (f.map (algebraMap K F)).Splits) (g : K[X]) :
    algebraMap K F (Algebra.trace K (AdjoinRoot f) (mk f g)) =
      ((f.aroots F).map fun z ↦ aeval z g).sum := by
  rw [map_trace_mk _ hf, trace_mk_eq_sum_roots (hf.map _) hs, aroots_def]
  simp_rw [eval_map, aeval_def]

end AdjoinRoot

/-- The trace of a finite separable extension `L | K` is the sum of the `K`-embeddings of `L`
into any field `F` over which every minimal polynomial splits. Mathlib's
`trace_eq_sum_embeddings` is the case of an algebraically closed `F`. -/
theorem Algebra.trace_eq_sum_algHom {K L F : Type*} [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra K F] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (hsplit : ∀ x : L, ((minpoly K x).map (algebraMap K F)).Splits) (x : L) :
    algebraMap K F (Algebra.trace K L x) = ∑ σ : L →ₐ[K] F, σ x := by
  classical
  set ψ : F →ₐ[K] AlgebraicClosure F := IsScalarTower.toAlgHom K F (AlgebraicClosure F) with hψ
  have hψinj : Function.Injective ψ := (algebraMap F (AlgebraicClosure F)).injective
  have hsum := trace_eq_sum_embeddings (K := K) (L := L) (AlgebraicClosure F) (x := x)
  rw [← Fintype.sum_bijective _ (AlgHom.bijective_comp_of_splits hsplit)
    (fun σ : L →ₐ[K] F ↦ ψ (σ x)) (fun τ ↦ τ x) (fun _ ↦ rfl), ← map_sum,
    IsScalarTower.algebraMap_apply K F (AlgebraicClosure F)] at hsum
  exact hψinj hsum

/-- The scaled trace form `(x, y) ↦ Tr(x * y * c)` of a finite separable extension is
nondegenerate for `c ≠ 0`. -/
theorem Algebra.traceForm_compLeft_mulLeft_nondegenerate (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] {c : L} (hc : c ≠ 0) :
    ((Algebra.traceForm K L).compLeft (LinearMap.mulLeft K c)).Nondegenerate :=
  (traceForm_nondegenerate K L).compLeft
    (LinearEquiv.ofLinearMap (f := LinearMap.mulLeft K c) (g := LinearMap.mulLeft K c⁻¹)
      (by ext; simp [hc]) (by ext; simp [hc]))
