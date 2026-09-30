module

public import HeltonVinnikov.HermitianCodifferent
public import Mathlib.Analysis.Real.Sqrt
public import ToMathlib.LinearAlgebra.SesquilinearForm.Harder

@[expose] public section

/-!
# Hermitian Harder–Djoković for the Hermitian trace form

The Hermitian counterpart of `HeltonVinnikov/Harder.lean`. `HermitianCodifferent.lean` shows that
for `I* I = Δ(B[i]|ℂ[x])` the Hermitian trace form `h(a, b) = Tr_{L(i)|ℂ(x)}(a* b)` is unimodular
on `I`; Djoković's theorem then diagonalizes it. The theorem itself — a unimodular sesquilinear
form on a free `k[x]`-module of finite rank, symmetric for a degree-preserving involution of
`k[x]`, has an orthogonal basis with unit diagonal — is a fact about Mathlib's objects and lives
in `ToMathlib/LinearAlgebra/SesquilinearForm/Harder.lean`
(`LinearMap.exists_basis_isOrthoᵢ_isUnit`); it is the same theorem the real chain
(`HeltonVinnikov/Harder.lean`) uses, with `σ = RingHom.id` there and coefficientwise conjugation of
`ℂ[x]` here.

* `hermForm`: the Hermitian trace form bundled as `I →ₛₗ[conj] I →ₗ[ℂ[x]] ℂ[x]`, the shape
  Mathlib's `LinearMap.IsSymm` — which reads `σ (B x y) = B y x`, i.e. *Hermitian* — asks for.
  `hermTraceForm_add_left` is the one law of the form that `HermitianCodifferent.lean` left
  unstated.
* `exists_basis_hermTraceForm_eq_ite_C`: `I` has a `ℂ[x]`-basis of size `deg_t f`, orthogonal for
  the form, with nonzero **real** constants on the diagonal — real because a diagonal entry is
  fixed by the conjugation.
* `exists_basis_hermTraceForm_eq_ite_sign`: rescaling by `|d|^{-1/2}` turns that diagonal into
  `±1`, because `σ(u) u = |u|²` runs over all of `ℝ_{>0}` as `u` runs over the units `ℂ*` of
  `ℂ[x]`, so only the sign of a diagonal entry is an invariant. This is the *pseudo-Euclidean*
  normal form, Djoković's own statement. (Over a general base the symmetric analogue would pin
  the diagonal only up to a square class; over `ℝ[x]` that class is again the sign, which is why
  `HeltonVinnikov/Harder.lean` rescales by `(√d)^{-1}` in exactly the same way.)
* `exists_basis_hermTraceForm_eq_ite_one`: if the form is nonnegative at one real point, every
  sign is `+1` and `I` has an orthonormal `ℂ[x]`-basis — the Hermitian analogue of Hanselka's
  basis `𝓑`, and the input of the Hermitian assembly.

Nothing here is conditional. As in `HermitianCodifferent.lean`, instance search through the
nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` is slow, so each declaration raises the
heartbeat limits and `I` is a binder rather than a section variable.
-/

namespace HeltonVinnikov

open Polynomial Module FractionalIdeal
open scoped nonZeroDivisors

variable {f : ℝ[X][X]} [Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]
  [Fact (Irreducible (X ^ 2 + 1 : (CurveField f)[X]))]

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- The Hermitian trace form is additive in its first argument. -/
theorem hermTraceForm_add_left
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) (a a' b : complexLattice I) :
    hermTraceForm h (a + a') b = hermTraceForm h a b + hermTraceForm h a' b := by
  refine IsFractionRing.injective ℂ[X] (RatFunc ℂ) ?_
  rw [map_add, algebraMap_hermTraceForm, algebraMap_hermTraceForm, algebraMap_hermTraceForm,
    show ((a + a' : complexLattice I) : ComplexCurveField f)
      = (a : ComplexCurveField f) + (a' : ComplexCurveField f) from rfl,
    map_add, add_mul, map_add]

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- **The Hermitian trace form as a sesquilinear form.** Conjugate-linear in the first argument,
`ℂ[x]`-linear in the second: `I →ₛₗ[conj] I →ₗ[ℂ[x]] ℂ[x]`. -/
noncomputable def hermForm
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) :
    complexLattice I →ₛₗ[Polynomial.complexConjEnd] complexLattice I →ₗ[ℂ[X]] ℂ[X] where
  toFun := hermTraceFormToDual h
  map_add' a a' := LinearMap.ext fun b ↦ hermTraceForm_add_left h a a' b
  map_smul' c a := LinearMap.ext fun b ↦ hermTraceForm_smul_left h c a b

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
theorem hermForm_apply
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) (a b : complexLattice I) :
    hermForm h a b = hermTraceForm h a b := rfl

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- The form is Hermitian, in Mathlib's sense `σ (B x y) = B y x`. -/
theorem isSymm_hermForm
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) : (hermForm h).IsSymm :=
  ⟨fun a b ↦ complexConj_hermTraceForm h a b⟩

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- The form is unimodular on `I` (Hermitian Bender's lemma, `bijective_hermTraceFormToDual`). -/
theorem bijective_hermForm
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) : Function.Bijective (hermForm h) :=
  bijective_hermTraceFormToDual h

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- **Hermitian Harder–Djoković for the Hermitian trace form.** For `I* I = Δ(B[i]|ℂ[x])`, the
free `ℂ[x]`-module `I` has a basis of size `deg_t f`, orthogonal for `h(a, b) = Tr(a* b)`, with
nonzero real constants on the diagonal. -/
theorem exists_basis_hermTraceForm_eq_ite_C
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) :
    ∃ (b : Basis (Fin f.natDegree) ℂ[X] (complexLattice I)) (d : Fin f.natDegree → ℝ),
      (∀ i, d i ≠ 0) ∧
        ∀ i j, hermTraceForm h (b i) (b j) = if i = j then C ((d i : ℂ)) else 0 := by
  obtain ⟨b, hb, hu⟩ := LinearMap.exists_basis_isOrthoᵢ_isUnit (isSymm_hermForm h)
    (bijective_hermForm h) fun p ↦ Polynomial.degree_complexConj p
  choose z hz using fun i ↦ Polynomial.isUnit_iff.1 (hu i)
  have hconj : ∀ i, (starRingEnd ℂ) (z i) = z i := fun i ↦ by
    refine Polynomial.C_injective ?_
    rw [← Polynomial.map_C (f := (starRingEnd ℂ)), ← Polynomial.complexConj_apply, (hz i).2]
    exact complexConj_hermTraceForm h (b i) (b i)
  have hre : ∀ i, ((z i).re : ℂ) = z i := fun i ↦ Complex.conj_eq_iff_re.1 (hconj i)
  let e := finCongr (finrank_complexLattice (ne_zero_of_conj_mul_eq h))
  refine ⟨b.reindex e, fun i ↦ (z (e.symm i)).re, fun i ↦ ?_, fun i j ↦ ?_⟩
  · intro h0
    exact (hz (e.symm i)).1.ne_zero
      (by rw [← hre (e.symm i), show (z (e.symm i)).re = 0 from h0, Complex.ofReal_zero])
  · simp only [Basis.reindex_apply]
    split_ifs with hij
    · rw [hij, hre (e.symm j)]
      exact ((hz (e.symm j)).2).symm
    · exact LinearMap.isOrthoᵢ_def.1 hb _ _ fun h' ↦ hij (e.symm.injective h')

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- Rescaling an orthogonal basis by nonzero real constants multiplies the diagonal by their
squares — `conj (C r) * C r = C (r²)` for real `r`. Since `r²` runs over all of `ℝ_{>0}`, this
is what lets the Hermitian normal form be normalized to `±1`. -/
theorem exists_basis_hermTraceForm_eq_ite_C_mul
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) {n : ℕ}
    (b : Basis (Fin n) ℂ[X] (complexLattice I)) {d : Fin n → ℝ}
    (hb : ∀ i j, hermTraceForm h (b i) (b j) = if i = j then C ((d i : ℂ)) else 0)
    (r : Fin n → ℝ) (hr : ∀ i, r i ≠ 0) :
    ∃ b' : Basis (Fin n) ℂ[X] (complexLattice I), ∀ i j,
      hermTraceForm h (b' i) (b' j) = if i = j then C (((r i ^ 2 * d i : ℝ) : ℂ)) else 0 := by
  let w : Fin n → ℂ[X]ˣ := fun i ↦ Units.map (C : ℂ →+* ℂ[X]).toMonoidHom
    (Units.mk0 ((r i : ℂ)) (by exact_mod_cast hr i))
  have hw : ∀ i, ((w i : ℂ[X]ˣ) : ℂ[X]) = C ((r i : ℂ)) := fun i ↦ rfl
  refine ⟨b.unitsSMul w, fun i j ↦ ?_⟩
  rw [Basis.unitsSMul_apply, Basis.unitsSMul_apply, Units.smul_def, Units.smul_def,
    hermTraceForm_smul_left, hermTraceForm_smul_right, hb, hw, hw,
    show Polynomial.complexConj (C ((r i : ℂ))) = C ((r i : ℂ)) by
      rw [Polynomial.complexConj_apply, Polynomial.map_C, Complex.conj_ofReal]]
  split_ifs with hij
  · subst hij
    rw [← C_mul, ← C_mul]
    congr 1
    push_cast
    ring
  · rw [mul_zero, mul_zero]

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- **The pseudo-Euclidean normal form.** `I` has a `ℂ[x]`-basis for which the Hermitian trace
form is `⟨±1, …, ±1⟩`. -/
theorem exists_basis_hermTraceForm_eq_ite_sign
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) :
    ∃ (b : Basis (Fin f.natDegree) ℂ[X] (complexLattice I)) (ε : Fin f.natDegree → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ i j, hermTraceForm h (b i) (b j) = if i = j then C ((ε i : ℂ)) else 0 := by
  obtain ⟨b, d, hd, hb⟩ := exists_basis_hermTraceForm_eq_ite_C h
  have habs : ∀ i, 0 < |d i| := fun i ↦ abs_pos.2 (hd i)
  obtain ⟨b', hb'⟩ := exists_basis_hermTraceForm_eq_ite_C_mul h b hb
    (fun i ↦ (Real.sqrt |d i|)⁻¹) fun i ↦ inv_ne_zero (Real.sqrt_pos.2 (habs i)).ne'
  have hval : ∀ i, (Real.sqrt |d i|)⁻¹ ^ 2 * d i = if 0 < d i then 1 else -1 := fun i ↦ by
    rw [inv_pow, Real.sq_sqrt (abs_nonneg _)]
    rcases lt_trichotomy (d i) 0 with hlt | h0 | hgt
    · rw [ite_eq_right (not_lt.2 hlt.le), abs_of_neg hlt, inv_neg, neg_mul, inv_mul_cancel₀ (hd i)]
    · exact absurd h0 (hd i)
    · rw [ite_eq_left hgt, abs_of_pos hgt, inv_mul_cancel₀ (hd i)]
  refine ⟨b', fun i ↦ if 0 < d i then 1 else -1, fun i ↦ ?_, fun i j ↦ ?_⟩
  · by_cases hdi : 0 < d i
    · exact Or.inl (ite_eq_left hdi)
    · exact Or.inr (ite_eq_right hdi)
  · rw [hb' i j, hval i]

set_option maxHeartbeats 2000000 in
-- the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow
set_option synthInstance.maxHeartbeats 1000000 in
/-- **Hanselka's basis `𝓑`, Hermitian form.** If the Hermitian trace form is nonnegative at one
real point, `I` has an orthonormal `ℂ[x]`-basis for it: the constants of
`exists_basis_hermTraceForm_eq_ite_C` are then positive and can be divided out. -/
theorem exists_basis_hermTraceForm_eq_ite_one
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) {a : ℝ}
    (hpos : ∀ x, 0 ≤ ((hermTraceForm h x x).eval ((a : ℂ))).re) :
    ∃ b : Basis (Fin f.natDegree) ℂ[X] (complexLattice I),
      ∀ i j, hermTraceForm h (b i) (b j) = if i = j then 1 else 0 := by
  obtain ⟨b, d, hd, hb⟩ := exists_basis_hermTraceForm_eq_ite_C h
  have hd' : ∀ i, 0 < d i := fun i ↦
    lt_of_le_of_ne (by simpa [hb i i] using hpos (b i)) (hd i).symm
  obtain ⟨b', hb'⟩ := exists_basis_hermTraceForm_eq_ite_C_mul h b hb
    (fun i ↦ (Real.sqrt (d i))⁻¹) fun i ↦ inv_ne_zero (Real.sqrt_pos.2 (hd' i)).ne'
  refine ⟨b', fun i j ↦ ?_⟩
  rw [hb' i j]
  split_ifs with hij
  · rw [inv_pow, Real.sq_sqrt (hd' i).le, inv_mul_cancel₀ (hd i)]
    simp
  · rfl

end HeltonVinnikov
