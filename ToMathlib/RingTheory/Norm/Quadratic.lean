module

public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

/-!
# The extension `R[i]`: basis, trace, norm, and integral closure

Let `S` be an `R`-algebra with a basis `1, i` where `i² = -1` — the Gaussian extension `R[i]`,
in particular `F(√-1)` over a field `F` in which `-1` is not a square.

* `Algebra.leftMulMatrix_add_mul`, `Algebra.trace_add_mul`, `Algebra.norm_add_mul`:
  multiplication by `x + y i` has matrix `!![x, -y; y, x]` in the basis `1, i`, so its trace is
  `2x` and its norm the sum of two squares `x² + y²`.
* `exists_basis_one_i`, `exists_add_mul_of_basis`: `1, i` is a basis as soon as `i ∉ F` and
  `[F' : F] = 2`, and then every element of `F'` is `a + c i`.
* `IsIntegralClosure.exists_intNorm_eq`: if `2` is invertible, the integral closure of `A` in
  `F(i)` is `A[i]`, and the integral norm of `a + c i` is `a² + c²`. The proof is the classical
  one: `2a` is the trace and `a² + c²` the norm, both integral, hence in `A`; then `c² ∈ A`, so
  `c` is integral too.

That the norms from `A[i]` are sums of two squares is what makes the ideal norm land in the sums
of squares, which is the point of Hanselka's Corollary 4.2 (arXiv:1610.06634).

Destined for a new file of Mathlib, say `Mathlib/RingTheory/Norm/Quadratic.lean`; it needs
`Mathlib/RingTheory/Norm/Basic.lean`, `Mathlib/RingTheory/Trace/Basic.lean` and
`Mathlib/RingTheory/IntegralClosure/IntegralRestrict.lean`, of which only the last imports
either of the others.
-/

open Matrix Module

namespace Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {i : S}
variable (b : Basis (Fin 2) R S) (hb₀ : b 0 = 1) (hb₁ : b 1 = i) (hi : i * i = -1) (x y : R)

include hb₀ hb₁ hi in
/-- Multiplication by `x + y i`, in the basis `1, i` of `R[i]`, has matrix `!![x, -y; y, x]`. -/
theorem leftMulMatrix_add_mul :
    leftMulMatrix b (algebraMap R S x + algebraMap R S y * i) = !![x, -y; y, x] := by
  have hrepr : ∀ c d : R, ∀ j : Fin 2, b.repr (c • b 0 + d • b 1) j = if j = 0 then c else d := by
    intro c d j
    fin_cases j <;> simp
  have e₀ : (algebraMap R S x + algebraMap R S y * i) * b 0 = x • b 0 + y • b 1 := by
    simp [hb₀, hb₁, Algebra.smul_def]
  have e₁ : (algebraMap R S x + algebraMap R S y * i) * b 1 = (-y) • b 0 + x • b 1 := by
    rw [hb₀, hb₁, Algebra.smul_def, Algebra.smul_def, add_mul, mul_assoc, hi, map_neg]
    ring
  rw [Matrix.eta_fin_two (leftMulMatrix b (algebraMap R S x + algebraMap R S y * i))]
  simp only [leftMulMatrix_eq_repr_mul, e₀, e₁, hrepr]
  norm_num

include hb₀ hb₁ hi in
/-- The trace of `x + y i` in `R[i]` is `2x`. -/
theorem trace_add_mul : trace R S (algebraMap R S x + algebraMap R S y * i) = 2 * x := by
  rw [trace_eq_matrix_trace b, leftMulMatrix_add_mul b hb₀ hb₁ hi, Matrix.trace_fin_two]
  simp [two_mul]

include hb₀ hb₁ hi in
/-- The norm of `x + y i` in `R[i]` is `x² + y²`, a sum of two squares. -/
theorem norm_add_mul : norm R (algebraMap R S x + algebraMap R S y * i) = x ^ 2 + y ^ 2 := by
  rw [norm_eq_matrix_det b, leftMulMatrix_add_mul b hb₀ hb₁ hi, Matrix.det_fin_two]
  simp only [Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
    neg_mul, sub_neg_eq_add]
  ring

end Algebra

/-- If `i` does not lie in `F` and `F'` has degree two over `F`, then `1, i` is an `F`-basis
of `F'`. -/
theorem exists_basis_one_i {F F' : Type*} [Field F] [Ring F'] [Algebra F F'] {i : F'}
    (hFi : ∀ a : F, algebraMap F F' a ≠ i) (hrank : finrank F F' = 2) :
    ∃ b : Basis (Fin 2) F F', b 0 = 1 ∧ b 1 = i := by
  have : Nontrivial F' := ⟨0, i, by simpa using hFi 0⟩
  have hli : LinearIndependent F ![(1 : F'), i] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at hst
    have ht : t = 0 := by
      by_contra ht
      refine hFi (t⁻¹ * (-s)) ?_
      have h2 : algebraMap F F' t * i = -algebraMap F F' s := eq_neg_of_add_eq_zero_right hst
      rw [map_mul, map_neg, ← h2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ht, map_one, one_mul]
    refine ⟨?_, ht⟩
    rw [ht, map_zero, zero_mul, add_zero] at hst
    exact (map_eq_zero _).1 hst
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp [hrank]), by simp, by simp⟩

/-- In the basis `1, i`, every element of `F'` is `a + c i` with `a c : F`. -/
theorem exists_add_mul_of_basis {F F' : Type*} [CommRing F] [Ring F'] [Algebra F F'] {i : F'}
    (b : Basis (Fin 2) F F') (hb₀ : b 0 = 1) (hb₁ : b 1 = i) (z : F') :
    ∃ a c : F, z = algebraMap F F' a + algebraMap F F' c * i := by
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  conv_lhs => rw [← b.sum_repr z]
  rw [Fin.sum_univ_two, hb₀, hb₁, Algebra.smul_def, Algebra.smul_def, mul_one]

section IntegralClosure

variable {A F F' B : Type*} [CommRing A] [Field F] [CommRing B] [Field F']
variable [Algebra A F] [Algebra B F'] [Algebra A B] [Algebra F F'] [Algebra A F']
variable [IsScalarTower A F F'] [IsScalarTower A B F']
variable [IsDomain A] [IsIntegrallyClosed A] [IsFractionRing A F] [FiniteDimensional F F']
variable [IsIntegralClosure B A F'] [IsDomain B] [IsIntegrallyClosed B]
variable [Algebra.IsIntegral A B] [Module.IsTorsionFree A B]

/-- The integral closure of `A` in `F(i)` is `A[i]`, and the norm of `a + c i` is `a² + c²`, a
sum of two squares. Both halves of the trace–norm argument need `2` to be invertible: `a` is
half the trace of `a + c i`, and `c² = (a² + c²) - a²` is then integral, so `c` is too. -/
theorem IsIntegralClosure.exists_intNorm_eq (h2 : IsUnit (2 : A)) {i : F'} (hi : i * i = -1)
    (hFi : ∀ a : F, algebraMap F F' a ≠ i) (hrank : finrank F F' = 2) (x : B) :
    ∃ a c : A, algebraMap B F' x = algebraMap A F' a + algebraMap A F' c * i ∧
      Algebra.intNorm A B x = a ^ 2 + c ^ 2 := by
  obtain ⟨b, hb₀, hb₁⟩ := exists_basis_one_i hFi hrank
  obtain ⟨α, γ, hx⟩ := exists_add_mul_of_basis b hb₀ hb₁ (algebraMap B F' x)
  have hxint : IsIntegral A (algebraMap B F' x) := (IsIntegralClosure.isIntegral A F' x).algebraMap
  obtain ⟨w, hw⟩ := h2.exists_left_inv
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (show IsIntegral A (2 * α) by
      have h := Algebra.isIntegral_trace (R := A) (L := F) (F := F') hxint
      rwa [hx, Algebra.trace_add_mul b hb₀ hb₁ hi] at h)
  have ha : algebraMap A F (w * t) = α := by
    have h2F : (algebraMap A F) w * 2 = 1 := by
      rw [← map_ofNat (algebraMap A F) 2, ← map_mul, hw, map_one]
    rw [map_mul, ht, ← mul_assoc, h2F, one_mul]
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (show IsIntegral A (α ^ 2 + γ ^ 2) by
      have h := Algebra.isIntegral_norm (R := A) F hxint
      rwa [hx, Algebra.norm_add_mul b hb₀ hb₁ hi] at h)
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.of_pow two_pos
    (show IsIntegral A (γ ^ 2) by
      have hγ : γ ^ 2 = algebraMap A F (n - (w * t) ^ 2) := by
        rw [map_sub, hn, map_pow, ha]; ring
      rw [hγ]
      exact isIntegral_algebraMap))
  refine ⟨w * t, c, ?_, IsFractionRing.injective A F ?_⟩
  · rw [hx, ← ha, ← hc, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  · rw [Algebra.algebraMap_intNorm (L := F') x, hx, Algebra.norm_add_mul b hb₀ hb₁ hi,
      map_add, map_pow, map_pow, ha, hc]

end IntegralClosure
