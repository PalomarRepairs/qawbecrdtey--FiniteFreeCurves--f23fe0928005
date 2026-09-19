module

public import ToMathlib.Algebra.Polynomial.Splits
public import ToMathlib.RingTheory.Trace.Basic

@[expose] public section

/-!
# The trace form sees that a polynomial does not split

Let `E = R[i]` be generated over a field `R` by a square root of `-1`, and let `F ∈ R[X]` be monic
and split over `E`. If `F` does not already split over `R` then the trace form of `R[X]/(F)` takes
a value of the shape `-(m * c ^ 2)` with `m` a positive integer and `c ≠ 0`
(`AdjoinRoot.exists_trace_mk_mul_self_eq_neg`). Over an *ordered* `R` that value is negative, so a
positive semidefinite trace form forces `F` to split.

This is the half of Sylvester's theorem that counts nothing, over the pair `R ⊆ R[i]` instead of
`ℝ ⊆ ℂ`. It needs no signature and no interpolation: a monic irreducible factor of `F` of degree
`> 1` is the minimal polynomial of a root `z = α + β i` with `β ≠ 0`, hence the quadratic
`(X - α) ^ 2 + β ^ 2`; and the element of `R[X]/(F)` that is `X - α` at that factor and `0` at
the others has trace `-2 m β ^ 2`, with `m` the multiplicity of the factor.

Destined for `Mathlib/RingTheory/Trace/Signature.lean`, which is Sylvester's theorem over `ℝ`;
it is a file of its own here because it needs none of that file's analytic imports. The merge
costs the trace formula of `ToMathlib/RingTheory/Trace/Basic.lean` and the descent of a splitting
of `ToMathlib/Algebra/Polynomial/Splits.lean`.
-/

open Polynomial

namespace AdjoinRoot

variable {R E : Type*} [Field R] [Field E]

/-- **Sylvester's criterion, the negative half.** If `E` is generated over `R` by a square root
`i` of `-1`, and a monic `F ∈ R[X]` splits over `E` but not over `R`, then the trace form of
`R[X]/(F)` takes a value `-(m * c ^ 2)` with `m` a positive integer and `c ≠ 0`; over an ordered
field that value is negative. -/
theorem exists_trace_mk_mul_self_eq_neg {ψ : R →+* E} {i : E} (hi : i * i = -1)
    (hsurj : ∀ z : E, ∃ a b : R, z = ψ a + ψ b * i) {F : R[X]} (hF : F.Monic)
    (hsplit : (F.map ψ).Splits) (hns : ¬ F.Splits) :
    ∃ (g : R[X]) (m : ℕ) (c : R), 0 < m ∧ c ≠ 0 ∧
      Algebra.trace R (AdjoinRoot F) (mk F g * mk F g) = -(m * c ^ 2) := by
  classical
  let _ : Algebra R E := ψ.toAlgebra
  have halg : (algebraMap R E : R →+* E) = ψ := rfl
  -- A root of `F` over `E` outside the image of `ψ`, with its real and imaginary parts.
  obtain ⟨z, hzmem, hznotmem⟩ : ∃ z ∈ (F.map ψ).roots, z ∉ Set.range ψ := by
    by_contra hc
    push Not at hc
    exact hns (Polynomial.splits_of_splits_map ψ.injective hsplit hc)
  have hzroot : eval z (F.map ψ) = 0 := isRoot_of_mem_roots hzmem
  obtain ⟨α, β, hz⟩ := hsurj z
  have hβ : β ≠ 0 := fun h ↦ hznotmem ⟨α, by rw [hz, h, map_zero, zero_mul, add_zero]⟩
  have haevalF : aeval z F = 0 := by rw [aeval_def, halg, eval₂_eq_eval_map]; exact hzroot
  have hint : IsIntegral R z := ⟨F, hF, haevalF⟩
  have hpm : (minpoly R z).Monic := minpoly.monic hint
  have hpirr : Irreducible (minpoly R z) := minpoly.irreducible hint
  have hpF : minpoly R z ∣ F := minpoly.dvd R z haevalF
  -- The minimal polynomial of `z` is the quadratic `(X - α) ^ 2 + β ^ 2`.
  have hdegsq : ((X - C α) ^ 2 : R[X]).degree = 2 := by
    rw [degree_pow, degree_X_sub_C]
    rfl
  have hdegC : (C (β ^ 2) : R[X]).degree < ((X - C α) ^ 2 : R[X]).degree := by
    rw [hdegsq]
    exact lt_of_le_of_lt degree_C_le (by decide)
  have hq₀m : ((X - C α) ^ 2 + C (β ^ 2) : R[X]).Monic :=
    ((monic_X_sub_C α).pow 2).add_of_left hdegC
  have hq₀deg : ((X - C α) ^ 2 + C (β ^ 2) : R[X]).natDegree = 2 :=
    natDegree_eq_of_degree_eq_some (by rw [degree_add_eq_left_of_degree_lt hdegC, hdegsq]; rfl)
  have hdeg2 : 2 ≤ (minpoly R z).natDegree := by
    by_contra hlt
    push Not at hlt
    have hne0 : (minpoly R z).natDegree ≠ 0 := fun h ↦ hpirr.ne_one (hpm.natDegree_eq_zero.1 h)
    have h1 : (minpoly R z).natDegree = 1 := by lia
    have haz := minpoly.aeval R z
    rw [hpm.eq_X_add_C h1, map_add, aeval_X, aeval_C, halg] at haz
    exact hznotmem ⟨-(minpoly R z).coeff 0, by rw [map_neg]; linear_combination -haz⟩
  have haevalq : aeval z ((X - C α) ^ 2 + C (β ^ 2)) = 0 := by
    simp only [map_add, map_pow, map_sub, aeval_X, aeval_C, halg, hz]
    linear_combination (ψ β) ^ 2 * hi
  have hpq : minpoly R z = (X - C α) ^ 2 + C (β ^ 2) := by
    obtain ⟨s, hs⟩ := minpoly.dvd R z haevalq
    have hsm : s.Monic := hpm.of_mul_monic_left (hs ▸ hq₀m)
    have hdeg : (minpoly R z).natDegree + s.natDegree = 2 := by
      rw [← hpm.natDegree_mul hsm, ← hs, hq₀deg]
    rw [hs, hsm.natDegree_eq_zero.1 (by lia), mul_one]
  -- The two roots of that quadratic over `E`.
  have hpmap : (minpoly R z).map ψ = (X - C z) * (X - C (ψ α - ψ β * i)) := by
    have hCi : (C i : E[X]) * C i = -1 := by rw [← map_mul, hi, map_neg, map_one]
    rw [hpq, hz]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, map_mul,
      map_add, map_sub, map_pow]
    linear_combination (C (ψ β) : E[X]) ^ 2 * hCi
  have hz'root : aeval (ψ α - ψ β * i) (minpoly R z) = 0 := by
    rw [aeval_def, halg, eval₂_eq_eval_map, hpmap]
    simp
  -- Split off the full multiplicity of that factor.
  obtain ⟨n, b, hnd, hFfact⟩ := WfDvdMonoid.max_power_factor hF.ne_zero hpirr
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, pow_zero, one_mul] at hFfact
    exact hnd (hFfact ▸ hpF)
  obtain ⟨u, v, huv⟩ : IsCoprime ((minpoly R z) ^ n) b := (hpirr.coprime_iff_not_dvd.2 hnd).pow_left
  -- The element that is `X - α` at that factor and `0` at the others.
  refine ⟨(X - C α) * (v * b), 2 * n, β, by lia, hβ, ψ.injective ?_⟩
  have hvalue : ∀ w : E, aeval w (minpoly R z) = 0 →
      aeval w ((X - C α) * (v * b) * ((X - C α) * (v * b))) = -(ψ β) ^ 2 := by
    intro w hw
    have h1 : aeval w u * aeval w (minpoly R z) ^ n + aeval w v * aeval w b = 1 := by
      simpa using congrArg (aeval w) huv
    rw [hw, zero_pow hn.ne', mul_zero, zero_add] at h1
    have hwval : aeval w ((X - C α) * (v * b)) = w - ψ α := by
      rw [map_mul, map_mul, h1, mul_one, map_sub, aeval_X, aeval_C, halg]
    have hwsq : (w - ψ α) * (w - ψ α) = -(ψ β) ^ 2 := by
      rw [hpq] at hw
      have hquad : (w - ψ α) ^ 2 + (ψ β) ^ 2 = 0 := by
        simpa only [map_add, map_pow, map_sub, aeval_X, aeval_C, halg] using hw
      linear_combination hquad
    rw [map_mul, hwval, hwsq]
  have hbmap : ∀ w ∈ (b.map ψ).roots,
      aeval w ((X - C α) * (v * b) * ((X - C α) * (v * b))) = 0 := by
    intro w hw
    have hwb : aeval w b = 0 := by
      rw [aeval_def, halg, eval₂_eq_eval_map]
      exact isRoot_of_mem_roots hw
    simp [hwb]
  have hFne : F.map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).2 hF.ne_zero
  have hpne : (minpoly R z).map ψ ≠ 0 := (Polynomial.map_ne_zero_iff ψ.injective).2 hpm.ne_zero
  have hmulne : ((minpoly R z).map ψ) ^ n * b.map ψ ≠ 0 := by
    rw [← Polynomial.map_pow, ← Polynomial.map_mul, ← hFfact]
    exact hFne
  have hprodne : (X - C z) * (X - C (ψ α - ψ β * i)) ≠ 0 := hpmap ▸ hpne
  have haroots : F.aroots E = n • ({z, ψ α - ψ β * i} : Multiset E) + (b.map ψ).roots := by
    rw [aroots_def, halg, hFfact, Polynomial.map_mul, Polynomial.map_pow, roots_mul hmulne,
      roots_pow, hpmap, roots_mul hprodne, roots_X_sub_C, roots_X_sub_C]
    rfl
  have hzp : aeval z (minpoly R z) = 0 := minpoly.aeval R z
  have hbsum : (Multiset.map (fun w ↦ aeval w ((X - C α) * (v * b) * ((X - C α) * (v * b))))
      (b.map ψ).roots).sum = 0 :=
    Multiset.sum_eq_zero fun x hx ↦ by
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
      exact hbmap w hw
  rw [← halg, ← map_mul, algebraMap_trace_mk_eq_sum_aroots hF (by rwa [halg]), haroots,
    Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul, hbsum, add_zero]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  rw [hvalue z hzp, hvalue _ hz'root, halg]
  simp only [map_neg, map_mul, map_pow, map_natCast]
  push_cast
  ring

end AdjoinRoot
