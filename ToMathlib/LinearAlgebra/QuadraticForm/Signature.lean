module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature

@[expose] public section

/-!
# Positive semidefinite and positive definite forms through the signature

Destined for `Mathlib/LinearAlgebra/QuadraticForm/Signature.lean`, next to
`QuadraticForm.sigPos_add_sigNeg_add_radical`. The merge costs nothing.

* `QuadraticForm.sigNeg_eq_zero_iff`: a quadratic form over an ordered field is positive
  semidefinite iff its negative index is zero.
* `QuadraticForm.sigPos_eq_finrank_iff`: it is positive definite iff its positive index is the
  dimension.
* `QuadraticForm.sigPos_le_card_of_ker_nonpos`: if `Q ≤ 0` on the kernel of a linear map to
  `ι → 𝕜`, then `sigPos Q ≤ #ι` (the form of `sigPos_add_finrank_le_of_nonpos` in which the
  nonpositive subspace is given by finitely many linear conditions).
* `QuadraticForm.card_le_sigPos_of_pos`: if `Q` is positive on every nonzero linear combination
  of a family `e : ι → M`, then `#ι ≤ sigPos Q` (the family is then linearly independent and
  spans a positive definite subspace, so this is `le_sigPos_of_posDef` without the bookkeeping).
-/

namespace QuadraticForm

variable {𝕜 M : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
  [Module 𝕜 M] [FiniteDimensional 𝕜 M] (Q : QuadraticForm 𝕜 M)

/-- A quadratic form is positive semidefinite iff its negative index is zero. -/
theorem sigNeg_eq_zero_iff : sigNeg Q = 0 ↔ ∀ x, 0 ≤ Q x := by
  constructor
  · intro h x
    by_contra hx
    push Not at hx
    have hV : ((-Q).restrict (𝕜 ∙ x)).PosDef := by
      rintro ⟨y, hy⟩ hy0
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have hc : c ≠ 0 := by
        rintro rfl
        exact hy0 (by simp)
      simp only [QuadraticMap.restrict_apply, neg_apply, QuadraticMap.map_smul, smul_eq_mul]
      nlinarith [pow_pos (sq_pos_of_ne_zero hc) 1]
    have := le_sigNeg_of_negDef Q hV
    rw [h, finrank_span_singleton (fun hx0 ↦ by simp [hx0] at hx)] at this
    exact absurd this (by lia)
  · intro h
    obtain ⟨V, hV, hVneg⟩ := exists_finrank_eq_sigNeg_and_negDef Q
    rw [← hV]
    by_cases hbot : V = ⊥
    · rw [hbot, finrank_bot]
    · obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have := hVneg ⟨x, hxV⟩ (by simpa using hx0)
      simp only [QuadraticMap.restrict_apply, neg_apply] at this
      linarith [h x]

omit [IsStrictOrderedRing 𝕜] in
/-- A quadratic form is positive definite iff its positive index is the dimension. -/
theorem sigPos_eq_finrank_iff : sigPos Q = Module.finrank 𝕜 M ↔ Q.PosDef := by
  constructor
  · intro h
    obtain ⟨V, hV, hVpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
    have hV' : V = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hV, h])
    subst hV'
    intro x hx
    exact hVpos ⟨x, Submodule.mem_top⟩ (by simpa using hx)
  · intro h
    refine le_antisymm (sigPos_le_finrank Q) ?_
    have := le_sigPos_of_posDef (Q := Q) (V := ⊤) fun x hx ↦ h x (by simpa using hx)
    rwa [finrank_top] at this

omit [IsStrictOrderedRing 𝕜] in
/-- If `Q ≤ 0` on the kernel of a linear map to `ι → 𝕜`, then `sigPos Q ≤ #ι`. -/
theorem sigPos_le_card_of_ker_nonpos {ι : Type*} [Fintype ι] (φ : M →ₗ[𝕜] ι → 𝕜)
    (h : ∀ x ∈ LinearMap.ker φ, Q x ≤ 0) : sigPos Q ≤ Fintype.card ι := by
  have h1 := sigPos_add_finrank_le_of_nonpos h
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : Module.finrank 𝕜 (LinearMap.range φ) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card])
  lia

omit [IsStrictOrderedRing 𝕜] in
/-- If `Q` is positive on every nonzero linear combination of a family `e : ι → M`, then
`#ι ≤ sigPos Q`: the family is linearly independent and spans a positive definite subspace. -/
theorem card_le_sigPos_of_pos {ι : Type*} [Fintype ι] (e : ι → M)
    (h : ∀ a : ι → 𝕜, a ≠ 0 → 0 < Q (∑ i, a i • e i)) : Fintype.card ι ≤ sigPos Q := by
  have hli : LinearIndependent 𝕜 e := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne
    have := h a fun h0 ↦ hne fun i ↦ congrFun h0 i
    rw [ha, map_zero] at this
    exact lt_irrefl _ this
  have hpos : (Q.restrict (Submodule.span 𝕜 (Set.range e))).PosDef := by
    rintro ⟨x, hx⟩ hx0
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).1 hx
    have ha : a ≠ 0 := by
      rintro rfl
      apply hx0
      ext
      simp
    rw [QuadraticMap.restrict_apply]
    exact h a ha
  have := le_sigPos_of_posDef Q hpos
  rwa [finrank_span_eq_card hli] at this

end QuadraticForm
