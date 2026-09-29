module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import ToMathlib.Data.Nat.WithBot

@[expose] public section

/-!
# Families with dominant diagonal for a `K[X]`-valued sesquilinear form

Destined for a new file `Mathlib/LinearAlgebra/SesquilinearForm/DominantDiagonal.lean`, imported
by `Harder.lean` (Harder's theorem on unimodular forms over `K[X]`). It is a new file rather than
an addition to `Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean` because that file does not
reach `Mathlib.Algebra.Polynomial.FieldDivision` (it does already reach
`Mathlib.LinearAlgebra.Basis.Defs`, checked transitively), and polynomial degrees are the whole
subject here.

This is the reduction theory of Djoković, *Hermitian matrices over polynomial rings*, J. Algebra
43 (1976), as presented in Knus, *Quadratic and Hermitian Forms over Rings*, VII §2. The form is
a sesquilinear `B : M →ₛₗ[σ] M →ₗ[K[X]] K[X]` for a ring endomorphism `σ` of `K[X]`: taking
`σ = RingHom.id` gives the symmetric bilinear case and `σ` coefficientwise conjugation of `ℂ[X]`
the Hermitian one. Only the *second* argument of `B` is used linearly anywhere in the reduction
theory, so the generalization costs nothing here beyond `LinearMap.IsSymm`, which reads
`σ (B x y) = B y x`; the further hypothesis that `σ` preserve degrees is needed only in
`Reduction.lean`, where a row of the Gram matrix is compared with a column.

A family `v : ι → M` has a *dominant diagonal* for `B` if every `B (v i) (v i)` is nonzero and
has larger degree than every other `B (v i) (v j)`, `j ≠ i`.

* `LinearMap.IsDominant.exists_degree_apply_sum_eq`: for `u = ∑ x j • v j`, some `B (v i) u` has
  degree exactly `deg B (v i) (v i) + deg x i` with `x i ≠ 0` (Knus VII (2.1.3)); hence
  `LinearMap.IsDominant.linearIndependent`.
* `LinearMap.IsDominant.exists_forall_degree_apply_sub_lt`: every `u` can be reduced modulo
  `span v` so that `deg B (v i) u < deg B (v i) (v i)` for all `i` (Knus VII (2.1.4)).
* `LinearMap.IsDominant.degree_eq_zero_of_bijective`, `isOrthoᵢ_of_bijective`: a basis with
  dominant diagonal for a unimodular form is orthogonal with constant nonzero diagonal
  (Knus VII (2.2.3)). These two are the only statements of this file with an `IsSymm` hypothesis.
-/

open Polynomial
open Module

namespace LinearMap

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K[X] M] {ι : Type*}
  {σ : K[X] →+* K[X]}

/-- A family `v` has a *dominant diagonal* for `B` if every `B (v i) (v i)` is nonzero and
strictly dominates the other entries of its row in degree. -/
structure IsDominant (B : M →ₛₗ[σ] M →ₗ[K[X]] K[X]) (v : ι → M) : Prop where
  ne_zero : ∀ i, B (v i) (v i) ≠ 0
  degree_lt : ∀ i j, i ≠ j → (B (v i) (v j)).degree < (B (v i) (v i)).degree

variable {B : M →ₛₗ[σ] M →ₗ[K[X]] K[X]} {v : ι → M}

/-- A subfamily of a family with dominant diagonal has dominant diagonal. -/
theorem IsDominant.comp (hv : B.IsDominant v) {ι' : Type*} (f : ι' → ι)
    (hf : Function.Injective f) : B.IsDominant (v ∘ f) where
  ne_zero i := hv.ne_zero (f i)
  degree_lt i j hij := hv.degree_lt (f i) (f j) (hf.ne hij)

/-- Knus VII (2.1.3): if `x i` has maximal degree among the nonzero coefficients, then
`B (v i) (∑ j, x j • v j)` has degree `deg B (v i) (v i) + deg x i`. -/
theorem IsDominant.exists_degree_apply_sum_eq [Fintype ι] (hv : B.IsDominant v) {x : ι → K[X]}
    (hx : x ≠ 0) : ∃ i, x i ≠ 0 ∧
      (B (v i) (∑ j, x j • v j)).degree = (B (v i) (v i)).degree + (x i).degree := by
  classical
  have hs : (Finset.univ.filter fun j ↦ x j ≠ 0).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
    exact ⟨j, by simpa using hj⟩
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image _ (fun j ↦ (x j).degree) hs
  rw [Finset.mem_filter] at hi
  refine ⟨i, hi.2, ?_⟩
  have hsum : B (v i) (∑ j, x j • v j) =
      x i * B (v i) (v i) + ∑ j ∈ Finset.univ.erase i, x j * B (v i) (v j) := by
    rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [map_smul, smul_eq_mul]
  have hne : x i * B (v i) (v i) ≠ 0 := mul_ne_zero hi.2 (hv.ne_zero i)
  have hlt : (∑ j ∈ Finset.univ.erase i, x j * B (v i) (v j)).degree <
      (x i * B (v i) (v i)).degree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).2 fun j hj ↦ ?_)
    · exact WithBot.bot_lt_iff_ne_bot.2 (degree_eq_bot.not.2 hne)
    · rw [Finset.mem_erase] at hj
      rw [degree_mul, degree_mul]
      by_cases hxj : x j = 0
      · rw [hxj, degree_zero, WithBot.bot_add]
        exact WithBot.bot_lt_iff_ne_bot.2 (WithBot.add_ne_bot.2
          ⟨degree_eq_bot.not.2 hi.2, degree_eq_bot.not.2 (hv.ne_zero i)⟩)
      · have h1 : (x j).degree ≤ (x i).degree :=
          hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxj⟩)
        exact WithBot.add_lt_add_of_le_of_lt (degree_eq_bot.not.2 hxj) h1
          (hv.degree_lt i j (Ne.symm hj.1))
  rw [hsum, degree_add_eq_left_of_degree_lt hlt, degree_mul, add_comm]

/-- A family with dominant diagonal is linearly independent. -/
theorem IsDominant.linearIndependent [Finite ι] (hv : B.IsDominant v) :
    LinearIndependent K[X] v := by
  cases nonempty_fintype ι
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  by_contra hne
  have hg0 : g ≠ 0 := fun h ↦ hne fun i ↦ by simp [h]
  obtain ⟨i, hi, h⟩ := hv.exists_degree_apply_sum_eq hg0
  rw [hg, map_zero, degree_zero] at h
  exact WithBot.add_ne_bot.2 ⟨degree_eq_bot.not.2 (hv.ne_zero i), degree_eq_bot.not.2 hi⟩ h.symm

/-- Knus VII (2.1.4): reduction modulo a family with dominant diagonal. -/
theorem IsDominant.exists_forall_degree_apply_sub_lt [Fintype ι] (hv : B.IsDominant v) (u : M) :
    ∃ x : ι → K[X], ∀ i, (B (v i) (u - ∑ j, x j • v j)).degree < (B (v i) (v i)).degree := by
  classical
  suffices H : ∀ N : ℕ, ∀ u : M, (∀ i, (B (v i) u).degree < (B (v i) (v i)).degree + N) →
      ∃ x : ι → K[X], ∀ i, (B (v i) (u - ∑ j, x j • v j)).degree < (B (v i) (v i)).degree by
    refine H (1 + ∑ j, (B (v j) u).natDegree) u fun i ↦ ?_
    have h1 : (B (v i) u).natDegree ≤ ∑ j, (B (v j) u).natDegree :=
      Finset.single_le_sum (f := fun j ↦ (B (v j) u).natDegree) (fun j _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : (B (v i) u).natDegree < 1 + ∑ j, (B (v j) u).natDegree := by lia
    calc (B (v i) u).degree ≤ ((B (v i) u).natDegree : WithBot ℕ) := degree_le_natDegree
      _ < ((1 + ∑ j, (B (v j) u).natDegree : ℕ) : WithBot ℕ) := by exact_mod_cast h2
      _ = 0 + ((1 + ∑ j, (B (v j) u).natDegree : ℕ) : WithBot ℕ) := (zero_add _).symm
      _ ≤ (B (v i) (v i)).degree + ((1 + ∑ j, (B (v j) u).natDegree : ℕ) : WithBot ℕ) := by
        gcongr
        exact zero_le_degree_iff.2 (hv.ne_zero i)
  intro N
  induction N with
  | zero =>
    intro u hu
    exact ⟨0, fun i ↦ by simpa using hu i⟩
  | succ N ih =>
    intro u hu
    -- the leading coefficients to cancel
    set lam : ι → K := fun i ↦ if (B (v i) u).degree = (B (v i) (v i)).degree + N then
      (B (v i) u).leadingCoeff / (B (v i) (v i)).leadingCoeff else 0 with hlam
    have hu' : ∀ i, (B (v i) (u - ∑ j, (C (lam j) * X ^ N) • v j)).degree <
        (B (v i) (v i)).degree + N := fun i ↦ by
      have hexp : B (v i) (u - ∑ j, (C (lam j) * X ^ N) • v j) =
          (B (v i) u - C (lam i) * X ^ N * B (v i) (v i)) -
            ∑ j ∈ Finset.univ.erase i, C (lam j) * X ^ N * B (v i) (v j) := by
        rw [map_sub, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_add_eq_sub_sub]
        simp only [map_smul, smul_eq_mul]
      have hd : (B (v i) (v i)).degree ≠ ⊥ := degree_eq_bot.not.2 (hv.ne_zero i)
      have hN : ((N : ℕ) : WithBot ℕ) ≠ ⊥ := WithBot.coe_ne_bot
      rw [hexp]
      refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · by_cases hcond : (B (v i) u).degree = (B (v i) (v i)).degree + N
        · have hlc : (B (v i) (v i)).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (hv.ne_zero i)
          have hu0 : B (v i) u ≠ 0 := by
            intro h0
            rw [h0, degree_zero] at hcond
            exact WithBot.add_ne_bot.2 ⟨hd, hN⟩ hcond.symm
          have hlam_i : lam i = (B (v i) u).leadingCoeff / (B (v i) (v i)).leadingCoeff := by
            simp only [hlam, ite_eq_left hcond]
          have hlam_ne : lam i ≠ 0 := by
            rw [hlam_i]
            exact div_ne_zero (leadingCoeff_ne_zero.2 hu0) hlc
          have hdeg : (C (lam i) * X ^ N * B (v i) (v i)).degree = (B (v i) u).degree := by
            rw [degree_mul, degree_C_mul_X_pow N hlam_ne, hcond, add_comm]
          rw [← hcond]
          refine degree_sub_lt_left hdeg.symm hu0 ?_
          rw [leadingCoeff_mul, leadingCoeff_C_mul_X_pow, hlam_i, div_mul_cancel₀ _ hlc]
        · have hlam_i : lam i = 0 := by simp only [hlam, ite_eq_right hcond]
          rw [hlam_i, C_0, zero_mul, zero_mul, sub_zero]
          exact Nat.WithBot.lt_add_of_lt_add_succ_of_ne hd (hu i) hcond
      · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff ?_).2 fun j hj ↦ ?_)
        · exact WithBot.bot_lt_iff_ne_bot.2 (WithBot.add_ne_bot.2 ⟨hd, hN⟩)
        · rw [Finset.mem_erase] at hj
          calc (C (lam j) * X ^ N * B (v i) (v j)).degree
              ≤ (N : WithBot ℕ) + (B (v i) (v j)).degree :=
                degree_mul_le_of_le (degree_C_mul_X_pow_le N _) le_rfl
            _ < (N : WithBot ℕ) + (B (v i) (v i)).degree :=
                WithBot.add_lt_add_left hN (hv.degree_lt i j (Ne.symm hj.1))
            _ = (B (v i) (v i)).degree + N := add_comm _ _
    obtain ⟨x', hx'⟩ := ih _ hu'
    refine ⟨fun j ↦ x' j + C (lam j) * X ^ N, fun i ↦ ?_⟩
    have hrw : u - ∑ j, (x' j + C (lam j) * X ^ N) • v j =
        u - ∑ j, (C (lam j) * X ^ N) • v j - ∑ j, x' j • v j := by
      rw [sub_sub, add_comm (∑ j, (C (lam j) * X ^ N) • v j), ← Finset.sum_add_distrib]
      simp only [add_smul]
    rw [hrw]
    exact hx' i

/-- For a unimodular form, the diagonal of a basis with dominant diagonal is constant. -/
theorem IsDominant.degree_eq_zero_of_bijective [Finite ι] (hB : B.IsSymm)
    (hu : Function.Bijective B) {b : Basis ι K[X] M} (hb : B.IsDominant b) (i : ι) :
    (B (b i) (b i)).degree = 0 := by
  classical
  cases nonempty_fintype ι
  obtain ⟨u, huB⟩ := hu.2 (b.coord i)
  have hBu : ∀ r, B (b r) u = if r = i then 1 else 0 := fun r ↦ by
    rw [← hB.eq, huB, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  have hg0 : (fun j ↦ b.repr u j) ≠ 0 := fun h0 ↦ by
    have hu0 : u = 0 := by
      rw [← b.sum_repr u]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [congrFun h0 j, Pi.zero_apply, zero_smul]
    have := hBu i
    rw [hu0, map_zero, ite_eq_left rfl] at this
    exact one_ne_zero this.symm
  obtain ⟨r, hr, hdeg⟩ := hb.exists_degree_apply_sum_eq hg0
  rw [b.sum_repr u, hBu r] at hdeg
  by_cases hri : r = i
  · subst hri
    rw [ite_eq_left rfl, degree_one] at hdeg
    exact (Nat.WithBot.add_eq_zero_iff.1 hdeg.symm).1
  · rw [ite_eq_right hri, degree_zero] at hdeg
    exact absurd hdeg.symm
      (WithBot.add_ne_bot.2 ⟨degree_eq_bot.not.2 (hb.ne_zero r), degree_eq_bot.not.2 hr⟩)

/-- For a unimodular form, a basis with dominant diagonal is orthogonal. -/
theorem IsDominant.isOrthoᵢ_of_bijective [Finite ι] (hB : B.IsSymm)
    (hu : Function.Bijective B) {b : Basis ι K[X] M} (hb : B.IsDominant b) : B.IsOrthoᵢ b := by
  refine isOrthoᵢ_def.2 fun i j hij ↦ ?_
  have := hb.degree_lt i j hij
  rwa [hb.degree_eq_zero_of_bijective hB hu i, Nat.WithBot.lt_zero_iff, degree_eq_bot] at this

end LinearMap
