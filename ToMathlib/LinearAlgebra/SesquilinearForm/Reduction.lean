module

public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.LinearAlgebra.Dimension.Free
public import ToMathlib.LinearAlgebra.Basis.Defs
public import ToMathlib.LinearAlgebra.SesquilinearForm.DominantDiagonal
public import ToMathlib.Logic.Equiv.Fin.Basic
public import ToMathlib.Order.Fin.Tuple

@[expose] public section

/-!
# Djoković's reduction: a basis with dominant diagonal or an isotropic basis vector

Destined for `Mathlib/LinearAlgebra/SesquilinearForm/DominantDiagonal.lean` (see that file's
docstring); it is kept apart here only because it is the algorithmic core. The merge costs the
imports of `Mathlib.Data.DFinsupp.WellFounded` (for `Pi.Lex.wellFoundedLT`) and of
`Mathlib.LinearAlgebra.Dimension.Free` (for `Module.finBasis`), neither of which is reachable
from `Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean`, and the imports of the general lemmas
`Module.Basis.exists_apply_eq_sub_sum`, `Fin.monotone_snoc` and `Equiv.finSumInsert`.

Knus VII (2.2.1): for a sesquilinear form `B : M →ₛₗ[σ] M →ₗ[K[X]] K[X]` with `σ (B x y) = B y x`
and `σ` degree-preserving, on a free `K[X]`-module of finite rank, either some basis has dominant
diagonal for `B`, or some basis contains an isotropic vector. The proof is a descent: a prefix
`v₀, …, vₖ₋₁` of a basis with dominant diagonal and nondecreasing diagonal degrees is extended by
reducing a further basis vector `w` modulo the prefix
(`LinearMap.IsDominant.exists_forall_degree_apply_sub_lt`); if the reduced `w` is isotropic we
stop, otherwise it is inserted after the `vᵢ` of degree `≤ deg B w w` and the vectors of larger
degree are returned to the complement (the reindexing is `Equiv.finSumInsert`). The sequence of
prefix degrees, padded with `⊤`, decreases lexicographically at each step.

`σ` is used only through `LinearMap.IsDominant.snoc`, where a row of the Gram matrix is compared
with a column; `hσ` there is `∀ p, (σ p).degree = p.degree`, which holds for every ring
automorphism of `K[X]` and in particular for `RingHom.id` (the symmetric bilinear case) and for
coefficientwise conjugation of `ℂ[X]` (the Hermitian case).
-/

open Polynomial
open Module

namespace LinearMap

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K[X] M]
  {σ : K[X] →+* K[X]} {B : M →ₛₗ[σ] M →ₗ[K[X]] K[X]}

/-- Appending to a family with dominant diagonal a non-isotropic vector `w` that is reduced modulo
the family (`deg B (v i) w < deg B (v i) (v i)`) and whose diagonal degree is at least every
`deg B (v i) (v i)` gives a family with dominant diagonal, when `B` is symmetric. -/
theorem IsDominant.snoc (hB : B.IsSymm) (hσ : ∀ p : K[X], (σ p).degree = p.degree)
    {k : ℕ} {v : Fin k → M} (hv : B.IsDominant v) {w : M}
    (hw : B w w ≠ 0) (hwv : ∀ i, (B (v i) w).degree < (B (v i) (v i)).degree)
    (hle : ∀ i, (B (v i) (v i)).natDegree ≤ (B w w).natDegree) :
    B.IsDominant (Fin.snoc v w : Fin (k + 1) → M) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using hw
    | cast i => simpa using hv.ne_zero i
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        rw [← hσ (B w (v j)), hB.eq]
        calc (B (v j) w).degree < (B (v j) (v j)).degree := hwv j
          _ ≤ (B w w).degree := by
            rw [degree_eq_natDegree (hv.ne_zero j), degree_eq_natDegree hw]
            exact_mod_cast hle j
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using hwv i
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact hv.degree_lt i j fun h ↦ hij (by rw [h])

/-- The diagonal degrees `deg B (v i) (v i)` of a prefix `v : Fin k → M`, padded with `⊤` to a
tuple of length `n`, in the lexicographic order: the measure of Djoković's descent. -/
noncomputable def paddedDegrees (B : M →ₛₗ[σ] M →ₗ[K[X]] K[X]) {k : ℕ} (v : Fin k → M) (n : ℕ)
    (i : Fin n) : ℕ∞ :=
  if h : i.val < k then ((B (v ⟨i, h⟩) (v ⟨i, h⟩)).natDegree : ℕ∞) else ⊤

/-- `paddedDegrees` below the length of the prefix. -/
theorem paddedDegrees_of_lt {k n : ℕ} (v : Fin k → M) {i : Fin n} (h : i.val < k) :
    paddedDegrees B v n i = ((B (v ⟨i, h⟩) (v ⟨i, h⟩)).natDegree : ℕ∞) :=
  dite_eq_left h

/-- `paddedDegrees` beyond the length of the prefix. -/
theorem paddedDegrees_of_le {k n : ℕ} (v : Fin k → M) {i : Fin n} (h : k ≤ i.val) :
    paddedDegrees B v n i = ⊤ :=
  dite_eq_right (not_lt.2 h)

/-- The measure decreases when the first `r` diagonal degrees are kept and the `r`-th one drops
(from a finite value, or from the padding `⊤`). -/
theorem paddedDegrees_lt {k k' n r : ℕ} {v : Fin k → M} {v' : Fin k' → M} (hrk : r ≤ k)
    (hrk' : r < k') (hrn : r < n)
    (heq : ∀ i (hi : i < r), (B (v' ⟨i, by lia⟩) (v' ⟨i, by lia⟩)).natDegree =
      (B (v ⟨i, by lia⟩) (v ⟨i, by lia⟩)).natDegree)
    (hlt : ∀ hk : r < k, (B (v' ⟨r, hrk'⟩) (v' ⟨r, hrk'⟩)).natDegree <
      (B (v ⟨r, hk⟩) (v ⟨r, hk⟩)).natDegree) :
    toLex (paddedDegrees B v' n) < toLex (paddedDegrees B v n) := by
  refine ⟨⟨r, hrn⟩, fun j hj ↦ ?_, ?_⟩
  · have hj' : j.val < r := hj
    change paddedDegrees B v' n j = paddedDegrees B v n j
    rw [paddedDegrees_of_lt _ (by lia), paddedDegrees_of_lt _ (by lia)]
    exact_mod_cast heq j hj'
  · change paddedDegrees B v' n ⟨r, hrn⟩ < paddedDegrees B v n ⟨r, hrn⟩
    rw [paddedDegrees_of_lt _ hrk']
    by_cases hk : r < k
    · rw [paddedDegrees_of_lt _ hk]
      exact_mod_cast hlt hk
    · rw [paddedDegrees_of_le _ (not_lt.1 hk)]
      exact WithTop.coe_lt_top _

/-- The descent of Knus VII (2.2.1), by well-founded induction on `paddedDegrees`: a basis
`b : Basis (Fin k ⊕ J) K[X] M` whose prefix `b ∘ Sum.inl` has dominant diagonal with nondecreasing
diagonal degrees can be turned into a basis with dominant diagonal, or into a basis with an
isotropic vector. -/
private theorem exists_basis_isDominant_or_apply_self_eq_zero_aux [Module.Free K[X] M]
    [Module.Finite K[X] M] (hB : B.IsSymm) (hσ : ∀ p : K[X], (σ p).degree = p.degree)
    (μ : Lex (Fin (finrank K[X] M) → ℕ∞)) :
    ∀ (k : ℕ) (J : Type) [Finite J] (b : Basis (Fin k ⊕ J) K[X] M),
      B.IsDominant (b ∘ Sum.inl) →
      Monotone (fun i ↦ (B (b (Sum.inl i)) (b (Sum.inl i))).natDegree) →
      toLex (paddedDegrees B (b ∘ Sum.inl) (finrank K[X] M)) = μ →
      ∃ (n : ℕ) (b : Basis (Fin n) K[X] M), B.IsDominant b ∨ ∃ i, B (b i) (b i) = 0 := by
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
  intro k J _ b hv hmono hμ
  classical
  cases nonempty_fintype J
  subst hμ
  have hcard : finrank K[X] M = k + Fintype.card J := by
    rw [finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin]
  cases isEmpty_or_nonempty J with
  | inl hJ =>
    refine ⟨k, b.reindex (Equiv.sumEmpty (Fin k) J), Or.inl ?_⟩
    convert hv using 1
    ext i
    simp [Basis.reindex_apply]
  | inr hJ =>
    obtain ⟨j₀⟩ := hJ
    set v : Fin k → M := b ∘ Sum.inl with hv_def
    obtain ⟨x, hx⟩ := hv.exists_forall_degree_apply_sub_lt (b (Sum.inr j₀))
    set w := b (Sum.inr j₀) - ∑ i, x i • v i with hw_def
    obtain ⟨b₁, hb₁, hb₁'⟩ :=
      b.exists_apply_eq_sub_sum (Sum.inr j₀) (Sum.elim x fun _ ↦ 0) (by simp)
    have hb₁w : b₁ (Sum.inr j₀) = w := by
      rw [hb₁, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, add_zero]
      rfl
    have hb₁v : ∀ i, b₁ (Sum.inl i) = v i := fun i ↦ hb₁' _ (by simp)
    by_cases hw : B w w = 0
    · refine ⟨_, b₁.reindex (Fintype.equivFin _), Or.inr ⟨Fintype.equivFin _ (Sum.inr j₀), ?_⟩⟩
      simp [Basis.reindex_apply, hb₁w, hw]
    · set δ := (B w w).natDegree with hδ
      have hex : ∃ r, r ≤ k ∧ ∀ i : Fin k, r ≤ i.val → δ < (B (v i) (v i)).natDegree :=
        ⟨k, le_rfl, fun i hi ↦ absurd i.isLt (not_lt.2 hi)⟩
      set r := Nat.find hex with hr_def
      have hrk : r ≤ k := (Nat.find_spec hex).1
      have hrgt : ∀ i : Fin k, r ≤ i.val → δ < (B (v i) (v i)).natDegree := (Nat.find_spec hex).2
      have hrle : ∀ i : Fin k, i.val < r → (B (v i) (v i)).natDegree ≤ δ := by
        intro i hi
        have h := Nat.find_min hex hi
        push Not at h
        obtain ⟨i', hii', hi'⟩ := h i.isLt.le
        exact (hmono (Fin.le_def.2 hii')).trans hi'
      have hrn : r < finrank K[X] M := by
        have := Fintype.card_pos_iff.2 ⟨j₀⟩
        lia
      -- the new basis
      let b₂ := b₁.reindex (Equiv.finSumInsert r hrk j₀).symm
      have hb₂ : ∀ y, b₂ y = b₁ (Equiv.finSumInsert r hrk j₀ y) := fun y ↦ by
        simp [b₂, Basis.reindex_apply]
      have hsnoc : b₂ ∘ Sum.inl = (Fin.snoc (v ∘ Fin.castLE hrk) w : Fin (r + 1) → M) := by
        funext i
        induction i using Fin.lastCases with
        | last => simp [hb₂, hb₁w]
        | cast i => simp [hb₂, hb₁v]
      have hcast : ∀ i : Fin r, (Fin.castLE hrk i).val < r := fun i ↦ i.isLt
      have hv' : B.IsDominant (b₂ ∘ Sum.inl) := by
        rw [hsnoc]
        refine IsDominant.snoc hB hσ (hv.comp (Fin.castLE hrk) fun i j h ↦ ?_) hw
          (fun i ↦ hx _) fun i ↦ hrle _ (hcast i)
        exact Fin.ext (by simpa [Fin.ext_iff] using h)
      have hmono' : Monotone fun i ↦ (B (b₂ (Sum.inl i)) (b₂ (Sum.inl i))).natDegree := by
        change Monotone ((fun m ↦ (B m m).natDegree) ∘ (b₂ ∘ Sum.inl))
        rw [hsnoc, Fin.comp_snoc]
        refine Fin.monotone_snoc (fun i j hij ↦ hmono ?_) fun i ↦ hrle _ (hcast i)
        exact Fin.le_def.2 hij
      have hlt : toLex (paddedDegrees B (b₂ ∘ Sum.inl) (finrank K[X] M)) <
          toLex (paddedDegrees B (b ∘ Sum.inl) (finrank K[X] M)) := by
        rw [hsnoc]
        refine paddedDegrees_lt hrk (Nat.lt_succ_self r) hrn (fun i hi ↦ ?_) fun hk ↦ ?_
        · have h1 : (⟨i, by lia⟩ : Fin (r + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
          rw [h1, Fin.snoc_castSucc]
          rfl
        · have h1 : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
          rw [h1, Fin.snoc_last]
          exact hrgt ⟨r, hk⟩ le_rfl
      exact ih _ hlt (r + 1) _ b₂ hv' hmono' rfl

variable [Module.Free K[X] M] [Module.Finite K[X] M]

/-- Knus VII (2.2.1): a symmetric sesquilinear form on a free `K[X]`-module of finite rank admits
a basis with dominant diagonal unless some basis contains an isotropic vector. -/
theorem exists_basis_isDominant_or_apply_self_eq_zero (hB : B.IsSymm)
    (hσ : ∀ p : K[X], (σ p).degree = p.degree) :
    ∃ (n : ℕ) (b : Basis (Fin n) K[X] M), B.IsDominant b ∨ ∃ i, B (b i) (b i) = 0 :=
  exists_basis_isDominant_or_apply_self_eq_zero_aux hB hσ _ 0 (Fin (finrank K[X] M))
    ((Module.finBasis K[X] M).reindex (Equiv.emptySum (Fin 0) _).symm)
    ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩ (fun i ↦ i.elim0) rfl

end LinearMap
