module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import ToMathlib.Algebra.DirectSum.Internal
public import ToMathlib.Algebra.DirectSum.Module
public import ToMathlib.NumberTheory.FunctionField.BasePointFree

@[expose] public section

/-!
# The section ring of a divisor

Destined for a new file `Mathlib/NumberTheory/FunctionField/SectionRing.lean`; being a new file
it costs no import of an existing one.

The **section ring** of a divisor `A` is the graded `k`-algebra `R(A) = ⨁ₘ L(mA)`. It is
realised here *inside* `F[X]`, as the subalgebra of polynomials whose `m`-th coefficient lies in
`L(mA)` — so the grading is by the degree of a monomial, multiplication is multiplication of
polynomials, and `R(A)` is a domain because `F[X]` is one. Nothing is lost: the graded pieces of
that subalgebra are the `L(mA)` with the variable recording the degree. A homogeneous element
of degree `m` is `FunctionField.sectionMonomial k A m hc = c Xᵐ` for a section `c` of `mA`; a
section `s` of `A` becomes one of degree one through `FunctionField.riemannRochSpace_one_smul`.
-/

open Polynomial

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

/-! ### The graded pieces -/

variable (k) in
/-- The `m`-th graded piece of the section ring of `A`: the monomials `c Xᵐ` with `c ∈ L(mA)`,
a copy of `L(mA)` inside `F[X]`. -/
noncomputable def sectionSubmodule (A : Divisor k F) (m : ℕ) : Submodule k F[X] :=
  (riemannRochSpace k (m • A)).map ((monomial m : F →ₗ[F] F[X]).restrictScalars k)

theorem mem_sectionSubmodule {A : Divisor k F} {m : ℕ} {q : F[X]} :
    q ∈ sectionSubmodule k A m ↔ ∃ c ∈ riemannRochSpace k (m • A), monomial m c = q :=
  Iff.rfl

theorem monomial_mem_sectionSubmodule {A : Divisor k F} {m : ℕ} {c : F}
    (hc : c ∈ riemannRochSpace k (m • A)) : monomial m c ∈ sectionSubmodule k A m :=
  ⟨c, hc, rfl⟩

/-- Sections of multiples of one divisor multiply: `L(iA) · L(jA) ⊆ L((i + j)A)`. -/
theorem mul_mem_riemannRochSpace_nsmul {A : Divisor k F} {i j : ℕ} {c d : F}
    (hc : c ∈ riemannRochSpace k (i • A)) (hd : d ∈ riemannRochSpace k (j • A)) :
    c * d ∈ riemannRochSpace k ((i + j) • A) := by
  rw [add_smul]
  exact mul_mem_riemannRochSpace hc hd

/-- `c ∈ L(mA)` gives `cⁿ ∈ L(mnA)`. -/
theorem pow_mem_riemannRochSpace_nsmul {A : Divisor k F} {m : ℕ} {c : F}
    (hc : c ∈ riemannRochSpace k (m • A)) : ∀ n : ℕ, c ^ n ∈ riemannRochSpace k ((m * n) • A)
  | 0 => by
    rw [pow_zero, mul_zero, zero_smul]
    exact one_mem_riemannRochSpace le_rfl
  | n + 1 => by
    rw [pow_succ, mul_add_one]
    exact mul_mem_riemannRochSpace_nsmul (pow_mem_riemannRochSpace_nsmul hc n) hc

instance (A : Divisor k F) : SetLike.GradedMonoid (sectionSubmodule k A) where
  one_mem := by
    refine ⟨1, ?_, by simp⟩
    rw [zero_smul]
    exact one_mem_riemannRochSpace le_rfl
  mul_mem := by
    rintro i j _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨c * d, mul_mem_riemannRochSpace_nsmul hc hd,
      by simp only [LinearMap.coe_restrictScalars, monomial_mul_monomial]⟩

/-- The graded pieces are independent: they consist of monomials of pairwise distinct degrees. -/
theorem iSupIndep_sectionSubmodule (A : Divisor k F) : iSupIndep (sectionSubmodule k A) := by
  refine fun m ↦ Submodule.disjoint_def.2 fun q hqm hqsup ↦ ?_
  have hker : (⨆ (j) (_ : j ≠ m), sectionSubmodule k A j)
      ≤ LinearMap.ker ((lcoeff F m).restrictScalars k) := by
    refine iSup₂_le fun j hj ↦ ?_
    rintro _ ⟨d, -, rfl⟩
    simp [LinearMap.mem_ker, coeff_monomial, hj]
  obtain ⟨c, -, rfl⟩ := hqm
  have := hker hqsup
  simp only [LinearMap.mem_ker, LinearMap.coe_restrictScalars, lcoeff_apply,
    coeff_monomial, ite_true] at this
  simp [this]

/-! ### The section ring -/

theorem mul_mem_iSup_sectionSubmodule (A : Divisor k F) {x y : F[X]}
    (hx : x ∈ ⨆ m, sectionSubmodule k A m) (hy : y ∈ ⨆ m, sectionSubmodule k A m) :
    x * y ∈ ⨆ m, sectionSubmodule k A m := by
  have hle : (⨆ m, sectionSubmodule k A m) * (⨆ n, sectionSubmodule k A n)
      ≤ ⨆ m, sectionSubmodule k A m := by
    rw [Submodule.iSup_mul]
    refine iSup_le fun i ↦ ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun j ↦ le_trans (Submodule.mul_le.2 fun a ha b hb ↦ ?_)
      (le_iSup (sectionSubmodule k A) (i + j))
    exact SetLike.mul_mem_graded ha hb
  exact hle (Submodule.mul_mem_mul hx hy)

variable (k) in
/-- **The section ring** `R(A) = ⨁ₘ L(mA)` of a divisor, as the `k`-subalgebra of `F[X]`
spanned by the monomials `c Xᵐ` with `c ∈ L(mA)`. -/
noncomputable def sectionAlgebra (A : Divisor k F) : Subalgebra k F[X] :=
  (⨆ m, sectionSubmodule k A m).toSubalgebra
    (le_iSup (sectionSubmodule k A) 0 (SetLike.one_mem_graded _))
    fun _ _ ↦ mul_mem_iSup_sectionSubmodule A

theorem toSubmodule_sectionAlgebra (A : Divisor k F) :
    Subalgebra.toSubmodule (sectionAlgebra k A) = ⨆ m, sectionSubmodule k A m :=
  Submodule.toSubalgebra_toSubmodule _ _ _

theorem sectionSubmodule_le_sectionAlgebra (A : Divisor k F) (m : ℕ) :
    sectionSubmodule k A m ≤ Subalgebra.toSubmodule (sectionAlgebra k A) :=
  (toSubmodule_sectionAlgebra A).ge.trans' (le_iSup (sectionSubmodule k A) m)

/-- **`R(A)` is the set of polynomials whose `m`-th coefficient is a section of `mA`.** -/
theorem mem_sectionAlgebra_iff {A : Divisor k F} {q : F[X]} :
    q ∈ sectionAlgebra k A ↔ ∀ m, q.coeff m ∈ riemannRochSpace k (m • A) := by
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_sectionAlgebra]
  refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
  · refine Submodule.iSup_induction
      (motive := fun x ↦ ∀ m, Polynomial.coeff x m ∈ riemannRochSpace k (m • A)) _ hq
      (fun n r hr m ↦ ?_) (fun m ↦ by simp)
      (fun a b ha hb m ↦ by rw [coeff_add]; exact Submodule.add_mem _ (ha m) (hb m))
    obtain ⟨c, hc, rfl⟩ := hr
    simp only [LinearMap.coe_restrictScalars, coeff_monomial]
    split_ifs with h
    · exact h ▸ hc
    · exact Submodule.zero_mem _
  · rw [q.as_sum_support]
    exact Submodule.sum_mem _ fun m _ ↦
      le_iSup (sectionSubmodule k A) m (monomial_mem_sectionSubmodule (hq m))

theorem coeff_mem_riemannRochSpace {A : Divisor k F} {q : F[X]}
    (hq : q ∈ sectionAlgebra k A) (m : ℕ) : q.coeff m ∈ riemannRochSpace k (m • A) :=
  mem_sectionAlgebra_iff.1 hq m

variable (k) in
/-- The grading of the section ring: `R(A)ₘ` is the copy of `L(mA)` inside it. -/
noncomputable def sectionGrading (A : Divisor k F) (m : ℕ) :
    Submodule k ↥(sectionAlgebra k A) :=
  (sectionSubmodule k A m).comap (Subalgebra.toSubmodule (sectionAlgebra k A)).subtype

@[simp]
theorem mem_sectionGrading {A : Divisor k F} {m : ℕ} {x : ↥(sectionAlgebra k A)} :
    x ∈ sectionGrading k A m ↔ (x : F[X]) ∈ sectionSubmodule k A m :=
  Iff.rfl

instance (A : Divisor k F) : SetLike.GradedMonoid (sectionGrading k A) where
  one_mem := SetLike.one_mem_graded (sectionSubmodule k A)
  mul_mem := @fun _ _ _ _ hx hy ↦ SetLike.mul_mem_graded (A := sectionSubmodule k A) hx hy

noncomputable instance (A : Divisor k F) : DirectSum.Decomposition (sectionGrading k A) :=
  (DirectSum.isInternal_comap_subtype_of_iSupIndep (iSupIndep_sectionSubmodule A)
    (toSubmodule_sectionAlgebra A).symm).chooseDecomposition _

noncomputable instance (A : Divisor k F) : GradedAlgebra (sectionGrading k A) where

variable (k) in
/-- **The `m`-th graded piece of the section ring is `L(mA)`**: the grading is by the degree of
the monomial, and the coefficient runs over the Riemann–Roch space. -/
noncomputable def sectionGradingEquiv (A : Divisor k F) (m : ℕ) :
    ↥(sectionGrading k A m) ≃ₗ[k] ↥(riemannRochSpace k (m • A)) :=
  (Submodule.comapSubtypeEquivOfLe (sectionSubmodule_le_sectionAlgebra A m)).trans
    (Submodule.equivMapOfInjective ((monomial m : F →ₗ[F] F[X]).restrictScalars k)
      (Polynomial.monomial_injective m) _).symm

theorem finrank_sectionGrading (A : Divisor k F) (m : ℕ) :
    Module.finrank k ↥(sectionGrading k A m) = riemannRochDim k (m • A) :=
  (sectionGradingEquiv k A m).finrank_eq

/-- **The graded component of an element of the section ring is its monomial of that degree.**
`DirectSum.Decomposition` is produced from `DirectSum.IsInternal` and is therefore opaque; this
is the lemma that makes it computable, and every statement about homogeneous ideals of `R(A)`
goes through it. -/
theorem coe_decompose_sectionGrading (A : Divisor k F) (x : ↥(sectionAlgebra k A)) (m : ℕ) :
    ((DirectSum.decompose (sectionGrading k A) x m : ↥(sectionAlgebra k A)) : F[X])
      = monomial m ((x : F[X]).coeff m) := by
  classical
  set comp : ∀ n : ℕ, ↥(sectionGrading k A n) := fun n ↦
    ⟨⟨monomial n ((x : F[X]).coeff n), sectionSubmodule_le_sectionAlgebra A n
        (monomial_mem_sectionSubmodule (coeff_mem_riemannRochSpace x.2 n))⟩,
      monomial_mem_sectionSubmodule (coeff_mem_riemannRochSpace x.2 n)⟩ with hcomp
  have hcoe : ∀ n, ((comp n : ↥(sectionAlgebra k A)) : F[X]) = monomial n ((x : F[X]).coeff n) :=
    fun _ ↦ rfl
  have key : DirectSum.decompose (sectionGrading k A) x
      = ∑ n ∈ (x : F[X]).support, DirectSum.of _ n (comp n) := by
    refine (Equiv.eq_symm_apply _).1 (Subtype.ext ?_).symm
    change ((DirectSum.coeAddMonoidHom (sectionGrading k A)
      (∑ n ∈ (x : F[X]).support, DirectSum.of _ n (comp n)) : ↥(sectionAlgebra k A)) : F[X])
        = (x : F[X])
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of, AddSubmonoidClass.coe_finsetSum, hcoe]
    exact (x : F[X]).as_sum_support.symm
  have hne : ∀ n : ℕ, n ≠ m →
      (DirectSum.of (fun n ↦ ↥(sectionGrading k A n)) n (comp n)) m = 0 := by
    intro n hn
    exact DirectSum.of_eq_of_ne (β := fun n ↦ ↥(sectionGrading k A n)) n m (comp n) (Ne.symm hn)
  rw [key, DFinsupp.finsetSum_apply]
  by_cases hm : m ∈ (x : F[X]).support
  · rw [Finset.sum_eq_single m (fun n _ hn ↦ hne n hn) (fun h ↦ absurd hm h),
      DirectSum.of_eq_same]
  · rw [Finset.sum_eq_zero fun n hn ↦ hne n fun h ↦ hm (h ▸ hn)]
    rw [Polynomial.notMem_support_iff.1 hm, map_zero]
    rfl

/-! ### Homogeneous elements -/

/-- The sections of `1 • A` are those of `A`; stated as an equality so that a section `s` of `A`
becomes one of degree one as the term `(riemannRochSpace_one_smul A).ge hs`. Not `@[simp]`:
`one_smul` already simplifies the left-hand side. -/
theorem riemannRochSpace_one_smul (A : Divisor k F) :
    riemannRochSpace k ((1 : ℕ) • A) = riemannRochSpace k A := by
  rw [one_smul]

variable (k) in
/-- **The homogeneous element `c Xᵐ` of the section ring**, for a section `c` of `mA`. Every
homogeneous element of degree `m` is one (`FunctionField.eq_sectionMonomial_of_mem`). -/
noncomputable def sectionMonomial (A : Divisor k F) (m : ℕ) {c : F}
    (hc : c ∈ riemannRochSpace k (m • A)) : ↥(sectionAlgebra k A) :=
  ⟨monomial m c, sectionSubmodule_le_sectionAlgebra A m (monomial_mem_sectionSubmodule hc)⟩

@[simp]
theorem coe_sectionMonomial {A : Divisor k F} {m : ℕ} {c : F}
    (hc : c ∈ riemannRochSpace k (m • A)) : (sectionMonomial k A m hc : F[X]) = monomial m c :=
  rfl

theorem sectionMonomial_mem_sectionGrading {A : Divisor k F} {m : ℕ} {c : F}
    (hc : c ∈ riemannRochSpace k (m • A)) : sectionMonomial k A m hc ∈ sectionGrading k A m :=
  monomial_mem_sectionSubmodule hc

theorem sectionMonomial_inj {A : Divisor k F} {m : ℕ} {c d : F}
    (hc : c ∈ riemannRochSpace k (m • A)) (hd : d ∈ riemannRochSpace k (m • A)) :
    sectionMonomial k A m hc = sectionMonomial k A m hd ↔ c = d := by
  rw [Subtype.ext_iff, coe_sectionMonomial, coe_sectionMonomial,
    (Polynomial.monomial_injective m).eq_iff]

@[simp]
theorem sectionMonomial_eq_zero_iff {A : Divisor k F} {m : ℕ} {c : F}
    (hc : c ∈ riemannRochSpace k (m • A)) : sectionMonomial k A m hc = 0 ↔ c = 0 := by
  rw [Subtype.ext_iff, coe_sectionMonomial, ZeroMemClass.coe_zero, monomial_eq_zero_iff]

theorem sectionMonomial_zero_one {A : Divisor k F} (h : (1 : F) ∈ riemannRochSpace k (0 • A)) :
    sectionMonomial k A 0 h = 1 :=
  Subtype.ext (by simp)

theorem sectionMonomial_add {A : Divisor k F} {m : ℕ} {c d : F}
    (hc : c ∈ riemannRochSpace k (m • A)) (hd : d ∈ riemannRochSpace k (m • A)) :
    sectionMonomial k A m (Submodule.add_mem _ hc hd)
      = sectionMonomial k A m hc + sectionMonomial k A m hd :=
  Subtype.ext (by simp)

theorem sectionMonomial_mul {A : Divisor k F} {i j : ℕ} {c d : F}
    (hc : c ∈ riemannRochSpace k (i • A)) (hd : d ∈ riemannRochSpace k (j • A)) :
    sectionMonomial k A i hc * sectionMonomial k A j hd
      = sectionMonomial k A (i + j) (mul_mem_riemannRochSpace_nsmul hc hd) :=
  Subtype.ext (by simp [monomial_mul_monomial])

theorem sectionMonomial_pow {A : Divisor k F} {m : ℕ} {c : F}
    (hc : c ∈ riemannRochSpace k (m • A)) (n : ℕ) :
    sectionMonomial k A m hc ^ n
      = sectionMonomial k A (m * n) (pow_mem_riemannRochSpace_nsmul hc n) :=
  Subtype.ext (by simp [monomial_pow])

/-- **A homogeneous element of degree `m` is the monomial of its `m`-th coefficient.** -/
theorem eq_sectionMonomial_of_mem {A : Divisor k F} {m : ℕ} {x : ↥(sectionAlgebra k A)}
    (hx : x ∈ sectionGrading k A m) :
    x = sectionMonomial k A m (coeff_mem_riemannRochSpace x.2 m) := by
  obtain ⟨c, -, hc⟩ := hx
  have hc' : monomial m c = (x : F[X]) := hc
  refine Subtype.ext ?_
  rw [coe_sectionMonomial, ← hc']
  simp

/-- The graded components of an element of the section ring, as homogeneous elements. -/
theorem decompose_sectionGrading_eq (A : Divisor k F) (x : ↥(sectionAlgebra k A)) (m : ℕ) :
    (DirectSum.decompose (sectionGrading k A) x m : ↥(sectionAlgebra k A))
      = sectionMonomial k A m (coeff_mem_riemannRochSpace x.2 m) :=
  Subtype.ext (coe_decompose_sectionGrading A x m)

/-! ### The degree-zero part, and finite generation -/

variable [CharZero k] [IsAlgClosed k]

/-- The degree-zero piece of the section ring is the field of constants. -/
@[simp]
theorem sectionSubmodule_zero (A : Divisor k F) : sectionSubmodule k A 0 = 1 := by
  refine le_antisymm ?_ (Submodule.one_le.2 (SetLike.one_mem_graded _))
  rintro _ ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, zero_smul, riemannRochSpace_zero_eq_one, Submodule.mem_one] at hc
  obtain ⟨a, rfl⟩ := hc
  exact Submodule.mem_one.2 ⟨a, by simp [Polynomial.algebraMap_apply]⟩

/-- **The graded pieces above degree two are products**: this is projective normality
(`FunctionField.riemannRochSpace_mul_eq_of_le_deg`) read in the section ring, and it is what
makes `R(A)` generated in degrees one and two. -/
theorem sectionSubmodule_succ_le_mul {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) {m : ℕ} (hm : 2 ≤ m) :
    sectionSubmodule k A (m + 1) ≤ sectionSubmodule k A 1 * sectionSubmodule k A m := by
  have hg : 0 ≤ genus k F := genus_nonneg
  have hm' : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hdegA : (0 : ℤ) ≤ Divisor.deg A := by lia
  have hsmul : ∀ n : ℕ, Divisor.deg (n • A) = n * Divisor.deg A := fun n ↦ by
    rw [map_nsmul, nsmul_eq_mul]
  have hdeg : Divisor.deg (1 • A) + 2 * genus k F - 1 ≤ Divisor.deg (m • A) := by
    rw [hsmul, hsmul]
    -- `deg A ≤ 2 · deg A ≤ m · deg A`; the second step is nonlinear, so it is a `have`
    have hkey : (2 : ℤ) * Divisor.deg A ≤ (m : ℤ) * Divisor.deg A :=
      mul_le_mul_of_nonneg_right hm' hdegA
    push_cast
    lia
  have hnorm := riemannRochSpace_mul_eq_of_le_deg (A := 1 • A) (D := m • A) (by rw [hsmul]; lia)
    hdeg
  have hadd : (m + 1) • A = 1 • A + m • A := by rw [one_smul, succ_nsmul, add_comm]
  rintro _ ⟨c, hc, rfl⟩
  rw [hadd, ← hnorm] at hc
  refine Submodule.map_le_iff_le_comap.2 (Submodule.mul_le.2 fun a ha b hb ↦ ?_) ⟨c, hc, rfl⟩
  simp only [Submodule.mem_comap, LinearMap.coe_restrictScalars]
  rw [show m + 1 = 1 + m from by lia, ← monomial_mul_monomial]
  exact Submodule.mul_mem_mul (monomial_mem_sectionSubmodule ha) (monomial_mem_sectionSubmodule hb)

/-- **The section ring of a divisor of degree at least `2g + 1` is a finitely generated
`k`-algebra**, generated in degrees one and two. Degree one is not claimed: the pencil trick
gives `L(A) · L(mA) = L((m+1)A)` only for `m ≥ 2`, and `L(A)² = L(2A)`, which does hold in this
range (Castelnuovo–Mattuck–Mumford), needs more than one pencil. -/
theorem fg_sectionAlgebra {A : Divisor k F} (hA : 2 * genus k F + 1 ≤ Divisor.deg A) :
    (sectionAlgebra k A).FG := by
  classical
  obtain ⟨t₁, ht₁⟩ :=
    (Submodule.fg_iff_finiteDimensional (riemannRochSpace k (1 • A))).2 inferInstance
  obtain ⟨t₂, ht₂⟩ :=
    (Submodule.fg_iff_finiteDimensional (riemannRochSpace k (2 • A))).2 inferInstance
  set t : Finset F[X] := t₁.image (monomial 1) ∪ t₂.image (monomial 2) with ht
  set T : Subalgebra k F[X] := Algebra.adjoin k (t : Set F[X]) with hT
  have hgen : ∀ i ∈ ({1, 2} : Finset ℕ), sectionSubmodule k A i ≤ Subalgebra.toSubmodule T := by
    intro i hi
    have hsub : ∀ (u : Finset F), Submodule.span k (u : Set F) = riemannRochSpace k (i • A) →
        (u.image (monomial i) : Finset F[X]) ⊆ t → sectionSubmodule k A i
          ≤ Subalgebra.toSubmodule T := by
      intro u hu hut
      rw [sectionSubmodule, ← hu, Submodule.map_span]
      refine Submodule.span_le.2 fun x hx ↦ ?_
      obtain ⟨c, hc, rfl⟩ := hx
      exact Algebra.subset_adjoin (hut (Finset.mem_image.2 ⟨c, hc, rfl⟩))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hsub t₁ ht₁ (by rw [ht]; exact Finset.subset_union_left)
    · exact hsub t₂ ht₂ (by rw [ht]; exact Finset.subset_union_right)
  have key : ∀ m, sectionSubmodule k A m ≤ Subalgebra.toSubmodule T := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m, ih with
      | 0, _ => rw [sectionSubmodule_zero]; exact Submodule.one_le.2 T.one_mem
      | 1, _ => exact hgen 1 (by decide)
      | 2, _ => exact hgen 2 (by decide)
      | (n + 3), ih =>
        refine le_trans (sectionSubmodule_succ_le_mul hA (m := n + 2) (by lia)) ?_
        refine Submodule.mul_le.2 fun a ha b hb ↦ T.mul_mem ?_ ?_
        · exact ih 1 (by lia) ha
        · exact ih (n + 2) (by lia) hb
  refine ⟨t, le_antisymm (Algebra.adjoin_le fun x hx ↦ ?_) ?_⟩
  · rw [ht, Finset.coe_union] at hx
    rcases hx with hx | hx <;> rw [Finset.coe_image] at hx <;> obtain ⟨c, hc, rfl⟩ := hx
    · exact sectionSubmodule_le_sectionAlgebra A 1
        (monomial_mem_sectionSubmodule (ht₁ ▸ Submodule.subset_span hc))
    · exact sectionSubmodule_le_sectionAlgebra A 2
        (monomial_mem_sectionSubmodule (ht₂ ▸ Submodule.subset_span hc))
  · intro x hx
    rw [← Subalgebra.mem_toSubmodule, toSubmodule_sectionAlgebra] at hx
    exact iSup_le key hx

/-- The section ring of a divisor of degree at least `2g + 1` is a finitely generated
`k`-algebra. -/
theorem finiteType_sectionAlgebra {A : Divisor k F} (hA : 2 * genus k F + 1 ≤ Divisor.deg A) :
    Algebra.FiniteType k ↥(sectionAlgebra k A) :=
  ⟨(Subalgebra.fg_top _).2 (fg_sectionAlgebra hA)⟩

/-- **`R(A)₀ = k`**: the degree-zero part of the section ring is the field of constants. -/
theorem sectionGrading_zero (A : Divisor k F) : sectionGrading k A 0 = 1 := by
  ext x
  rw [mem_sectionGrading, sectionSubmodule_zero, Submodule.mem_one, Submodule.mem_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, Subtype.ext (by simpa using ha)⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  rw [← ha]
  simp

/-- The constants exhaust the degree-zero part of the section ring. -/
theorem bijective_algebraMap_sectionGrading_zero (A : Divisor k F) :
    Function.Bijective (algebraMap k ↥(sectionGrading k A 0)) := by
  refine ⟨fun a b hab ↦ ?_, fun x ↦ ?_⟩
  · refine (algebraMap k ↥(sectionAlgebra k A)).injective ?_
    have h := congrArg Subtype.val hab
    rwa [SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap] at h
  · have hx : (x : ↥(sectionAlgebra k A)) ∈ (1 : Submodule k ↥(sectionAlgebra k A)) := by
      rw [← sectionGrading_zero A]; exact x.2
    obtain ⟨a, ha⟩ := Submodule.mem_one.1 hx
    exact ⟨a, Subtype.ext ((SetLike.GradeZero.coe_algebraMap (sectionGrading k A) a).trans ha)⟩

variable (k) in
/-- **`R(A)₀ = k`** as an isomorphism of `k`-algebras: this is what turns
`AlgebraicGeometry.Proj.toSpecZero` into a morphism to `Spec k`. -/
noncomputable def sectionGradingZeroEquiv (A : Divisor k F) :
    k ≃ₐ[k] ↥(sectionGrading k A 0) :=
  AlgEquiv.ofBijective (Algebra.ofId k _) (bijective_algebraMap_sectionGrading_zero A)

@[simp]
theorem coe_sectionGradingZeroEquiv (A : Divisor k F) (a : k) :
    ((sectionGradingZeroEquiv k A a : ↥(sectionGrading k A 0)) : ↥(sectionAlgebra k A))
      = algebraMap k _ a :=
  SetLike.GradeZero.coe_algebraMap (sectionGrading k A) a

/-! ### The function field -/

omit [IsAlgClosed k] in
/-- **The function field of the section ring is `F`**: as soon as `A` has positive degree, every
element of `F` is a ratio `d / c` of two sections of the same multiple `mA`, that is, a ratio of
two elements of `R(A)` of the same degree. -/
theorem exists_div_eq_of_deg_pos {A : Divisor k F} (hA : 0 < Divisor.deg A) (h : F) :
    ∃ m : ℕ, ∃ c ∈ riemannRochSpace k (m • A), ∃ d ∈ riemannRochSpace k (m • A),
      c ≠ 0 ∧ d / c = h := by
  rcases eq_or_ne h 0 with rfl | h0
  · exact ⟨0, 1, one_mem_riemannRochSpace (by simp), 0, Submodule.zero_mem _, one_ne_zero, by simp⟩
  have hA1 : (1 : ℤ) ≤ Divisor.deg A := hA
  set P : Divisor k F := poleDivisor k h with hP
  set m : ℕ := (genus k F + Divisor.deg P).toNat with hm
  have hmle : genus k F + Divisor.deg P ≤ (m : ℤ) := Int.self_le_toNat _
  have hdeg : genus k F ≤ Divisor.deg (m • A - P) := by
    have : (m : ℤ) * 1 ≤ (m : ℤ) * Divisor.deg A :=
      mul_le_mul_of_nonneg_left hA1 (Int.natCast_nonneg m)
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    lia
  have hpos : 0 < riemannRochDim k (m • A - P) := by
    have := riemann (m • A - P)
    lia
  have hne : riemannRochSpace k (m • A - P) ≠ ⊥ := fun hbot ↦ by
    rw [riemannRochDim_def, hbot, _root_.finrank_bot] at hpos; lia
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hne
  have hsub : riemannRochSpace k (m • A - P) ≤ riemannRochSpace k (m • A) :=
    riemannRochSpace_mono (by
      refine Finsupp.le_def.2 fun q ↦ ?_
      have hPq : (0 : ℤ) ≤ P q := by rw [hP, poleDivisor_apply]; exact le_max_right _ _
      simp only [Finsupp.sub_apply]
      lia)
  refine ⟨m, c, hsub hc, h * c, ?_, hc0, by field_simp⟩
  refine (mem_riemannRochSpace_iff_of_ne_zero (mul_ne_zero h0 hc0)).2 fun q ↦ ?_
  have h1 := (mem_riemannRochSpace_iff_of_ne_zero hc0).1 hc q
  have h2 : -q.ord h ≤ P q := by rw [hP, poleDivisor_apply]; exact le_max_left _ _
  rw [q.ord_mul h0 hc0]
  simp only [Finsupp.sub_apply] at h1
  lia

/-- The section ring of a divisor of degree at least `2g + 1` is of finite type over its own
degree-zero part, which is what `AlgebraicGeometry.Proj.toSpecZero` needs for properness. -/
theorem finiteType_sectionGrading_zero {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) :
    Algebra.FiniteType ↥(sectionGrading k A 0) ↥(sectionAlgebra k A) :=
  have := finiteType_sectionAlgebra hA
  Algebra.FiniteType.of_restrictScalars_finiteType k _ _

end FunctionField
