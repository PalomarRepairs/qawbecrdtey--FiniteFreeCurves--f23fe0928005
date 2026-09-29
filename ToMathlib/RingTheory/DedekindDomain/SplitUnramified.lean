module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Localization.NormTrace
public import ToMathlib.RingTheory.DedekindDomain.Different
public import ToMathlib.RingTheory.Polynomial.Vieta
public import ToMathlib.RingTheory.Trace.Basic

@[expose] public section

/-!
# A prime over which the extension splits is unramified

In the AKLB setting — `A` a principal ideal domain with fraction field `K`, `L | K` finite and
separable, `B` the integral closure of `A` in `L` — let `π` be a prime element of `A` and let
`O` be a local ring "completing `A` at `π`": an integrally closed domain with fraction field `F`,
receiving `A` in such a way that `π` stays prime, that divisibility by powers of `π` is
reflected, and that the residue field does not grow. If every minimal polynomial of `L | K`
splits in `F` — the concrete case is `A = k[x]`, `O = k⟦x⟧`, `F = k⸨x⸩` and a polynomial all of
whose roots are Laurent series — then no prime of `B` over `π` divides the different ideal
(`not_dvd_differentIdeal_of_splits`); by `not_dvd_differentIdeal_iff` those primes are exactly
the unramified ones.

This is the elementary half of the local-global principle for ramification: the decomposition
`L ⊗_K K_v ≅ ∏_w L_w`, which Mathlib does not have, is replaced by the `n` embeddings
`L → F` that the splitting provides, and the "completion" `O` enters only through the four
hypotheses above.

* `IsIntegralClosure.dvd_of_forall_algHom_dvd`: if every embedding of `L` into `F` sends `b ∈ B`
  into `π O`, then `π` divides `b` in `B`. This is where `B` being the *full* integral closure
  is used: the minimal polynomial of `b` splits in `F` with all its roots in `π O`, so its
  coefficients lie in the right powers of `π` and `b / π` is again integral.
* `not_dvd_differentIdeal_of_splits`: the discriminant of an `A`-basis of `B` is a square of a
  determinant over `O`, and that determinant is invertible modulo `π` by the previous lemma; the
  discriminant lies in the different (`algebraMap_discr_mem_differentIdeal`), so the different is
  not contained in any prime over `π`.

Destined for a new file of Mathlib, say `Mathlib/RingTheory/DedekindDomain/SplitUnramified.lean`.
It is not part of `Mathlib/RingTheory/DedekindDomain/Different.lean` because it needs
`Mathlib/RingTheory/Polynomial/Vieta.lean`, which that file does not import.
-/

open Polynomial Algebra Module
open scoped nonZeroDivisors

section SplitUnramified

variable {A K L B O F : Type*}
variable [CommRing A] [IsDomain A] [Field K] [Field L] [CommRing B]
variable [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
variable [Algebra A B] [Algebra B L] [IsScalarTower A B L] [IsIntegralClosure B A L]
variable [CommRing O] [IsDomain O] [Field F] [Algebra O F] [IsFractionRing O F]
variable [Algebra A O] [Algebra A F] [IsScalarTower A O F] [Algebra K F] [IsScalarTower A K F]

/-- An element of the integral closure all of whose conjugates in `F` are divisible by `π` is
itself divisible by `π`. The hypothesis `hπdvd` says that `A → O` reflects divisibility by the
powers of `π`; `hsplit` says that `F` contains all the conjugates. -/
theorem IsIntegralClosure.dvd_of_forall_algHom_dvd [IsIntegrallyClosed A] [FiniteDimensional K L]
    (hsplit : ∀ x : L, ((minpoly K x).map (algebraMap K F)).Splits) {π : A} (hπ0 : π ≠ 0)
    (hπdvd : ∀ (c : A) (i : ℕ), (algebraMap A O π) ^ i ∣ algebraMap A O c → π ^ i ∣ c)
    {b : B} (hb : ∀ σ : L →ₐ[K] F, ∃ z : O,
      σ (algebraMap B L b) = algebraMap A F π * algebraMap O F z) :
    algebraMap A B π ∣ b := by
  classical
  set x : L := algebraMap B L b with hx
  have hxi : IsIntegral A x := (IsIntegralClosure.isIntegral A L b).algebraMap
  set m : A[X] := minpoly A x
  have hmm : m.Monic := minpoly.monic hxi
  have hmK : m.map (algebraMap A K) = minpoly K x :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' K hxi).symm
  have hmF : m.map (algebraMap A F) = (minpoly K x).map (algebraMap K F) := by
    rw [← hmK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hmFm : (m.map (algebraMap A F)).Monic := hmm.map _
  have hmFs : (m.map (algebraMap A F)).Splits := hmF ▸ hsplit x
  -- every root of `m` in `F` is `π` times an element of `O`
  have hroot : ∀ w ∈ (m.map (algebraMap A F)).roots, ∃ z : O,
      w = algebraMap A F π * algebraMap O F z := by
    intro w hw
    have hw0 : aeval w (minpoly K x) = 0 := by
      rw [aeval_def, ← eval_map, ← hmF]
      exact isRoot_of_mem_roots hw
    obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (K := F) (fun s ↦ ⟨IsIntegral.of_finite K s, hsplit s⟩) hw0
    obtain ⟨z, hz⟩ := hb σ
    exact ⟨z, by rw [← hσ, hz]⟩
  -- pull the roots back to `O`
  have hOF : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  set g : F → O := Function.invFun (algebraMap O F)
  have hgleft : Function.LeftInverse g (algebraMap O F) := Function.leftInverse_invFun hOF
  set ws : Multiset O := (m.map (algebraMap A F)).roots.map g with hws
  have hwsdvd : ∀ z ∈ ws, z ∈ Ideal.span {algebraMap A O π} := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨u, hu⟩ := hroot w hw
    have hmem : w = algebraMap O F (algebraMap A O π * u) := by
      rw [hu, map_mul, ← IsScalarTower.algebraMap_apply]
    rw [hmem, hgleft, Ideal.mem_span_singleton]
    exact Dvd.intro u rfl
  have hwsmap : ws.map (algebraMap O F) = (m.map (algebraMap A F)).roots := by
    rw [hws, Multiset.map_map]
    refine (Multiset.map_congr rfl fun w hw ↦ ?_).trans (Multiset.map_id _)
    obtain ⟨u, hu⟩ := hroot w hw
    have hmem : w = algebraMap O F (algebraMap A O π * u) := by
      rw [hu, map_mul, ← IsScalarTower.algebraMap_apply]
    change algebraMap O F (g w) = w
    rw [hmem, hgleft]
  have hmO : m.map (algebraMap A O) = (ws.map fun z ↦ X - C z).prod := by
    refine Polynomial.map_injective (algebraMap O F) hOF ?_
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_multiset_prod,
      Multiset.map_map, hmFs.eq_prod_roots_of_monic hmFm, ← hwsmap, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ ↦ by simp)
  -- so `π ^ (d - i)` divides the `i`-th coefficient of `m`
  have hcard : Multiset.card ws = m.natDegree := by
    rw [hws, Multiset.card_map, ← hmm.natDegree_map (algebraMap A F)]
    exact splits_iff_card_roots.1 hmFs
  have hdvd : ∀ i, π ^ (m.natDegree - i) ∣ m.coeff i := by
    intro i
    refine hπdvd _ _ ?_
    have h := Polynomial.coeff_prod_X_sub_C_mem_pow (Ideal.span {algebraMap A O π}) ws hwsdvd i
    rwa [← hmO, coeff_map, hcard, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  choose e he using hdvd
  set d := m.natDegree
  have hed : e d = 1 := by
    have h := he d
    rwa [Nat.sub_self, pow_zero, one_mul, hmm.coeff_natDegree, eq_comm] at h
  -- `q` is `m` with its roots divided by `π`
  set q : A[X] := ∑ i ∈ Finset.range (d + 1), C (e i) * X ^ i with hq
  have hqcoeff : ∀ j, q.coeff j = if j ≤ d then e j else 0 := by
    intro j
    rw [hq, finsetSum_coeff]
    simp [coeff_C_mul, coeff_X_pow]
  have hqd : q.coeff d = 1 := by rw [hqcoeff, ite_eq_left le_rfl, hed]
  have hqdeg : q.natDegree = d := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ ?_)
      (le_natDegree_of_ne_zero (by rw [hqd]; exact one_ne_zero))
    rw [hqcoeff, ite_eq_right (by lia)]
  have hqm : q.Monic := by rw [Monic, leadingCoeff, hqdeg, hqd]
  have hscale : q.scaleRoots π = m := by
    refine Polynomial.ext fun i ↦ ?_
    rw [coeff_scaleRoots, hqdeg, hqcoeff]
    rcases le_or_gt i d with hi | hi
    · rw [ite_eq_left hi, mul_comm, ← he i]
    · rw [ite_eq_right (by lia), zero_mul, coeff_eq_zero_of_natDegree_lt hi]
  -- hence `x / π` is integral over `A`, so it lies in `B`
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have hπL : algebraMap A L π ≠ 0 := fun h ↦ hπ0 (hAL (by rw [h, map_zero]))
  set y : L := x / algebraMap A L π with hy
  have hxy : algebraMap A L π * y = x := by rw [hy, mul_div_cancel₀ _ hπL]
  have heval : Polynomial.eval₂ (algebraMap A L) y q = 0 := by
    have h := Polynomial.scaleRoots_eval₂_mul (p := q) (algebraMap A L) y π
    rw [hscale, hxy, hqdeg, show Polynomial.eval₂ (algebraMap A L) x m = 0 by
      rw [← aeval_def]; exact minpoly.aeval A x] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ hπL)
  obtain ⟨c, hc⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).1 (⟨q, hqm, heval⟩ : IsIntegral A y)
  refine ⟨c, IsIntegralClosure.algebraMap_injective B A L ?_⟩
  rw [map_mul, ← IsScalarTower.algebraMap_apply, hc, hxy]

/-- **A prime over which the extension splits is unramified.** In the AKLB setting with `A` a
principal ideal domain, let `π` be a prime of `A` and `O` a "completion of `A` at `π`": a domain,
integrally closed in its fraction field `F`, in which `π` stays prime and maximal, has the same
residue field as in `A` (`hπres`) and reflects divisibility by its powers (`hπdvd`). If every
minimal polynomial of `L | K` splits in `F`, then no prime of `B` over `π` divides the different
ideal; equivalently (`not_dvd_differentIdeal_iff`) all of them are unramified. -/
theorem not_dvd_differentIdeal_of_splits [IsIntegrallyClosed A] [IsPrincipalIdealRing A]
    [IsIntegrallyClosed O] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsDedekindDomain B] [IsTorsionFree A B] [Module.Finite A B] [IsFractionRing B L]
    (hsplit : ∀ x : L, ((minpoly K x).map (algebraMap K F)).Splits)
    {π : A} (hπ0 : π ≠ 0) (hπmax : (Ideal.span {π} : Ideal A).IsMaximal)
    (hπprime : Prime (algebraMap A O π))
    (hπmax' : (Ideal.span {algebraMap A O π} : Ideal O).IsMaximal)
    (hπres : ∀ z : O, ∃ c : A, algebraMap A O π ∣ z - algebraMap A O c)
    (hπdvd : ∀ (c : A) (i : ℕ), (algebraMap A O π) ^ i ∣ algebraMap A O c → π ^ i ∣ c)
    (P : Ideal B) [P.IsPrime] (hP : algebraMap A B π ∈ P) :
    ¬ P ∣ differentIdeal A B := by
  classical
  have : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L :=
    IsIntegralClosure.isLocalization_of_isSeparable A K L B
  have : Module.Free A B := Module.free_of_finite_type_torsion_free'
  set ι := Module.Free.ChooseBasisIndex A B
  set bB : Basis ι A B := Module.Free.chooseBasis A B
  set bL : Basis ι K L := bB.localizationLocalization K A⁰ L with hbL
  set D : A := Algebra.discr A bB
  have hbLB : ∀ i, bL i = algebraMap B L (bB i) := fun i ↦ by
    rw [hbL, Basis.localizationLocalization_apply]
  have hDK : algebraMap A K D = Algebra.discr K bL :=
    (Algebra.discr_localizationLocalization A A⁰ L bB).symm
  have hbint : ∀ i, IsIntegral A (bL i) := fun i ↦ by
    rw [hbLB]
    exact (IsIntegralClosure.isIntegral A L (bB i)).algebraMap
  -- the discriminant lies in the different ideal
  have hDmem : algebraMap A B D ∈ differentIdeal A B :=
    algebraMap_discr_mem_differentIdeal A K hbint hDK
  -- the discriminant is the square of the determinant of the matrix of the embeddings
  have hOF : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  have hmemO : ∀ (σ : L →ₐ[K] F) (i : ι), ∃ z : O, algebraMap O F z = σ (bL i) := by
    intro σ i
    exact IsIntegrallyClosed.isIntegral_iff.1 ((hbint i).map (σ.restrictScalars A)).tower_top
  choose N hN using hmemO
  obtain ⟨e⟩ : Nonempty (ι ≃ (L →ₐ[K] F)) := ⟨Fintype.equivOfCardEq (by
    rw [AlgHom.card_of_splits K L F hsplit, ← Module.finrank_eq_card_basis bL])⟩
  set M : Matrix ι ι O := Matrix.of fun i j ↦ N (e i) j with hM
  have hDO : algebraMap A O D = M.det ^ 2 := by
    have hcol : ∀ i j : ι, algebraMap K F (Algebra.traceMatrix K bL i j)
        = ∑ k : ι, algebraMap O F (M k i) * algebraMap O F (M k j) := by
      intro i j
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.trace_eq_sum_algHom hsplit,
        ← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hM, Matrix.of_apply, Matrix.of_apply, hN, hN,
        map_mul]
    have hmat : (algebraMap K F).mapMatrix (Algebra.traceMatrix K bL)
        = Matrix.transpose ((algebraMap O F).mapMatrix M) * ((algebraMap O F).mapMatrix M) := by
      refine Matrix.ext fun i j ↦ ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, hcol, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ ↦ rfl
    have h := congrArg Matrix.det hmat
    rw [← RingHom.map_det, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, ← sq,
      ← Algebra.discr_def, ← hDK, ← IsScalarTower.algebraMap_apply] at h
    refine hOF ?_
    rw [map_pow, ← h, ← IsScalarTower.algebraMap_apply]
  -- the determinant is invertible modulo `π`, so `π` does not divide the discriminant
  have hnd : ¬ π ∣ D := by
    intro hdvdD
    have hdvdO : algebraMap A O π ∣ M.det :=
      hπprime.dvd_of_dvd_pow (hDO ▸ map_dvd (algebraMap A O) hdvdD)
    set 𝔪 : Ideal O := Ideal.span {algebraMap A O π} with h𝔪
    have : 𝔪.IsMaximal := hπmax'
    have hdet0 : ((Ideal.Quotient.mk 𝔪).mapMatrix M).det = 0 := by
      rw [← RingHom.map_det, Ideal.Quotient.eq_zero_iff_mem, h𝔪, Ideal.mem_span_singleton]
      exact hdvdO
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
    have hlift : ∀ j : ι, ∃ c : A, Ideal.Quotient.mk 𝔪 (algebraMap A O c) = v j := by
      intro j
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (v j)
      obtain ⟨c, hc⟩ := hπres z
      refine ⟨c, ?_⟩
      rw [← hz, Ideal.Quotient.eq, h𝔪, Ideal.mem_span_singleton]
      exact dvd_sub_comm.1 hc
    choose c hc using hlift
    set z : B := ∑ j : ι, c j • bB j with hz
    have hkey : ∀ σ : L →ₐ[K] F, ∃ w : O,
        σ (algebraMap B L z) = algebraMap A F π * algebraMap O F w := by
      intro σ
      have hval : σ (algebraMap B L z)
          = algebraMap O F (∑ j : ι, algebraMap A O (c j) * N σ j) := by
        rw [hz, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, map_mul, map_mul, map_mul, ← IsScalarTower.algebraMap_apply A B L,
          ← hbLB, hN, ← IsScalarTower.algebraMap_apply A O F,
          IsScalarTower.algebraMap_apply A K L, AlgHom.commutes,
          ← IsScalarTower.algebraMap_apply A K F]
      have hsum : Ideal.Quotient.mk 𝔪 (∑ j : ι, algebraMap A O (c j) * N σ j) = 0 := by
        have hrow := congrFun hv (e.symm σ)
        simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
          hM, Matrix.of_apply, Equiv.apply_symm_apply, Pi.zero_apply] at hrow
        rw [map_sum, ← hrow]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, hc j, mul_comm]
      rw [hval]
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1
        ((Ideal.Quotient.eq_zero_iff_mem).1 hsum)
      exact ⟨w, by rw [hw, map_mul, ← IsScalarTower.algebraMap_apply]⟩
    obtain ⟨z', hz'⟩ := IsIntegralClosure.dvd_of_forall_algHom_dvd hsplit hπ0 hπdvd hkey
    refine hv0 (funext fun j ↦ ?_)
    have hcj : c j = π * bB.repr z' j := by
      have hrepr : bB.repr z j = c j := by rw [hz]; simp [Finsupp.single_apply]
      rw [← hrepr, hz', ← Algebra.smul_def, map_smul]
      simp
    rw [Pi.zero_apply, ← hc j, hcj, map_mul, Ideal.Quotient.eq_zero_iff_mem, h𝔪,
      Ideal.mem_span_singleton]
    exact Dvd.intro _ rfl
  -- so the different is not contained in any prime over `π`
  intro hdvdP
  rw [Ideal.dvd_iff_le] at hdvdP
  have hle : (Ideal.span {π} : Ideal A) ≤ P.comap (algebraMap A B) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hP
  have heq := hπmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle
  have hmem : D ∈ P.comap (algebraMap A B) := Ideal.mem_comap.2 (hdvdP hDmem)
  rw [← heq, Ideal.mem_span_singleton] at hmem
  exact hnd hmem

end SplitUnramified
