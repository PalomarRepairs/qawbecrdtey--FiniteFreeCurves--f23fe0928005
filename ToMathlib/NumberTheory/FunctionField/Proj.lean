module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import ToMathlib.NumberTheory.FunctionField.SectionRing

@[expose] public section

/-!
# The curve of a function field, as a `Proj`

Destined for a new file `Mathlib/NumberTheory/FunctionField/Proj.lean`; being a new file it
costs no import of an existing one.

For a divisor `A` of degree at least `2g + 1` the section ring `R(A) = ⨁ₘ L(mA)`
(`FunctionField.sectionAlgebra`) is a finitely generated graded `k`-algebra with `R(A)₀ = k`,
and `FunctionField.curve k A` is `Proj R(A)`. Because `R(A)` is of finite type over `R(A)₀`,
Mathlib's `AlgebraicGeometry.Proj.toSpecZero` is proper, so the curve is **proper over `k`**
(`FunctionField.isProper_curveToSpec`) with no elimination theory and no embedding into a
projective space — in particular nothing here assumes that `R(A)` is generated in degree one,
which is true in this range (Castelnuovo–Mattuck–Mumford) but is not proved in this library.

Each place `p` gives a point of `Proj R(A)`, namely the homogeneous prime
`FunctionField.vanishingIdeal k A p` of the sections vanishing at `p`, which in degree `m` is
`L(mA - p) ⊆ L(mA)`. **These are exactly the closed points**
(`FunctionField.placeEquivClosedPoints`), and no affine chart is needed to see it: the functions
defined at a point `x ≠ 0` — the ratios `a / b` of two sections of one `mA` with `b Xᵐ ∉ x`
(`FunctionField.ratioSubring`, mathematically the stalk at `x` inside `F`) — are dominated by a
valuation ring of `F` (Mathlib's `Ideal.image_subset_nonunits_valuationSubring`), which is a
place `p` with `x ⊆ vanishingIdeal p` (`FunctionField.exists_le_vanishingIdeal`); and the
vanishing ideals of distinct places are incomparable (`FunctionField.eq_of_vanishingIdeal_le`),
so they are the maximal relevant primes. Two points of `Proj R(A)` are equal as soon as they
contain the same homogeneous elements of positive degree
(`FunctionField.eq_of_forall_sectionMonomial_mem_iff`), a nonzero constant lying in none
(`FunctionField.sectionMonomial_zero_mem_iff`); that is how a point is recognised from a chart.

`FunctionField.curve k A` is an `abbrev`: it is `Proj R(A)` on the nose, and the morphisms into
it built from Mathlib's `Proj` API (`AlgebraicGeometry.Proj.awayι`) only compose with those out of
it (`FunctionField.curveToSpec`) at reducible transparency if the name unfolds there.

`R(A)` sits inside `F[X]` and so is a domain; `Proj` of a graded domain is an integral scheme,
but Mathlib has no such statement and none is needed yet.
-/

open AlgebraicGeometry CategoryTheory Polynomial

namespace FunctionField

/-! ### The homogeneous prime of a place -/

section Points

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

variable (k) in
/-- **The sections vanishing at a place `p`.** In degree `m` this is `L(mA - p)` inside `L(mA)`:
a section `c` of `mA` vanishes at `p` exactly when `ord_p c + m A p > 0`, and for `c ∈ L(mA)`
that is membership in `L(mA - p)`. -/
def vanishingIdeal (A : Divisor k F) (p : Place k F) : Ideal ↥(sectionAlgebra k A) where
  carrier := {x | ∀ m, (x : F[X]).coeff m ∈ riemannRochSpace k (m • A - Finsupp.single p 1)}
  add_mem' ha hb m := by
    rw [Subalgebra.coe_add, coeff_add]; exact Submodule.add_mem _ (ha m) (hb m)
  zero_mem' m := by simp
  smul_mem' c x hx m := by
    rw [smul_eq_mul, Subalgebra.coe_mul, coeff_mul]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    rw [Finset.mem_antidiagonal] at hq
    have hle := mul_mem_riemannRochSpace (coeff_mem_riemannRochSpace c.2 q.1) (hx q.2)
    rwa [show q.1 • A + (q.2 • A - Finsupp.single p 1) = m • A - Finsupp.single p 1 by
      rw [← hq, add_smul]; abel] at hle

theorem mem_vanishingIdeal {A : Divisor k F} {p : Place k F} {x : ↥(sectionAlgebra k A)} :
    x ∈ vanishingIdeal k A p ↔
      ∀ m, (x : F[X]).coeff m ∈ riemannRochSpace k (m • A - Finsupp.single p 1) :=
  Iff.rfl

theorem isHomogeneous_vanishingIdeal (A : Divisor k F) (p : Place k F) :
    (vanishingIdeal k A p).IsHomogeneous (sectionGrading k A) := by
  intro i x hx
  rw [mem_vanishingIdeal]
  intro m
  rw [coe_decompose_sectionGrading, coeff_monomial_apply]
  split_ifs with h
  · subst h; exact hx i
  · exact Submodule.zero_mem _

/-- A homogeneous element `c Xᵐ` vanishes at `p` exactly when `c ∈ L(mA - p)`. -/
theorem sectionMonomial_mem_vanishingIdeal {A : Divisor k F} {p : Place k F} {m : ℕ} {c : F}
    (hc : c ∈ riemannRochSpace k (m • A)) :
    sectionMonomial k A m hc ∈ vanishingIdeal k A p ↔
      c ∈ riemannRochSpace k (m • A - Finsupp.single p 1) := by
  refine ⟨fun h ↦ by simpa using h m, fun h n ↦ ?_⟩
  rw [coe_sectionMonomial, coeff_monomial_apply]
  split_ifs with hn
  · exact hn ▸ h
  · exact Submodule.zero_mem _

/-- **The vanishing ideal of a place is prime.** At the lowest degree where two elements fail to
vanish their leading coefficients attain the full order `-mA p` allowed at `p`, so their product
attains `-(m+n)A p` and the product of the two elements does not vanish either. -/
theorem isPrime_vanishingIdeal (A : Divisor k F) (p : Place k F) :
    (vanishingIdeal k A p).IsPrime := by
  classical
  have hsmul : ∀ (n : ℕ) (q : Place k F), (n • A) q = n * A q := fun n q ↦ by
    simp [Finsupp.smul_apply]
  constructor
  · intro htop
    have h0 := Ideal.eq_top_iff_one _ |>.1 htop 0
    simp only [Subalgebra.coe_one, coeff_one, ite_true, mem_riemannRochSpace_iff] at h0
    rcases h0 with h | h
    · exact one_ne_zero h
    · have hp := h p
      simp only [Place.ord_one, Finsupp.sub_apply, hsmul, Finsupp.single_eq_same] at hp
      lia
  · intro x y hxy
    by_contra hcon
    push Not at hcon
    obtain ⟨hx, hy⟩ := hcon
    rw [mem_vanishingIdeal] at hx hy
    push Not at hx hy
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    set I := Nat.find (⟨i, hi⟩ :
      ∃ i, (x : F[X]).coeff i ∉ riemannRochSpace k (i • A - Finsupp.single p 1)) with hIdef
    set J := Nat.find (⟨j, hj⟩ :
      ∃ j, (y : F[X]).coeff j ∉ riemannRochSpace k (j • A - Finsupp.single p 1)) with hJdef
    have hIspec := Nat.find_spec (⟨i, hi⟩ :
      ∃ i, (x : F[X]).coeff i ∉ riemannRochSpace k (i • A - Finsupp.single p 1))
    have hJspec := Nat.find_spec (⟨j, hj⟩ :
      ∃ j, (y : F[X]).coeff j ∉ riemannRochSpace k (j • A - Finsupp.single p 1))
    have hImin : ∀ a < I, (x : F[X]).coeff a ∈ riemannRochSpace k (a • A - Finsupp.single p 1) :=
      fun a ha ↦ not_not.1 (Nat.find_min _ ha)
    have hJmin : ∀ b < J, (y : F[X]).coeff b ∈ riemannRochSpace k (b • A - Finsupp.single p 1) :=
      fun b hb ↦ not_not.1 (Nat.find_min _ hb)
    obtain ⟨hx0, hxord⟩ := (notMem_riemannRochSpace_sub_single_iff
      (coeff_mem_riemannRochSpace x.2 I)).1 hIspec
    obtain ⟨hy0, hyord⟩ := (notMem_riemannRochSpace_sub_single_iff
      (coeff_mem_riemannRochSpace y.2 J)).1 hJspec
    -- the term of degree `I + J` in the convolution does not vanish at `p`
    have htop : (x : F[X]).coeff I * (y : F[X]).coeff J
        ∉ riemannRochSpace k ((I + J) • A - Finsupp.single p 1) := by
      refine (notMem_riemannRochSpace_sub_single_iff ?_).2 ⟨mul_ne_zero hx0 hy0, ?_⟩
      · exact mul_mem_riemannRochSpace_nsmul (coeff_mem_riemannRochSpace x.2 I)
          (coeff_mem_riemannRochSpace y.2 J)
      · rw [p.ord_mul hx0 hy0, hxord, hyord]
        simp only [hsmul]
        push_cast
        ring
    -- while every other term does
    have hmem : ((I, J) : ℕ × ℕ) ∈ Finset.antidiagonal (I + J) :=
      Finset.mem_antidiagonal.2 rfl
    have hrest : (∑ q ∈ (Finset.antidiagonal (I + J)).erase (I, J),
        (x : F[X]).coeff q.1 * (y : F[X]).coeff q.2)
        ∈ riemannRochSpace k ((I + J) • A - Finsupp.single p 1) := by
      refine Submodule.sum_mem _ fun q hq ↦ ?_
      obtain ⟨hqne, hqmem⟩ := Finset.mem_erase.1 hq
      rw [Finset.mem_antidiagonal] at hqmem
      rcases lt_trichotomy q.1 I with hlt | heq | hgt
      · have hle := mul_mem_riemannRochSpace (hImin q.1 hlt) (coeff_mem_riemannRochSpace y.2 q.2)
        rwa [show q.1 • A - Finsupp.single p 1 + q.2 • A
            = (I + J) • A - Finsupp.single p 1 by rw [← hqmem, add_smul]; abel] at hle
      · exact absurd (Prod.ext heq (by lia)) hqne
      · have hle := mul_mem_riemannRochSpace (coeff_mem_riemannRochSpace x.2 q.1)
          (hJmin q.2 (by lia))
        rwa [show q.1 • A + (q.2 • A - Finsupp.single p 1)
            = (I + J) • A - Finsupp.single p 1 by rw [← hqmem, add_smul]; abel] at hle
    have hall := hxy (I + J)
    rw [Subalgebra.coe_mul, coeff_mul, ← Finset.add_sum_erase _ _ hmem] at hall
    exact htop (by simpa using Submodule.sub_mem _ hall hrest)

/-! ### The place under a point of `Proj R(A)` -/

/-- A section whose monomial lies outside a prime is not zero. -/
theorem ne_zero_of_sectionMonomial_notMem {A : Divisor k F}
    {x : ProjectiveSpectrum (sectionGrading k A)} {m : ℕ} {b : F}
    {hb : b ∈ riemannRochSpace k (m • A)} (hbx : sectionMonomial k A m hb ∉ x.asHomogeneousIdeal) :
    b ≠ 0 :=
  fun h ↦ hbx (by
    rw [(sectionMonomial_eq_zero_iff hb).2 h]; exact x.asHomogeneousIdeal.toIdeal.zero_mem)

/-- The constant `1`, as a section of `0 • A`. -/
theorem one_mem_riemannRochSpace_zero_smul (A : Divisor k F) :
    (1 : F) ∈ riemannRochSpace k ((0 : ℕ) • A) := by
  rw [zero_smul]
  exact one_mem_riemannRochSpace le_rfl

theorem one_notMem_asHomogeneousIdeal {A : Divisor k F}
    (x : ProjectiveSpectrum (sectionGrading k A)) :
    sectionMonomial k A 0 (one_mem_riemannRochSpace_zero_smul A) ∉ x.asHomogeneousIdeal := by
  rw [sectionMonomial_zero_one]
  exact (Ideal.ne_top_iff_one _).1 x.isPrime.ne_top

variable (k) in
/-- **The functions defined at a point `x` of `Proj R(A)`**: the ratios `a / b` of two sections
of the same `mA` with `b Xᵐ ∉ x`. Mathematically this is the stalk of `Proj R(A)` at `x`
(Mathlib's `HomogeneousLocalization.AtPrime`) embedded in `F`; nothing here uses that
identification, and the ring is built directly inside `F`, where the valuation rings that
dominate it live. -/
def ratioSubring (A : Divisor k F) (x : ProjectiveSpectrum (sectionGrading k A)) :
    Subring F where
  carrier := {z | ∃ (m : ℕ) (a b : F), a ∈ riemannRochSpace k (m • A) ∧
    ∃ hb : b ∈ riemannRochSpace k (m • A),
      sectionMonomial k A m hb ∉ x.asHomogeneousIdeal ∧ z = a / b}
  one_mem' := ⟨0, 1, 1, one_mem_riemannRochSpace_zero_smul A,
    one_mem_riemannRochSpace_zero_smul A, one_notMem_asHomogeneousIdeal x, (div_one 1).symm⟩
  zero_mem' := ⟨0, 0, 1, Submodule.zero_mem _, one_mem_riemannRochSpace_zero_smul A,
    one_notMem_asHomogeneousIdeal x, (zero_div 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨m, a, b, ha, hb, hbx, rfl⟩ ⟨m', a', b', ha', hb', hbx', rfl⟩
    refine ⟨m + m', a * a', b * b', mul_mem_riemannRochSpace_nsmul ha ha',
      mul_mem_riemannRochSpace_nsmul hb hb', ?_, div_mul_div_comm a b a' b'⟩
    rw [← sectionMonomial_mul hb hb']
    exact x.isPrime.mul_notMem hbx hbx'
  add_mem' := by
    rintro _ _ ⟨m, a, b, ha, hb, hbx, rfl⟩ ⟨m', a', b', ha', hb', hbx', rfl⟩
    refine ⟨m + m', a * b' + b * a', b * b', Submodule.add_mem _
      (mul_mem_riemannRochSpace_nsmul ha hb') (mul_mem_riemannRochSpace_nsmul hb ha'),
      mul_mem_riemannRochSpace_nsmul hb hb', ?_, div_add_div a a'
        (ne_zero_of_sectionMonomial_notMem hbx) (ne_zero_of_sectionMonomial_notMem hbx')⟩
    rw [← sectionMonomial_mul hb hb']
    exact x.isPrime.mul_notMem hbx hbx'
  neg_mem' := by
    rintro _ ⟨m, a, b, ha, hb, hbx, rfl⟩
    exact ⟨m, -a, b, Submodule.neg_mem _ ha, hb, hbx, (neg_div b a).symm⟩

variable (k) in
/-- **The functions vanishing at `x`**: the ratios `a / b` of `FunctionField.ratioSubring` with
moreover `a Xᵐ ∈ x`. It is a proper ideal (`FunctionField.ratioIdeal_ne_top`). -/
def ratioIdeal (A : Divisor k F) (x : ProjectiveSpectrum (sectionGrading k A)) :
    Ideal ↥(ratioSubring k A x) where
  carrier := {z | ∃ (m : ℕ) (a b : F) (ha : a ∈ riemannRochSpace k (m • A))
    (hb : b ∈ riemannRochSpace k (m • A)), sectionMonomial k A m ha ∈ x.asHomogeneousIdeal ∧
      sectionMonomial k A m hb ∉ x.asHomogeneousIdeal ∧ (z : F) = a / b}
  zero_mem' := ⟨0, 0, 1, Submodule.zero_mem _, one_mem_riemannRochSpace_zero_smul A,
    by rw [(sectionMonomial_eq_zero_iff _).2 rfl]; exact x.asHomogeneousIdeal.toIdeal.zero_mem,
    one_notMem_asHomogeneousIdeal x, (zero_div 1).symm⟩
  add_mem' := by
    rintro _ _ ⟨m, a, b, ha, hb, hax, hbx, hz⟩ ⟨m', a', b', ha', hb', hax', hbx', hz'⟩
    refine ⟨m + m', a * b' + b * a', b * b', Submodule.add_mem _
      (mul_mem_riemannRochSpace_nsmul ha hb') (mul_mem_riemannRochSpace_nsmul hb ha'),
      mul_mem_riemannRochSpace_nsmul hb hb', ?_, ?_, ?_⟩
    · rw [sectionMonomial_add (mul_mem_riemannRochSpace_nsmul ha hb')
        (mul_mem_riemannRochSpace_nsmul hb ha'), ← sectionMonomial_mul ha hb',
        ← sectionMonomial_mul hb ha']
      exact x.asHomogeneousIdeal.toIdeal.add_mem
        (Ideal.mul_mem_right _ x.asHomogeneousIdeal.toIdeal hax)
        (x.asHomogeneousIdeal.toIdeal.mul_mem_left _ hax')
    · rw [← sectionMonomial_mul hb hb']
      exact x.isPrime.mul_notMem hbx hbx'
    · rw [Subring.coe_add, hz, hz', div_add_div a a' (ne_zero_of_sectionMonomial_notMem hbx)
        (ne_zero_of_sectionMonomial_notMem hbx')]
  smul_mem' := by
    rintro ⟨_, m', a', b', ha', hb', hbx', rfl⟩ _ ⟨m, a, b, ha, hb, hax, hbx, hz⟩
    refine ⟨m' + m, a' * a, b' * b, mul_mem_riemannRochSpace_nsmul ha' ha,
      mul_mem_riemannRochSpace_nsmul hb' hb, ?_, ?_, ?_⟩
    · rw [← sectionMonomial_mul ha' ha]
      exact x.asHomogeneousIdeal.toIdeal.mul_mem_left _ hax
    · rw [← sectionMonomial_mul hb' hb]
      exact x.isPrime.mul_notMem hbx' hbx
    · rw [smul_eq_mul, Subring.coe_mul, hz, div_mul_div_comm]

theorem ratioIdeal_ne_top (A : Divisor k F) (x : ProjectiveSpectrum (sectionGrading k A)) :
    ratioIdeal k A x ≠ ⊤ := by
  intro htop
  obtain ⟨m, a, b, ha, hb, hax, hbx, h⟩ := (Ideal.eq_top_iff_one _).1 htop
  rw [OneMemClass.coe_one, eq_comm, div_eq_one_iff_eq (ne_zero_of_sectionMonomial_notMem hbx)] at h
  subst h
  exact hbx hax

/-- **Every point of `Proj R(A)` other than the generic one lies under a place.** The functions
defined at `x` form a subring of `F` whose functions vanishing at `x` form a proper ideal, so a
valuation ring of `F` dominates it (Mathlib's `Ideal.image_subset_nonunits_valuationSubring`),
and that valuation ring is a place `p`: it contains the constants, and it is not all of `F`
because `x ≠ 0` gives a nonzero function vanishing at `x`. A homogeneous `t Xᵐ ∈ x` then vanishes
at `p`: with `c X^d ∉ x` of positive degree (`x` is relevant), `tᵈ / cᵐ` is a non-unit at `p`,
and `c ∈ L(dA)` bounds `ord_p c` from below, which forces `ord_p t > -m A(p)`. -/
theorem exists_le_vanishingIdeal (A : Divisor k F) (x : ProjectiveSpectrum (sectionGrading k A))
    (hx : x.asHomogeneousIdeal.toIdeal ≠ ⊥) :
    ∃ p : Place k F, x.asHomogeneousIdeal.toIdeal ≤ vanishingIdeal k A p := by
  -- a homogeneous element of positive degree outside `x`
  obtain ⟨d, hd, c, hc, hcx⟩ : ∃ d > 0, ∃ (c : F) (hc : c ∈ riemannRochSpace k (d • A)),
      sectionMonomial k A d hc ∉ x.asHomogeneousIdeal := by
    have h := x.not_irrelevant_le
    rw [HomogeneousIdeal.irrelevant_le] at h
    push Not at h
    obtain ⟨d, hd, hnot⟩ := h
    obtain ⟨y, hy, hyx⟩ := IsConcreteLE.not_le_iff_exists.1 hnot
    exact ⟨d, hd, _, coeff_mem_riemannRochSpace y.2 d, by rwa [← eq_sectionMonomial_of_mem hy]⟩
  have hc0 : c ≠ 0 := ne_zero_of_sectionMonomial_notMem hcx
  -- the components of an element of `x` lie in `x`
  have hcomp : ∀ y ∈ x.asHomogeneousIdeal.toIdeal, ∀ n,
      sectionMonomial k A n (coeff_mem_riemannRochSpace y.2 n) ∈ x.asHomogeneousIdeal := by
    intro y hy n
    rw [← decompose_sectionGrading_eq]
    exact x.asHomogeneousIdeal.isHomogeneous n hy
  -- the valuation ring dominating the functions defined at `x`
  obtain ⟨V, hOV, hIV⟩ :=
    Ideal.image_subset_nonunits_valuationSubring (ratioIdeal k A x) (ratioIdeal_ne_top A x)
  have hnonunit : ∀ (n : ℕ) (t : F) (ht : t ∈ riemannRochSpace k (n • A)),
      sectionMonomial k A n ht ∈ x.asHomogeneousIdeal → t ^ d / c ^ n ∈ V.nonunits := by
    intro n t ht htx
    have htd : t ^ d ∈ riemannRochSpace k ((n * d) • A) := pow_mem_riemannRochSpace_nsmul ht d
    have hcn : c ^ n ∈ riemannRochSpace k ((n * d) • A) := by
      rw [mul_comm]; exact pow_mem_riemannRochSpace_nsmul hc n
    have hcnx : sectionMonomial k A (n * d) hcn ∉ x.asHomogeneousIdeal := by
      have : sectionMonomial k A (n * d) hcn = sectionMonomial k A d hc ^ n :=
        Subtype.ext (by simp [monomial_pow, mul_comm])
      rw [this]
      exact fun h ↦ hcx (x.isPrime.mem_of_pow_mem n h)
    have htdx : sectionMonomial k A (n * d) htd ∈ x.asHomogeneousIdeal := by
      rw [← sectionMonomial_pow]
      exact x.asHomogeneousIdeal.toIdeal.pow_mem_of_mem htx d hd
    exact hIV ⟨⟨t ^ d / c ^ n, n * d, t ^ d, c ^ n, htd, hcn, hcnx, rfl⟩,
      ⟨n * d, t ^ d, c ^ n, htd, hcn, htdx, hcnx, rfl⟩, rfl⟩
  -- `V` is a place
  have hk : ∀ a : k, algebraMap k F a ∈ V := fun a ↦ hOV
    ⟨0, algebraMap k F a, 1, by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ a (one_mem_riemannRochSpace_zero_smul A),
      one_mem_riemannRochSpace_zero_smul A, one_notMem_asHomogeneousIdeal x, (div_one _).symm⟩
  have hVtop : V ≠ ⊤ := by
    obtain ⟨y, hyx, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
    set n := (y : F[X]).natDegree
    have hn : (y : F[X]).coeff n ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.2 fun h ↦ hy0 (Subtype.ext h)
    have hz := hnonunit n _ _ (hcomp y hyx n)
    have hz0 : ((y : F[X]).coeff n) ^ d / c ^ n ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hc0)
    intro hV
    refine ((V.mem_nonunits_iff_or.1 hz).resolve_left hz0) ?_
    rw [hV]
    exact ValuationSubring.mem_top _
  refine ⟨⟨V, hk, hVtop⟩, fun y hy n ↦ ?_⟩
  set p : Place k F := ⟨V, hk, hVtop⟩
  set t := (y : F[X]).coeff n
  have ht : t ∈ riemannRochSpace k (n • A) := coeff_mem_riemannRochSpace y.2 n
  by_contra htp
  obtain ⟨ht0, hordt⟩ := (notMem_riemannRochSpace_sub_single_iff ht).1 htp
  have hz := hnonunit n t ht (hcomp y hy n)
  have hpos : 0 < p.ord (t ^ d / c ^ n) := by
    rw [Place.ord_pos_iff]
    exact (V.mem_nonunits_iff_or.1 hz).resolve_left
      (div_ne_zero (pow_ne_zero _ ht0) (pow_ne_zero _ hc0))
  rw [div_eq_mul_inv, p.ord_mul (pow_ne_zero _ ht0) (inv_ne_zero (pow_ne_zero _ hc0)),
    Place.ord_inv, Place.ord_pow, Place.ord_pow, hordt] at hpos
  have hcp := (mem_riemannRochSpace_iff_of_ne_zero hc0).1 hc p
  have hsmul : ∀ (j : ℕ), (j • A) p = j * A p := fun j ↦ by simp [Finsupp.smul_apply]
  rw [hsmul] at hpos hcp
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) n) hcp]

section AlgClosed

variable [CharZero k] [IsAlgClosed k]

/-- The vanishing ideal of a place is relevant: `L(A)` is base-point-free for `2g ≤ deg A`, so
some section of degree one does not vanish at `p`. -/
theorem not_irrelevant_le_vanishingIdeal {A : Divisor k F}
    (hA : 2 * genus k F ≤ Divisor.deg A) (p : Place k F) :
    ¬ HomogeneousIdeal.irrelevant (sectionGrading k A) ≤
      ⟨vanishingIdeal k A p, isHomogeneous_vanishingIdeal A p⟩ := by
  obtain ⟨c, hc, hc0, hord⟩ := exists_ord_eq_neg_of_le_deg hA p
  have hc1 : c ∈ riemannRochSpace k ((1 : ℕ) • A) := by rwa [one_smul]
  intro hle
  have h := hle (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
    (sectionMonomial_mem_sectionGrading hc1))
  exact (notMem_riemannRochSpace_sub_single_iff hc1).2 ⟨hc0, by rwa [one_smul]⟩
    ((sectionMonomial_mem_vanishingIdeal hc1).1 h)

/-- A nonzero section of `0 • A` lies in no point of `Proj R(A)`: it is a nonzero constant
(`R(A)₀ = k`), hence a unit. -/
theorem sectionMonomial_zero_mem_iff {A : Divisor k F}
    (x : ProjectiveSpectrum (sectionGrading k A)) {c : F}
    (hc : c ∈ riemannRochSpace k ((0 : ℕ) • A)) :
    sectionMonomial k A 0 hc ∈ x.asHomogeneousIdeal ↔ c = 0 := by
  refine ⟨fun h ↦ by_contra fun hc0 ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨b, hb⟩ := (bijective_algebraMap_sectionGrading_zero A).2
      ⟨sectionMonomial k A 0 hc, sectionMonomial_mem_sectionGrading hc⟩
    have hb' : algebraMap k ↥(sectionAlgebra k A) b = sectionMonomial k A 0 hc :=
      (SetLike.GradeZero.coe_algebraMap (sectionGrading k A) b).symm.trans congr(($hb).1)
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, sectionMonomial_eq_zero_iff] at hb'
      exact hc0 hb'
    rw [← hb'] at h
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h
      ((isUnit_iff_ne_zero.2 hb0).map (algebraMap k _)))
  · rw [(sectionMonomial_eq_zero_iff hc).2 h]
    exact x.asHomogeneousIdeal.toIdeal.zero_mem

/-- **Two points of `Proj R(A)` are equal as soon as they contain the same homogeneous elements of
positive degree**; in degree zero every point contains only `0`. -/
theorem eq_of_forall_sectionMonomial_mem_iff {A : Divisor k F}
    {x y : ProjectiveSpectrum (sectionGrading k A)}
    (h : ∀ m : ℕ, 0 < m → ∀ {c : F} (hc : c ∈ riemannRochSpace k (m • A)),
      sectionMonomial k A m hc ∈ x.asHomogeneousIdeal ↔
        sectionMonomial k A m hc ∈ y.asHomogeneousIdeal) : x = y := by
  refine ProjectiveSpectrum.ext (HomogeneousIdeal.ext' fun m a ha ↦ ?_)
  rw [eq_sectionMonomial_of_mem ha]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [sectionMonomial_zero_mem_iff, sectionMonomial_zero_mem_iff]
  · exact h m hm _

variable (k) in
/-- **The point of `Proj R(A)` attached to a place**: the homogeneous prime of the sections
vanishing there. -/
def toProjectiveSpectrum {A : Divisor k F} (hA : 2 * genus k F ≤ Divisor.deg A)
    (p : Place k F) : ProjectiveSpectrum (sectionGrading k A) where
  asHomogeneousIdeal := ⟨vanishingIdeal k A p, isHomogeneous_vanishingIdeal A p⟩
  isPrime := isPrime_vanishingIdeal A p
  not_irrelevant_le := not_irrelevant_le_vanishingIdeal hA p

/-- **The vanishing ideals of distinct places are incomparable**: with `2g + 1 ≤ deg A` a section
of `A` vanishes at `p` without vanishing at `q ≠ p`. -/
theorem eq_of_vanishingIdeal_le {A : Divisor k F} (hA : 2 * genus k F + 1 ≤ Divisor.deg A)
    {p q : Place k F} (h : vanishingIdeal k A p ≤ vanishingIdeal k A q) : p = q := by
  by_contra hne
  obtain ⟨c, hc, hc0, hord⟩ := exists_ord_eq_neg_of_le_deg (D := A - Finsupp.single p 1)
    (by rw [map_sub, Divisor.deg_single, p.degree_eq_one]; push_cast; lia) q
  have hcp : c ∈ riemannRochSpace k ((1 : ℕ) • A - Finsupp.single p 1) := by rwa [one_smul]
  have hcA : c ∈ riemannRochSpace k ((1 : ℕ) • A) :=
    riemannRochSpace_mono (Divisor.sub_single_le _ p) hcp
  have hcq := (sectionMonomial_mem_vanishingIdeal hcA).1
    (h ((sectionMonomial_mem_vanishingIdeal hcA).2 hcp))
  refine (notMem_riemannRochSpace_sub_single_iff hcA).2 ⟨hc0, ?_⟩ hcq
  rw [one_smul]
  rwa [Finsupp.sub_apply, Finsupp.single_eq_of_ne' hne, sub_zero] at hord

/-- **Distinct places give distinct points of `Proj R(A)`**. -/
theorem toProjectiveSpectrum_injective {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) :
    Function.Injective (toProjectiveSpectrum k (A := A) (by lia)) := fun _ _ hpq ↦
  eq_of_vanishingIdeal_le hA (congrArg (fun x ↦ x.asHomogeneousIdeal.toIdeal) hpq).le

/-- The vanishing ideal of a place is not zero: some section of `A` vanishes there. -/
theorem vanishingIdeal_ne_bot {A : Divisor k F} (hA : 2 * genus k F + 1 ≤ Divisor.deg A)
    (p : Place k F) : vanishingIdeal k A p ≠ ⊥ := by
  obtain ⟨c, hc, hc0, -⟩ := exists_ord_eq_neg_of_le_deg (D := A - Finsupp.single p 1)
    (by rw [map_sub, Divisor.deg_single, p.degree_eq_one]; push_cast; lia) p
  have hcp : c ∈ riemannRochSpace k ((1 : ℕ) • A - Finsupp.single p 1) := by rwa [one_smul]
  have hcA : c ∈ riemannRochSpace k ((1 : ℕ) • A) :=
    riemannRochSpace_mono (Divisor.sub_single_le _ p) hcp
  intro hbot
  have hmem := (sectionMonomial_mem_vanishingIdeal (p := p) hcA).2 hcp
  rw [hbot, Ideal.mem_bot, sectionMonomial_eq_zero_iff] at hmem
  exact hc0 hmem

/-- **The point of a place is closed**: a point above it is not the generic point, so it lies
under some place (`FunctionField.exists_le_vanishingIdeal`), which can only be `p` itself. -/
theorem isClosed_toProjectiveSpectrum {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) (p : Place k F) :
    IsClosed ({toProjectiveSpectrum k (A := A) (by lia) p} :
      Set (ProjectiveSpectrum (sectionGrading k A))) := by
  refine isClosed_of_closure_subset fun y hy ↦ ?_
  rw [← ProjectiveSpectrum.le_iff_mem_closure] at hy
  have hle : vanishingIdeal k A p ≤ y.asHomogeneousIdeal.toIdeal := hy
  have hy0 : y.asHomogeneousIdeal.toIdeal ≠ ⊥ :=
    fun h ↦ vanishingIdeal_ne_bot hA p (le_bot_iff.1 (h ▸ hle))
  obtain ⟨q, hq⟩ := exists_le_vanishingIdeal A y hy0
  obtain rfl := eq_of_vanishingIdeal_le hA (hle.trans hq)
  exact le_antisymm (show y ≤ _ from hq) hy

/-- **Every closed point of `Proj R(A)` is the point of a place.** The generic point is not
closed, lying below the point of every place; any other point lies under a place
(`FunctionField.exists_le_vanishingIdeal`), and a closed point equals everything above it. -/
theorem exists_eq_toProjectiveSpectrum_of_isClosed {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) (x : ProjectiveSpectrum (sectionGrading k A))
    (hx : IsClosed ({x} : Set (ProjectiveSpectrum (sectionGrading k A)))) :
    ∃ p, toProjectiveSpectrum k (A := A) (by lia) p = x := by
  have hup : ∀ p : Place k F, x.asHomogeneousIdeal.toIdeal ≤ vanishingIdeal k A p →
      toProjectiveSpectrum k (A := A) (by lia) p = x := fun p hp ↦ by
    have h := (ProjectiveSpectrum.le_iff_mem_closure _ x
      (toProjectiveSpectrum k (A := A) (by lia) p)).1 hp
    rwa [hx.closure_eq, Set.mem_singleton_iff] at h
  by_cases h0 : x.asHomogeneousIdeal.toIdeal = ⊥
  · obtain ⟨p⟩ := (inferInstance : Nonempty (Place k F))
    have hpx := hup p (h0 ▸ bot_le)
    exact (vanishingIdeal_ne_bot hA p
      ((congrArg (fun y ↦ y.asHomogeneousIdeal.toIdeal) hpx).trans h0)).elim
  · obtain ⟨p, hp⟩ := exists_le_vanishingIdeal A x h0
    exact ⟨p, hup p hp⟩

end AlgClosed

end Points

/-! ### The curve -/

section Curve

universe u

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]
  [CharZero k] [IsAlgClosed k]

variable (k) in
/-- **The projective curve attached to a divisor `A` of degree at least `2g + 1`**: `Proj` of
the section ring `R(A) = ⨁ₘ L(mA)`. The degree hypothesis is not part of the definition —
`Proj` is defined for any graded ring — but without it neither the finite generation of `R(A)`
nor the properness below holds. -/
noncomputable abbrev curve (A : Divisor k F) : Scheme := Proj (sectionGrading k A)

variable (k) in
/-- The inclusion of the constants into the degree-zero part of the section ring, as a morphism
of `CommRingCat`. Both rings have to be named: `SetLike.GradeZero` gives `R(A)₀` a `Semiring`
instance of its own beside the one carried by its `CommRing` instance, and with the target left
implicit the two are not unified. -/
noncomputable def sectionGradingZeroHom (A : Divisor k F) :
    CommRingCat.of k ⟶ CommRingCat.of ↥(sectionGrading k A 0) :=
  CommRingCat.ofHom (R := k) (S := ↥(sectionGrading k A 0)) (algebraMap k _)

instance (A : Divisor k F) : IsIso (sectionGradingZeroHom k A) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_algebraMap_sectionGrading_zero A)

variable (k) in
/-- The structure morphism of the curve to `Spec k`: Mathlib's `Proj.toSpecZero` read through
the identification `R(A)₀ = k`. -/
noncomputable def curveToSpec (A : Divisor k F) : curve k A ⟶ Spec ↧k :=
  Proj.toSpecZero (sectionGrading k A) ≫ Spec.map (sectionGradingZeroHom k A)

/-- **The closed points of the curve are its places**: `p` goes to the homogeneous prime of the
sections of the `mA` vanishing at `p`. Injective by `FunctionField.eq_of_vanishingIdeal_le`,
onto by `FunctionField.exists_eq_toProjectiveSpectrum_of_isClosed`. -/
noncomputable def placeEquivClosedPoints {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) : Place k F ≃ closedPoints (curve k A) :=
  Equiv.ofBijective
    (fun p ↦ ⟨toProjectiveSpectrum k (by lia) p, isClosed_toProjectiveSpectrum hA p⟩)
    ⟨fun _ _ h ↦ toProjectiveSpectrum_injective hA (congrArg Subtype.val h),
      fun x ↦ (exists_eq_toProjectiveSpectrum_of_isClosed hA x.1 x.2).imp
        fun _ hp ↦ Subtype.ext hp⟩

@[simp]
theorem coe_placeEquivClosedPoints_apply {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) (p : Place k F) :
    (placeEquivClosedPoints hA p : curve k A) = toProjectiveSpectrum k (by lia) p :=
  rfl

/-- **The curve of a divisor of degree at least `2g + 1` is proper over `k`.** -/
theorem isProper_curveToSpec {A : Divisor k F} (hA : 2 * genus k F + 1 ≤ Divisor.deg A) :
    IsProper (curveToSpec k A) := by
  have := finiteType_sectionGrading_zero hA
  have : IsProper (Proj.toSpecZero (sectionGrading k A)) := inferInstance
  exact inferInstanceAs
    (IsProper (Proj.toSpecZero (sectionGrading k A) ≫ Spec.map (sectionGradingZeroHom k A)))

end Curve

end FunctionField
