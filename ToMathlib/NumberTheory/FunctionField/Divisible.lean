module

public import Mathlib.GroupTheory.Divisible
public import ToMathlib.FieldTheory.IsAlgClosed.Basic
public import ToMathlib.NumberTheory.FunctionField.ClassGroup
public import ToMathlib.NumberTheory.FunctionField.Dominance

@[expose] public section

/-!
# The Jacobian of a curve over an algebraically closed field is divisible

Destined for a new file `Mathlib/NumberTheory/FunctionField/Divisible.lean`, above
`Mathlib/NumberTheory/FunctionField/Dominance.lean`,
`Mathlib/NumberTheory/FunctionField/ClassGroup.lean`, `Mathlib/FieldTheory/IsAlgClosed/Basic.lean`
and `Mathlib/GroupTheory/Divisible.lean`. Being a new file it costs no import of an existing one.

**Theorem** (Hanselka, arXiv:1610.06634, Theorem 4.1, in its geometric form). *Let `F` be a
function field of one variable over an algebraically closed field `k` of characteristic zero.
Then every divisor class of degree zero is `n` times a divisor class, for every `n ≥ 1`.* In
other words the degree-zero divisor class group `Pic⁰(F/k)` — the group of `k`-points of the
Jacobian of the curve — is a divisible group (`FunctionField.isPicZeroDivisible`, and in
Mathlib's vocabulary `FunctionField.Pic0.instDivisibleBy`).

**The proof** is the dimension count of `Mathlib/NumberTheory/FunctionField/Dominance.lean`,
`FunctionField.exists_isIncidence`, read off at the level of divisor classes:

* `FunctionField.Pic.exists_nonneg_mk_eq`: a class of degree at least `g` contains an effective
  divisor (Riemann's inequality, `ℓ(D) ≥ deg D + 1 - g ≥ 1`).
* `FunctionField.exists_nsmul_mk_sumPlaces_eq`: for `n ≥ 2` and `g ≥ 1`, an effective divisor
  `D` of degree `ng` is linearly equivalent to `n` times an effective divisor of degree `g`.
  With `b₀`, `r₀` two families of `g` distinct places, disjoint, of `ℓ = 1`
  (`FunctionField.exists_injective_riemannRochDim_sumPlaces_eq_one`, twice) and
  `A = nB₀ + R₀`, the dominance theorem produces `b`, `r` with `nB + R ∼ A ∼ R + D`, whence
  `D ∼ nB`.
* `FunctionField.isPicZeroDivisible`: the theorem. For `n = 1` there is nothing to prove; in genus
  zero every class of degree zero is trivial, by the first item; otherwise a class of degree zero
  is shifted by `ng` times a place — of degree one, the constants being algebraically closed —
  to a class of degree `ng ≥ g`, which contains an effective divisor, to which the second item
  applies.

**The class-group form**, `ClassGroup.exists_pow_eq_of_isAlgClosed`: the class group of a
Dedekind domain of finite type over `k` — the coordinate ring of a smooth affine curve — is
divisible. It is the theorem read through `Mathlib/NumberTheory/FunctionField/ClassGroup.lean`,
which presents such a ring as an affine chart and its class group as a quotient of `Pic⁰`; a
field, whose class group is trivial, is the one case that needs no curve. This is the form in
which Hanselka uses Theorem 4.1, and its real form, for a Dedekind domain of finite type over `ℝ`
containing a square root of `-1`, is in `Mathlib/NumberTheory/FunctionField/Divisible/Real.lean`.

**The universes.** The dimension count takes `k` and `F` in one universe: the curve is a scheme
over `Spec k`, so the section ring, a subring of `F[X]`, and `k` must live in the same universe.
The statement here has `k` and `F` in arbitrary universes, and is obtained from the one-universe
form applied to the copy `⊥` of `k` inside `F` — algebraically closed
(`IntermediateField.isAlgClosed_bot`), of characteristic zero, and with `F` a function field over
it (`Algebra.IsFunctionField.bot`) — through `FunctionField.isPicZeroDivisible_iff_of_surjective`:
the places, the divisors and the Picard group of `F` are the same over `k` and over `⊥`.
-/

open IntermediateField

namespace FunctionField

universe u

section Effective

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F] [CharZero k]

/-- **A class of degree at least `g` contains an effective divisor**: by Riemann's inequality
`ℓ(D) ≥ deg D + 1 - g ≥ 1`, so some nonzero `z` has `div z + D ≥ 0`. -/
theorem Pic.exists_nonneg_mk_eq {D : Divisor k F} (hD : genus k F ≤ Divisor.deg D) :
    ∃ E : Divisor k F, 0 ≤ E ∧ Divisor.deg E = Divisor.deg D ∧ Pic.mk k F E = Pic.mk k F D := by
  obtain ⟨z, hz, hE⟩ := exists_ne_zero_mem_riemannRochSpace (D := D) (by have := riemann D; lia)
  refine ⟨divisor k z + D, hE, ?_, ?_⟩
  · rw [map_add, deg_divisor, zero_add]
  · rw [map_add, Pic.mk_divisor, zero_add]

end Effective

section Count

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]
  [CharZero k] [IsAlgClosed k]

/-- **Every effective divisor of degree `ng` is linearly equivalent to `n` times an effective
divisor of degree `g`**, for `n ≥ 2` and `g ≥ 1`: the dimension count of
`FunctionField.exists_isIncidence`, run for the curve's own divisor `A = nB₀ + R₀`. -/
theorem exists_nsmul_mk_sumPlaces_eq {n g : ℕ} (hn : 2 ≤ n) (hg : (g : ℤ) = genus k F)
    (hg1 : 1 ≤ g) {D : Divisor k F} (hD : 0 ≤ D) (hdeg : Divisor.deg D = n * g) :
    ∃ b : Fin g → Place k F, n • Pic.mk k F (sumPlaces b) = Pic.mk k F D := by
  -- the good point: `B₀`, `R₀` disjoint reduced of degree `g` with `ℓ = 1`
  obtain ⟨b₀, hb₀, -, hℓB⟩ :=
    exists_injective_riemannRochDim_sumPlaces_eq_one (k := k) (F := F) ∅ Set.finite_empty hg.le
  obtain ⟨r₀, hr₀, hr₀b, hℓR⟩ :=
    exists_injective_riemannRochDim_sumPlaces_eq_one (Set.range b₀) (Set.finite_range b₀) hg.le
  have hbr : ∀ i j, b₀ i ≠ r₀ j := fun i j h ↦ hr₀b j ⟨i, h⟩
  -- `deg A = ng + g ≥ 2g + 1`
  have hA : 2 * genus k F + 1 ≤ Divisor.deg (n • sumPlaces b₀ + sumPlaces r₀) := by
    rw [map_add, map_nsmul, deg_sumPlaces, deg_sumPlaces, Fintype.card_fin, nsmul_eq_mul, ← hg]
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have hg1' : (1 : ℤ) ≤ g := by exact_mod_cast hg1
    nlinarith
  obtain ⟨d, rfl⟩ := exists_sumPlaces_eq hD (by rw [hdeg]; rfl)
  obtain ⟨b, r, h₁, h₂⟩ := exists_isIncidence hA hn hg hb₀ hr₀ hbr hℓB hℓR rfl d
  refine ⟨b, ?_⟩
  -- `nB + R ∼ A ∼ R + D` gives `nB ∼ D`
  rw [map_add, map_nsmul] at h₁
  rw [map_add, add_comm] at h₂
  exact add_right_cancel (h₁.trans h₂.symm)

/-- The theorem with `k` and `F` in one universe, the universe of the curve. -/
private theorem isPicZeroDivisible_aux : IsPicZeroDivisible k F := by
  intro n hn c hc
  obtain ⟨D, rfl⟩ := Pic.mk_surjective (k := k) (F := F) c
  rw [Pic.deg_mk] at hc
  have hg : (((genus k F).toNat : ℕ) : ℤ) = genus k F := Int.toNat_of_nonneg genus_nonneg
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · -- `n = 1`
    obtain rfl : n = 1 := by lia
    exact ⟨_, one_nsmul _⟩
  rcases Nat.eq_zero_or_pos (genus k F).toNat with hg0 | hg1
  · -- genus zero: a class of degree zero contains an effective divisor of degree zero
    obtain ⟨E, hE, hEdeg, hEmk⟩ := Pic.exists_nonneg_mk_eq (D := D) (by rw [hc, ← hg, hg0]; rfl)
    rw [Divisor.eq_zero_of_nonneg_of_deg_nonpos hE (by rw [hEdeg, hc]), map_zero] at hEmk
    exact ⟨0, by rw [smul_zero, hEmk]⟩
  · -- shift the class to degree `ng` by a place, which has degree one, and count
    obtain ⟨p⟩ : Nonempty (Place k F) := inferInstance
    have hdeg : Divisor.deg (D + (n * (genus k F).toNat) • Finsupp.single p 1) =
        n * (genus k F).toNat := by
      rw [map_add, map_nsmul, hc, Divisor.deg_single, Place.degree_eq_one, zero_add,
        nsmul_eq_mul]
      push_cast
      ring
    obtain ⟨E, hE, hEdeg, hEmk⟩ := Pic.exists_nonneg_mk_eq
      (D := D + (n * (genus k F).toNat) • Finsupp.single p 1) (by
        rw [hdeg]
        have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn2
        have hg1' : (1 : ℤ) ≤ (genus k F).toNat := by exact_mod_cast hg1
        nlinarith)
    obtain ⟨b, hb⟩ := exists_nsmul_mk_sumPlaces_eq hn2 hg hg1 hE (hEdeg.trans hdeg)
    refine ⟨Pic.mk k F (sumPlaces b) - (genus k F).toNat • Pic.mk k F (Finsupp.single p 1), ?_⟩
    rw [smul_sub, hb, hEmk, map_add, map_nsmul, ← mul_smul, add_sub_cancel_right]

end Count

/-- **The Jacobian of a curve over an algebraically closed field of characteristic zero is
divisible** (Hanselka, Theorem 4.1, in its geometric form): for a function field `F` of one
variable over `k` algebraically closed of characteristic zero, every divisor class of degree
zero is `n` times a divisor class, for every `n ≠ 0`.

The dimension count behind it (`FunctionField.exists_isIncidence`) takes `k` and `F` in one
universe; the statement in arbitrary universes follows from that one applied to the copy `⊥` of
`k` inside `F`, over which the places, the divisors and the Picard group of `F` are the same. -/
theorem isPicZeroDivisible (k F : Type*) [Field k] [IsAlgClosed k] [CharZero k] [Field F]
    [Algebra k F] [Algebra.IsFunctionField k F] : IsPicZeroDivisible k F :=
  (isPicZeroDivisible_iff_of_surjective (k' := ↥(⊥ : IntermediateField k F)) fun x ↦
    ⟨botEquiv k F x, by rw [← botEquiv_symm, AlgEquiv.symm_apply_apply]⟩).2
    isPicZeroDivisible_aux

/-- The Jacobian is divisible, in Mathlib's vocabulary: `Pic⁰` is `DivisibleBy` the natural
numbers. The `n`-th root of a class of degree zero is again of degree zero
(`FunctionField.deg_eq_zero_of_nsmul_eq`). -/
noncomputable instance Pic0.instDivisibleBy (k F : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] [Algebra.IsFunctionField k F] : DivisibleBy ↥(Pic0 k F) ℕ :=
  divisibleByOfSMulRightSurj _ _ fun {n} hn ⟨c, hc⟩ ↦
    have ⟨b, hb⟩ := isPicZeroDivisible k F n hn c hc
    ⟨⟨b, deg_eq_zero_of_nsmul_eq hn hb hc⟩, Subtype.ext hb⟩

end FunctionField

/-- **Hanselka's Theorem 4.1**, in its ring-theoretic form: the class group of a Dedekind domain
that is a finitely generated algebra over an algebraically closed field of characteristic zero —
the coordinate ring of a smooth affine curve — is divisible.

Such a ring is either a field, whose class group is trivial, or an affine chart of its fraction
field (`FunctionField.exists_chart_eq_range`), and then its class group is a quotient of the
Picard group (`ClassGroup.exists_pow_eq_of_isPicZeroDivisible`), whose degree-zero part is
divisible (`FunctionField.isPicZeroDivisible`). -/
theorem ClassGroup.exists_pow_eq_of_isAlgClosed (k : Type*) {R : Type*} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra.FiniteType k R]
    {n : ℕ} (hn : n ≠ 0) (C : ClassGroup R) :
    ∃ D, D ^ n = C := by
  rcases em (IsField R) with hR | hR
  · -- a field is a principal ideal ring, so its class group is trivial
    let _ := hR.toField
    have : Subsingleton (ClassGroup R) :=
      Fintype.card_le_one_iff_subsingleton.1 (card_classGroup_eq_one (R := R)).le
    exact ⟨1, Subsingleton.elim _ _⟩
  · have := FunctionField.isFunctionField_of_not_isField (F := FractionRing R) k hR
    exact ClassGroup.exists_pow_eq_of_isPicZeroDivisible k hR
      (FunctionField.isPicZeroDivisible k (FractionRing R)) hn C
