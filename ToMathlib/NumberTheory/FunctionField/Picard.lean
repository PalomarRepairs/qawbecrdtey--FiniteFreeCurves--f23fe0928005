module

public import ToMathlib.NumberTheory.FunctionField.Divisor

@[expose] public section

/-!
# The Picard group of a function field of one variable

Destined for a new file `Mathlib/NumberTheory/FunctionField/Picard.lean`, above
`Mathlib/NumberTheory/FunctionField/Divisor.lean`. Being a new file it costs no import of an
existing one, and it needs nothing beyond `Divisor.lean`.

The divisor class group of `F/k` is the divisors modulo the principal ones. Because a principal
divisor has degree zero (`FunctionField.deg_divisor`, Stichtenoth I.4.11) the degree descends to
it, and its kernel `Pic⁰` is the group whose divisibility is the geometric input of the
Helton–Vinnikov chain (Hanselka's Theorem 4.1), proved in
`Mathlib/NumberTheory/FunctionField/Divisible.lean`.

* `FunctionField.Pic`: the Picard group, with `FunctionField.Pic.mk` the class of a divisor;
* `FunctionField.Pic.deg`: the degree of a class, and `FunctionField.Pic0` its kernel. Over an
  algebraically closed `k` every place has degree one (`FunctionField.Place.degree_eq_one`, in
  `Place.lean`), so every class may be shifted to degree zero by a single place;
* `FunctionField.IsPicZeroDivisible`: the statement that `Pic⁰` is a divisible group — for a
  curve over an algebraically closed field this is the surjectivity of multiplication by `n` on
  the Jacobian. It is proved in `Mathlib/NumberTheory/FunctionField/Divisible.lean`.
* `FunctionField.Pic.congr` and `FunctionField.isPicZeroDivisible_iff_of_surjective`: **neither
  the Picard group nor the divisibility of `Pic⁰` sees the presentation of the constants** —
  when `k'` is the image of `k` the two Picard groups are identified, with the same degrees.
  Applied to the copy `⊥` of `k` inside `F`, this is how the
  divisibility, proved with `k` and `F` in one universe, reaches a base field of another.
-/

open Module

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

variable (k F) in
/-- The **Picard group**, or divisor class group, of `F/k`: divisors modulo principal divisors. -/
abbrev Pic : Type _ := Divisor k F ⧸ principalDivisors k F

variable (k F) in
/-- The class of a divisor in the Picard group. -/
noncomputable abbrev Pic.mk : Divisor k F →+ Pic k F :=
  QuotientAddGroup.mk' (principalDivisors k F)

theorem Pic.mk_surjective : Function.Surjective (Pic.mk k F) :=
  QuotientAddGroup.mk'_surjective _

/-- Two divisors have the same class exactly when they differ by a principal divisor. The
generator may be taken nonzero: `divisor k 0` is `0`, which is also `divisor k 1`. -/
theorem Pic.mk_eq_mk_iff {D E : Divisor k F} :
    Pic.mk k F D = Pic.mk k F E ↔ ∃ x : F, x ≠ 0 ∧ divisor k x = D - E := by
  rw [QuotientAddGroup.mk'_eq_mk']
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, h⟩
    rcases eq_or_ne x 0 with rfl | hx
    · rw [divisor_zero, add_zero] at h
      exact ⟨1, one_ne_zero, by rw [divisor_one, h, sub_self]⟩
    · exact ⟨x⁻¹, inv_ne_zero hx, by rw [divisor_inv, ← h]; abel⟩
  · rintro ⟨x, -, hx⟩
    exact ⟨divisor k x⁻¹, ⟨x⁻¹, rfl⟩, by rw [divisor_inv, hx]; abel⟩

theorem Pic.mk_divisor (x : F) : Pic.mk k F (divisor k x) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩

section ChangeOfConstants

variable {k' : Type*} [Field k'] [Algebra k' F] [Algebra k k'] [IsScalarTower k k' F]
  [Algebra.IsFunctionField k' F] (hk : Function.Surjective (algebraMap k k'))

/-- **The Picard group does not see the presentation of the constants**: when `k'` is the image
of `k`, the Picard groups over `k` and over `k'` are identified along `FunctionField.Divisor.congr`,
which carries principal divisors to principal divisors. -/
noncomputable def Pic.congr : Pic k F ≃+ Pic k' F :=
  QuotientAddGroup.congr _ _ (Divisor.congr hk) (map_congr_principalDivisors hk)

theorem Pic.congr_mk (D : Divisor k F) :
    Pic.congr hk (Pic.mk k F D) = Pic.mk k' F (Divisor.congr hk D) :=
  rfl

end ChangeOfConstants

/-! ### The degree of a divisor class -/

section CharZero

variable [CharZero k]

variable (k F) in
/-- The degree of a divisor class: well defined because a principal divisor has degree zero
(`FunctionField.deg_divisor`). -/
noncomputable def Pic.deg : Pic k F →+ ℤ :=
  QuotientAddGroup.lift _ Divisor.deg (by rintro _ ⟨x, rfl⟩; exact deg_divisor x)

theorem Pic.deg_mk (D : Divisor k F) : Pic.deg k F (Pic.mk k F D) = Divisor.deg D := rfl

variable (k F) in
/-- `Pic⁰`: the divisor classes of degree zero. For a curve over an algebraically closed field
these are the points of the Jacobian. -/
noncomputable def Pic0 : AddSubgroup (Pic k F) := (Pic.deg k F).ker

@[simp]
theorem mem_Pic0_iff {c : Pic k F} : c ∈ Pic0 k F ↔ Pic.deg k F c = 0 := Iff.rfl

variable (k F) in
/-- **The Jacobian of `F/k` is a divisible group**, as a statement: for every `n ≠ 0`, every
divisor class of degree zero is `n` times a divisor class. The multiple is automatically of
degree zero (`FunctionField.deg_eq_zero_of_nsmul_eq`). -/
def IsPicZeroDivisible : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ c : Pic k F, Pic.deg k F c = 0 → ∃ b : Pic k F, n • b = c

theorem deg_eq_zero_of_nsmul_eq {n : ℕ} (hn : n ≠ 0) {b c : Pic k F} (h : n • b = c)
    (hc : Pic.deg k F c = 0) : Pic.deg k F b = 0 := by
  have : (n : ℤ) * Pic.deg k F b = 0 := by
    rw [← hc, ← h, map_nsmul, nsmul_eq_mul]
  have hn' : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hn
  exact (mul_eq_zero.1 this).resolve_left hn'

section ChangeOfConstants

variable {k' : Type*} [Field k'] [Algebra k' F] [Algebra k k'] [IsScalarTower k k' F]
  [Algebra.IsFunctionField k' F] [CharZero k'] (hk : Function.Surjective (algebraMap k k'))

/-- The degree of a class is the same over `k` and over `k'`. -/
@[simp]
theorem Pic.deg_congr (c : Pic k F) : Pic.deg k' F (Pic.congr hk c) = Pic.deg k F c := by
  obtain ⟨D, rfl⟩ := Pic.mk_surjective (k := k) (F := F) c
  rw [Pic.congr_mk, Pic.deg_mk, Pic.deg_mk, Divisor.deg_congr]

include hk in
/-- **Divisibility of `Pic⁰` does not see the presentation of the constants.** The case
`k' = ⊥` is what transports the divisibility, proved with `k` and `F` in one universe, to a
base field of another. -/
theorem isPicZeroDivisible_iff_of_surjective :
    IsPicZeroDivisible k F ↔ IsPicZeroDivisible k' F := by
  constructor
  · intro H n hn c hc
    obtain ⟨b, hb⟩ := H n hn ((Pic.congr hk).symm c) (by
      rw [← Pic.deg_congr hk, AddEquiv.apply_symm_apply, hc])
    exact ⟨Pic.congr hk b, by rw [← map_nsmul, hb, AddEquiv.apply_symm_apply]⟩
  · intro H n hn c hc
    obtain ⟨b, hb⟩ := H n hn (Pic.congr hk c) (by rw [Pic.deg_congr, hc])
    exact ⟨(Pic.congr hk).symm b, by rw [← map_nsmul, hb, AddEquiv.symm_apply_apply]⟩

end ChangeOfConstants

end CharZero

end FunctionField
