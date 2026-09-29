module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.InvSubmonoid

@[expose] public section

/-!
# The localization of an algebra at one element

Destined for `Mathlib/RingTheory/Localization/Away/Basic.lean`; the merge would cost it the
imports of `Mathlib/RingTheory/FiniteType.lean` and
`Mathlib/RingTheory/Localization/InvSubmonoid.lean` (for `IsLocalization.finiteType_of_monoid_fg`).

For a `k`-algebra `S` and `f : S`, the localization `S[1/f]`:

* `Localization.Away.instFiniteType`: is of finite type over `k` when `S` is;
* `Localization.Away.isDomain_of_ne_zero`, `faithfulSMul_of_ne_zero`: is a domain containing `S`
  when `S` is a domain and `f ≠ 0`;
* `Localization.Away.algHom_ext`: two algebra maps out of it agreeing on `S` are equal;
* `Localization.Away.algHomOfNeZero`: a `k`-algebra map `w : S → T` into a field with `w f ≠ 0`
  extends to `S[1/f]`, and `algHomOfNeZero_comp` says it extends `w`.
-/

namespace Localization.Away

variable {k S : Type*} [CommRing k] [CommRing S] [Algebra k S] (f : S)

instance instFiniteType [Algebra.FiniteType k S] : Algebra.FiniteType k (Localization.Away f) :=
  Algebra.FiniteType.trans (S := S) inferInstance
    (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers f) (Localization.Away f))

variable [IsDomain S] {f}

theorem isDomain_of_ne_zero (hf : f ≠ 0) : IsDomain (Localization.Away f) :=
  IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf)

theorem faithfulSMul_of_ne_zero (hf : f ≠ 0) : FaithfulSMul S (Localization.Away f) :=
  (faithfulSMul_iff_algebraMap_injective S _).2
    (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hf))

omit [IsDomain S] in
theorem algHom_ext {T : Type*} [CommRing T] [Algebra k T] {g g' : Localization.Away f →ₐ[k] T}
    (h : g.comp (IsScalarTower.toAlgHom k S (Localization.Away f)) =
      g'.comp (IsScalarTower.toAlgHom k S (Localization.Away f))) : g = g' := by
  refine AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers f) ?_)
  ext s
  exact AlgHom.congr_fun h s

omit [IsDomain S] in
/-- An algebra map `w : S → T` into a field with `w f ≠ 0` extends to the localization `S[1/f]`:
Mathlib's `IsLocalization.Away.liftAlgHom`, with the unit hypothesis read in a field. -/
noncomputable def algHomOfNeZero {T : Type*} [Field T] [Algebra k T] (w : S →ₐ[k] T)
    (hw : w f ≠ 0) : Localization.Away f →ₐ[k] T :=
  IsLocalization.Away.liftAlgHom f (isUnit_iff_ne_zero.2 hw)

omit [IsDomain S] in
@[simp]
theorem algHomOfNeZero_comp {T : Type*} [Field T] [Algebra k T] (w : S →ₐ[k] T) (hw : w f ≠ 0) :
    (algHomOfNeZero w hw).comp (IsScalarTower.toAlgHom k S (Localization.Away f)) = w := by
  ext s
  simp [algHomOfNeZero]

end Localization.Away
