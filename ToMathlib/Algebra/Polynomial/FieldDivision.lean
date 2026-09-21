module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import ToMathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# A root of a polynomial with squarefree root multiset is a simple root

Destined for `Mathlib/Algebra/Polynomial/FieldDivision.lean`, next to
`Polynomial.one_lt_rootMultiplicity_iff_isRoot`, which is what the proof uses; the other
ingredient, `Polynomial.count_roots`, is in `Mathlib/Algebra/Polynomial/Roots.lean`, which that
file already imports, so the merge would cost no new import.

`Polynomial.roots.Nodup` is the usual way to say "the roots of `p` are pairwise distinct" (it is
the `nodup` field of `FiniteFree.SimpleRooted`), and what one wants from it at a root `x` is
that `p'(x) ≠ 0`, so that the implicit-function theorem applies there. That is
`eval_derivative_ne_zero_of_roots_nodup`: a multiplicity of at least two would make `x` a common
root of `p` and `p'`.
-/

namespace Polynomial

/-- At a root of a polynomial whose roots are pairwise distinct, the derivative does not
vanish. -/
theorem eval_derivative_ne_zero_of_roots_nodup {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (hp : p ≠ 0) (hnd : p.roots.Nodup) {x : R} (hx : p.eval x = 0) :
    (derivative p).eval x ≠ 0 := fun hd ↦
  not_nodup_roots_of_one_lt_rootMultiplicity ((one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨hx, hd⟩)
    hnd

end Polynomial
