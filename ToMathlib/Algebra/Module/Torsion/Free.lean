module

public import Mathlib.Algebra.Module.Torsion.Free

@[expose] public section

/-!
# A nonzero multiple of an injective family is injective

Destined for `Mathlib/Algebra/Module/Torsion/Free.lean`, the home of `smul_right_injective`,
from which the proof is one line; the merge would cost no new import.

Mathlib's `smul_right_injective M hc : Function.Injective ((c • ·) : M → M)` composes with an
injective `f : ι → M` to give the injectivity of `c • f`, but the composite has the *syntactic*
shape `Function.Injective ((fun x ↦ c • x) ∘ f)`. That is definitionally `c • f` for the
pointwise action on `ι → M` and not syntactically equal to it, so a hypothesis produced that way
cannot be rewritten in, and every use has to pin the implicit argument of whatever lemma
consumes it. Stating the conclusion as `Function.Injective (c • f)` removes the problem at the
source; `FiniteFreeCurves/Equality/` used the composite six times before this was extracted.
-/

/-- A nonzero scalar multiple of an injective family is injective, stated for the pointwise
action on `ι → M` rather than for the composition with `(c • ·)`. -/
theorem Function.Injective.const_smul {ι R M : Type*} [Semiring R] [IsCancelMulZero R]
    [AddCommMonoid M] [Module R M] [Module.IsTorsionFree R M] {f : ι → M}
    (hf : Function.Injective f) {c : R} (hc : c ≠ 0) : Function.Injective (c • f) :=
  (smul_right_injective M hc).comp hf
