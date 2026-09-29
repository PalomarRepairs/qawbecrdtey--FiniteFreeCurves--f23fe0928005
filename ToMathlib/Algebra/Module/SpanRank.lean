module

public import Mathlib.Algebra.Module.SpanRank

@[expose] public section

/-!
# Two bounds on the number of generators of a submodule

Destined for `Mathlib/Algebra/Module/SpanRank.lean`, whose `spanRank_sup_le_sum_spanRank` and
`spanFinrank_span_le_ncard_of_finite` they specialise; the merge costs no import.

* `Submodule.spanFinrank_sup_le_of_fg`: a sum of two finitely generated submodules needs at most
  the sum of their numbers of generators.
* `Submodule.spanFinrank_span_range_le`: the span of `n` elements needs at most `n` generators.
-/

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

theorem spanFinrank_sup_le_of_fg {p q : Submodule R M} (hp : p.FG) (hq : q.FG) :
    (p ⊔ q).spanFinrank ≤ p.spanFinrank + q.spanFinrank := by
  have h := Submodule.spanRank_sup_le_sum_spanRank (p := p) (q := q)
  rw [hp.spanRank_eq_spanFinrank, hq.spanRank_eq_spanFinrank, ← Nat.cast_add,
    (hp.sup hq).spanRank_le_iff] at h
  exact_mod_cast h

theorem spanFinrank_span_range_le {n : ℕ} (c : Fin n → M) :
    (Submodule.span R (Set.range c)).spanFinrank ≤ n := by
  classical
  have : Set.range c = ↑(Finset.univ.image c) := by simp
  rw [this]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (by simp)

end Submodule
