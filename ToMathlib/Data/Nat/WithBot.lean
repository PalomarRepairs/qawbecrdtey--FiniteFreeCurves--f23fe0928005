module

public import Mathlib.Data.Nat.WithBot

@[expose] public section

/-!
# A strict inequality in `WithBot ℕ`

Destined for `Mathlib/Data/Nat/WithBot.lean`. `WithBot ℕ` has no `SuccAddOrder` instance at this
version, so `Order.lt_add_one_iff` does not apply to it; this is the case of it that the
degree-reduction of `LinearMap.BilinForm.IsDominant.exists_forall_degree_apply_sub_lt` needs.
No new import is needed.
-/

/-- In `WithBot ℕ`, `a < b + (N + 1)` and `a ≠ b + N` give `a < b + N` when `b ≠ ⊥`. -/
theorem Nat.WithBot.lt_add_of_lt_add_succ_of_ne {a b : WithBot ℕ} {N : ℕ} (hb : b ≠ ⊥)
    (h : a < b + ((N + 1 : ℕ) : WithBot ℕ)) (hne : a ≠ b + N) : a < b + N := by
  obtain ⟨b, rfl⟩ := WithBot.ne_bot_iff_exists.1 hb
  induction a with
  | bot =>
    exact WithBot.bot_lt_iff_ne_bot.2
      (WithBot.add_ne_bot.2 ⟨WithBot.coe_ne_bot, WithBot.coe_ne_bot⟩)
  | coe a =>
    rw [Nat.cast_withBot, ← WithBot.coe_add, WithBot.coe_lt_coe] at h ⊢
    rw [Nat.cast_withBot, ← WithBot.coe_add, Ne, WithBot.coe_inj] at hne
    lia

