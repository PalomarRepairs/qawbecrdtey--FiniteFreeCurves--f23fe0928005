module

public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

/-!
# Rolle's theorem on a half-line

Destined for `Mathlib/Analysis/Calculus/LocalExtr/Rolle.lean`, next to
`exists_hasDerivAt_eq_zero'`, which is the same statement on a bounded open interval. The
mirror statement at `-∞` is proved by the chain rule along `x ↦ -x`, `HasDerivAt.comp`, so the
merge would cost that file an import of `Mathlib/Analysis/Calculus/Deriv/Comp.lean`, which it
does not have at present.

If `f` takes the value `l` at `a` and tends to `l` at `+∞`, and is differentiable on `(a, ∞)`,
then its derivative vanishes somewhere on `(a, ∞)`: either `f` is constant there, or it has an
interior extremum on a large enough `[a, b]`. The mirror statement on `(-∞, a)` follows by
`x ↦ -x`.

Used in `FiniteFreeCurves/Score/HermiteRoots.lean` for the two outermost roots of a heat
polynomial, found as critical points of `H_{n,τ}(x) e^{-x²/(2τ)}` beyond the extreme roots of
`H_{n,τ}`.
-/

open Set Filter Topology

variable {f f' : ℝ → ℝ} {a l : ℝ}

/-- **Rolle's theorem** on `[a, ∞)`: if `f a = l`, `f` is continuous at `a` from the right,
differentiable on `(a, ∞)`, and `f x → l` as `x → +∞`, then `f' c = 0` for some `c > a`. -/
theorem exists_hasDerivAt_eq_zero_of_tendsto_atTop (hfa : f a = l)
    (hfc : ContinuousWithinAt f (Ici a) a) (hft : Tendsto f atTop (𝓝 l))
    (hff' : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x) : ∃ c ∈ Ioi a, f' c = 0 := by
  by_cases! h : ∀ x ∈ Ioi a, f x = l
  · -- `f` is constant on `(a, ∞)`
    refine ⟨a + 1, by simp, ?_⟩
    have hmem : Ioi a ∈ 𝓝 (a + 1) := Ioi_mem_nhds (by linarith)
    have h1 : HasDerivAt (fun _ ↦ l) (f' (a + 1)) (a + 1) :=
      (hff' (a + 1) (by simp)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun x hx ↦ (h x hx).symm)
    exact h1.unique (hasDerivAt_const _ _)
  obtain ⟨x₀, hx₀, hne⟩ := h
  wlog hlt : l < f x₀ generalizing f f' l
  · have hlt' : -l < -f x₀ := neg_lt_neg (lt_of_le_of_ne (not_lt.1 hlt) hne)
    obtain ⟨c, hc, hc'⟩ := this (f := -f) (f' := -f') (l := -l) (by simp [hfa]) hfc.neg hft.neg
      (fun x hx ↦ (hff' x hx).neg) (by simpa using hne) hlt'
    exact ⟨c, hc, by simpa using hc'⟩
  -- `f` exceeds `l` at `x₀`; on a large `[a, b]` its maximum is attained in the interior
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1 (hft.eventually (Iio_mem_nhds hlt))
  set b := max b₀ (x₀ + 1) with hb
  have hx₀b : x₀ < b := by rw [hb]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hab : a < b := hx₀.trans hx₀b
  have hcont : ContinuousOn f (Icc a b) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · exact hfc.mono Icc_subset_Ici_self
    · exact (hff' x hax).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hcont
  have hfx₀ : f x₀ ≤ f c := hmax ⟨hx₀.le, hx₀b.le⟩
  have hca : c ≠ a := by
    rintro rfl
    exact absurd (hfa ▸ hlt.trans_le hfx₀) (lt_irrefl _)
  have hcb : c ≠ b := by
    intro hcb
    rw [hcb] at hfx₀
    exact absurd (hb₀ b (le_max_left _ _)) (not_lt.2 hfx₀)
  have hc' : c ∈ Ioo a b := ⟨lt_of_le_of_ne hc.1 (Ne.symm hca), lt_of_le_of_ne hc.2 hcb⟩
  exact ⟨c, hc'.1, (hmax.isLocalMax (Icc_mem_nhds hc'.1 hc'.2)).hasDerivAt_eq_zero (hff' c hc'.1)⟩

/-- **Rolle's theorem** on `(-∞, a]`: if `f a = l`, `f` is continuous at `a` from the left,
differentiable on `(-∞, a)`, and `f x → l` as `x → -∞`, then `f' c = 0` for some `c < a`. -/
theorem exists_hasDerivAt_eq_zero_of_tendsto_atBot (hfa : f a = l)
    (hfc : ContinuousWithinAt f (Iic a) a) (hft : Tendsto f atBot (𝓝 l))
    (hff' : ∀ x ∈ Iio a, HasDerivAt f (f' x) x) : ∃ c ∈ Iio a, f' c = 0 := by
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_zero_of_tendsto_atTop (f := fun x ↦ f (-x))
    (f' := fun x ↦ -f' (-x)) (a := -a) (l := l) (by simpa using hfa)
    (by
      have h1 : ContinuousWithinAt f (Iic a) (-(-a)) := by rwa [neg_neg]
      exact h1.comp continuous_neg.continuousWithinAt fun x hx ↦ show -x ≤ a from neg_le.1 hx)
    (hft.comp tendsto_neg_atTop_atBot)
    (fun x hx ↦ by
      have := (hff' (-x) (show -x < a from neg_lt.1 hx)).comp x (hasDerivAt_neg' x)
      rw [Function.comp_def] at this
      simpa using this)
  exact ⟨-c, show -c < a from neg_lt.1 hc, by simpa using hc'⟩
