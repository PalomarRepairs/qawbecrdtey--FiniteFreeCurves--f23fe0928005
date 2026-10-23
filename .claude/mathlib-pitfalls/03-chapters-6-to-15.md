# Pitfalls 3: the paper's §§3–8 and Appendices A–B (`Curve/` to `Outlook/`)

Sources: records/20260919_091713–20260921_070719.

**Matrices**
- `rw [← Matrix.diag_apply]` fails (pattern `?A ?i ?i`): `congrFun` on the function equation.
- `simp` on `(1ᵀ * diagonal z * 1) i j = 0` expands into sums: rewrite `transpose_one`,
  `Matrix.one_mul`, `Matrix.mul_one`, `diagonal_apply_ne` instead.
- No `Matrix.mul_eq_one_comm`: root `mul_eq_one_comm` (`IsDedekindFiniteMonoid`; the matrix
  instance is in `LinearAlgebra/Matrix/SemiringInverse.lean`).
- `Module.finrank ℝ (p ⊔ q)`: "failed to synthesize Max Type" — write `↥(p ⊔ q)`.

**Polynomials**
- `coeff_X_pow` gives `if n = k`, displayed after `coeff_sub` as `if k + 3 = 2`: the `ite_eq_right`
  proof must be `¬(k + 3 = 2)`. State coefficient lemmas of `X ^ 2 - C w` for a generic `w`.
- `ring` cannot compute with `C (14/3)` (an atom; `module`/`linear_combination` do not help):
  prove such identities pointwise with `Polynomial.funext`, applying `derivative_C`/`coeff_C` in a
  `simp only` before it. Fold a `def` back with a `rfl` lemma (`tangentPoly_eq`).
- `SimpleRooted.nodup` is a positive field (after `refine`, `intro` fails): use
  `SimpleRooted.rootMultiplicity_le_one`/`simpleRooted_of_rootMultiplicity_le_one`.
- A lemma about `sortedRoots n (…)` does not `rw` inside `rootMap` (a `def`): quote it as a `have`
  in the `rootMap` spelling. `Polynomial/SmoothRoots.lean` has no `k = 0` version: never need
  continuity of ordered roots of a merely continuous family.
- `Polynomial.coeff_eq_zero_of_natDegree_lt` matches the first `?p.coeff ?n` (in
  `p.coeff d • q.coeff m`, the scalar): pin `(p := …) (n := …)`.
- `basisOfLinearIndependentOfCardEqFinrank` needs `[Nonempty ι]` (fails at `n = 0`): use the primed
  one (`[FiniteDimensional K V]`, `@[simp]` coe lemma). `pow_two a : a ^ 2 = a * a` (not `sq`).
- `MvPolynomial.funext`, `bind₁`, `funext_set` are not reachable from
  `RingTheory/MvPolynomial/Homogeneous.lean` (`IsHomogeneous.funext` is); `comp_aeval`/
  `aeval_bind₁` compose substitutions.

**Finsets, combinatorics, `decide`**
- `#{i | p i}` in a `def` over `ℝ` needs `noncomputable`. `Multiset.count_map` yields
  `filter (fun a ↦ b = f a)` (reversed): `simp only [eq_comm]`, `rfl`. `Finset.card_le_univ` already
  gives `Fintype.card α`. `Multiset.mem_map.2` wants `∈ univ.val` (`by simp`).
- `rw [Prod.ext_iff] at h` leaves `(u, v).1` unreduced (`congrArg Prod.fst h`); `simpa` does not
  reduce `(⟨0, _⟩ : Fin n) = ⟨1, _⟩` to `False` (`congrArg Fin.val` first).
- `Finset.sum_subset h hf` runs small → big: `rw [← Finset.sum_subset …]`, side goal via
  `simp only [mem_range, not_lt] at hk2`. `Finset.sum_comm'` needs its target fixed by a `calc`
  step. No `Finset.sum_pos_iff_exists_pos` (`Nat.pos_iff_ne_zero`, `Finset.sum_eq_zero_iff`).
- `Finset.card_erase_of_mem (mem_filter.2 ⟨mem_univ i, rfl⟩)` guesses the wrong finset: bind the
  membership as a `have`, finset ascribed. `Monotone fun i ↦ -f i.rev` needs `fun i : Fin n`.
- `![a, b, c] 2` is `rfl` but `simp`/`norm_num` do not evaluate it (indices 0, 1 are fine): add a
  `have : ![…] 2 = … := rfl` to the `rw` set *before* `norm_num`, which rewrites `-1/2` to
  `-(1/2)` inside `![…]`. `norm_num` gives `1/2`, not `2⁻¹`.
- `decide` cannot evaluate `Composition.index` (`Nat.find`) or `Equiv.Perm.cycleType`: use
  `Composition.val_index_eq_of` + `fin_cases` + `decide`, and `List.formPerm`
  (`List.isCycle_formPerm`, `support_formPerm_of_nodup`, `IsCycle.cycleType`); `decide` works on
  `Composition.sizeUpTo` of a literal block list with the type ascribed.
- `⨅ z ∈ S, f z` is wrong for a real infimum (`⨅ _ : False, a = sInf ∅ = 0`): `⨅ z : ↥S, f z`.
- `Fintype.expect_add_distrib` does not exist (`Finset.expect_add_distrib`, or
  `Fintype.expect_eq_sum_div_card` + sum lemmas).
- `simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]` is unpredictable: `simp only
  [mul_sum]`, then `← sum_sub_distrib, ← sum_add_distrib`, `sum_congr`, `ring`.
- `Finset.card_univ`/`NoZeroSMulDivisors` are not in scope in
  `Algebra/BigOperators/Group/Finset/Basic.lean` (`Finset.card_pos`, `IsAddTorsionFree`);
  `field_simp`/`linear_combination` not below `RingTheory/Polynomial/Wronskian.lean` (`obtain ⟨c,
  hc⟩ : ∃ c, a = c * b := ⟨a / b, (div_mul_cancel₀ _ h).symm⟩`, then `ring`).

**Calculus and analysis**
- `ContinuousAt.comp`, `ContDiffAt.comp`, `HasFDerivAt.comp` unify `g ∘ f` from the *first*
  argument and pick the wrong split: `refine ContinuousAt.comp ?_ hf`, rewrite the goal to
  `entropy ∘ F`, or pass `(f := fun s ↦ (s, s))` with a typed inner `have`
  (`contDiffAt_id.prodMk contDiffAt_id` is `fun x ↦ (id x, id x)`).
- `HasDerivAt.scomp_of_eq` takes the point before the two derivatives; `HasDerivAt.sum` names its
  finset `u`; `ContDiffAt.const_smul` takes the scalar first, `HasFDerivAt.const_smul` last.
- `rw [hα]` with `hα : α = fun i ↦ …` also rewrites the target's `α`: state the target as a `have`
  and finish with `HasDerivAt.congr_of_eventuallyEq`. `Tendsto.congr'`/`rw` against
  `𝓝 ((fun c ↦ e c) 0)` needs it beta-reduced; `Tendsto (f i j)` is eta-reduced, so `simp only
  [hf]` misses (`Tendsto.congr (fun ε ↦ (hf i j ε).symm)`).
- `hasDerivAt_id t` brings an `id` `ring` cannot see (`id_eq`). `HasDerivAt.sub` on `ℝ → ℝ` may
  pick the `Pi` subtraction with an inner-product module (`hd.deriv` then matches nothing): state
  the first factor in a typed `have`. `simpa using hf.pow k` picks `Pi.pow` and
  `NormedAlgebra.toNormedSpace`: use `HasDerivAt.congr_deriv`.
- `LinearMap.sum_apply` leaves the scalar outside (`simp only [LinearMap.smul_apply,
  Module.End.pow_apply]`). `Function.iterate_succ` leaves `^[0]` (`iterate_zero, id_eq`).
- `WithLp` is a structure: `EuclideanSpace ℝ (Fin n)` is not `Fin n → ℝ` (whose metric is the sup
  metric); the project's Euclidean length is `euclidNorm`, `‖ρ‖ ≤ euclidNorm ρ ≤ √n ‖ρ‖`.
- `mem_nhds_iff` is ambiguous (`Metric.mem_nhds_iff`); `mem_ball_iff_norm` is root only.
  `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'` over `RCLike 𝕂` needs `let _ :
  NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕂 E`.
- `(by tac : ∀ i ∈ s, P i)` makes the tactic see the `∀`: write `fun i _ ↦ by tac`.
- `smul_right_injective M hc` names its scalar `r` and has shape `Injective ((c • ·) ∘ ρ)`: use
  ToMathlib's `hρ.const_smul hc : Function.Injective (c • ρ)`; state `c • a = c • b` beta-reduced.
- Names: `abs_add` → `abs_add_le`; no `Set.left_mem_Ici` (`Set.mem_Ici.2 le_rfl`); `inv_pow` is
  `(a⁻¹)^n = (a^n)⁻¹` (forwards); `div_inv_eq_mul : a / b⁻¹ = a * b`; `div_eq_div_iff` takes `≠ 0`,
  `div_le_div_iff₀` takes `0 <`; `le_or_lt` is not an identifier (`by_cases`); `pow_pos_iff` is not
  the `0 < a ^ 2` lemma (`sq_pos_of_ne_zero`).
- `nlinarith` on a degree-6 goal in ten atoms runs out: `le_of_sub_nonneg (le_of_mul_le_mul_left ?_
  (by positivity))` then `rw [mul_zero, key]`.

**Mathlib has / lacks** for this area: `.claude/rules/mathlib-inventory/01-paper.md`
(path-scoped; read it when no file it covers has been read).
