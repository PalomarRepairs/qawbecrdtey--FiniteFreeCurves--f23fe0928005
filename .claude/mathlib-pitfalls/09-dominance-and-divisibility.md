# Pitfalls 9: dual numbers, dominance, divisibility, change of constants (G5, G6)

Source: `records/20260922_013530`, follow-ups 20–22 and 25.

**Dual numbers**
- `DualNumber k` is an instance diamond (`TrivSqZeroExt.semiring` vs
  `CommSemiring.toSemiring TrivSqZeroExt.commSemiring`): `IsScalarTower k k[ε] k[ε]` and
  `SMulCommClass` are not found (now `ToMathlib/Algebra/DualNumber.lean`); `smul_add`,
  `TensorProduct.smul_tmul'` miss `c • (x ⊗ y)` in `k[ε] ⊗[k] O`; `Ideal.map_mul`/`Ideal.mapHom`
  lack `RingHomClass` into it. Develop for an abstract `R` with square-zero `ε` and specialise at
  the end (`Derivation.flow`); write `c ⊗ a = (c ⊗ 1)(1 ⊗ a)` and use `map_mul`.
- `ext` into `k[ε]` opens two goals (`AlgHom.ext fun a ↦ TrivSqZeroExt.ext ?_ ?_`).

**Ideals, localizations, dimension**
- `I.map f` (`I : Ideal`, `f` an `AlgHom`) resolves to `Submodule.map`: write `Ideal.map f I`.
  `Ideal.map`/`mem_map_of_mem` need `Mathlib.RingTheory.Ideal.Maps`.
- `Ideal.Quotient.eq_zero_iff_mem (I := …)` asks `IsTwoSided` (unapplied, it works).
- `Finset.induction_on` needs `classical`; an empty product of ideals is `1` (not `⊤`).
- Names: `(S := L)` for `Algebra.trdeg_eq_of_isFractionRing`;
  `IsLocalization.AtPrime.under_maximalIdeal` takes ring and prime explicitly; `Ideal.isPrime_bot`;
  `(maximalIdeal.isMaximal R).ne_top`; `Ideal.Quotient.nontrivial_iff`; no `IsAlgebraic.add`
  (`isAlgebraic_iff_isIntegral`, `IsIntegral.add`); `CharZero.infinite` needs
  `Mathlib.Algebra.CharZero.Infinite`; `Set.Infinite.natEmbedding s h`;
  `Order.LTSeries.length_le_krullDim`; `Submodule.eq_bot_iff` (no `Ideal.`).
- `WithBot ℕ∞` dimension to `ℕ`: `ringKrullDim_eq_bot_iff_subsingleton`, `WithBot.ne_bot_iff_exists`,
  `ringKrullDim_lt_top`, `ENat.ne_top_iff_exists`, then `Nat.card_sum`, `norm_cast`, `lia`.
- `Module.finBasisOfFinrankEq` needs a nontrivial ring (`Localization.Away.isDomain_of_ne_zero`);
  `(I : Ideal R).FG` is `Ideal.FG` (state `Submodule.FG I` for `.sup`); `Cardinal.mk_range_le` has a
  universe mismatch (`Finset.univ.image c`, `card_image_le`); `Module.forall_dual_apply_eq_zero_iff`
  needs `Mathlib.LinearAlgebra.Dual.Lemmas`.
- A `def` whose arguments do not fix `S`: `variable (S) in`.

**Transport and bookkeeping**
- `hx ▸` along `hx : x = fun i ↦ …` fails: `let`-bind the family (not `obtain`).
- `Ideal.comap_map_of_surjective _ hf.2` with `hf := (lid k O).bijective` assigns the wrong map:
  `set f : … →+* … := …`, prove `hf` about `f`.
- `congr 2` on `e a l = e z l` (`Equiv`) idles: `congrFun (congrArg e (Subtype.ext h)) l`;
  `(Subtype.ext h : a = 0)`, not `Subtype.val_injective h`.
- `Fin.append_castAdd_natAdd (f := …)` twice reassembles `Fin.append (Fin.append b r) d`.
- `CommAlgCat.tensorPow_algHom_ext` takes `O` before `n` (`(O := …)`); `isChartwiseClosed_incidenceLocus`
  takes `hA` first; `tensorPowLift` needs `open CartesianMonoidalCategory`.
- `Ideal.Quotient.mkₐ` into a `ResidueField` mismatches at implicit transparency (`change …
  IsLocalRing.residue …`); `push_cast` misses `(e : O)` in `F` (`map_natCast (algebraMap _ F) e`).
- The local model's `k`-point is `MvPolynomial.aevalTower w c₀` (`aevalTower_X`,
  `aevalTower_toAlgHom`).
- `rw [Int.toNat_of_nonneg]` needs `push_cast` first if the cast is outside a product.

**Change of constants**
- `IsAlgClosed.of_ringEquiv` keeps `k'` in `k`'s universe: `IsAlgClosed.of_ringEquiv'` (ToMathlib).
- `IntermediateField.restrictScalars_adjoin_eq_sup ⊥ {t}` + `bot_sup_eq`: `⊥⟮t⟯ = k⟮t⟯`, then
  `rw [← heq] at hfin`. `Transcendental.ringHom_of_comp_eq` takes both maps and the first's
  surjectivity.
- An `AddEquiv` with a metavariable type does not coerce to `→+`: `Divisor.congr (F := F) hk`.
- `divisibleByOfSMulRightSurj _ _ fun {n} hn ⟨c, hc⟩ ↦ …` (`A`, `α` explicit);
  `c ∈ Pic0 k F` is `Pic.deg k F c = 0` by `Iff.rfl`.
- `Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) hc` between one type under two spellings
  (two `ResidueField`s, a `k`- and a `k'`-algebra): "failed to synthesize `Algebra k' …`", the
  target's `Semiring` coming from the source spelling; naming `S₀ S₁` does not help. Pass
  `let j : RF p ≃+* RF q := RingEquiv.refl _` (found with `pp.explicit` + `trace.Meta.synthInstance`).

**Mathlib has / lacks** for this area: `.claude/rules/mathlib-inventory/03-function-fields.md`
(path-scoped; read it when no file it covers has been read).
