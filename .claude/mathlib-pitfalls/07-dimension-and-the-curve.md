# Pitfalls 7: dimension theory, the section ring and the curve (G0b–S)

Source: `records/20260922_013530`, follow-ups 12–16.

**Divisors and orders**
- `Finsupp.single_eq_of_ne` takes `h : a' ≠ a`, `single_eq_of_ne'` takes `a ≠ a'`; the wrong one
  makes `simp only` silently idle. Idiom: `rcases eq_or_ne q p with rfl | hq` then `simp [hq]`.
- `neg_div : -b / a = -(b / a)` (backwards before `eq_div_iff`).
- `FunctionField.Place.ord_neg` and `Ring.ordFracInt_neg` exist here (`@[simp]`); do not re-add.
  `Ring.ordFracInt`'s lemmas take `R` explicitly: `ordFracInt_mul R (by simp) hx`.

**Krull dimension and transcendence degree**
- Only `Algebra.trdeg` is in `namespace Algebra`: `trdeg_eq_zero`, `trdeg_add_eq`,
  `lift_trdeg_add_eq`, `lift_trdeg_le_of_injective`, `trdeg_lt_aleph0_of_finiteType` are root
  (`_root_.` inside `namespace Algebra`; `Algebra.trdeg_eq_zero` is "Unknown constant").
- `IsLocalization.isAlgebraic (R := A) S M`: the localization is explicit and first.
- `IsTranscendenceBasis.cardinalMk_eq_trdeg` forces the index into the algebra's universe; for
  `Fin s` use `lift_cardinalMk_eq_trdeg` and `Cardinal.toENat_lift`.

**Graded rings and `Proj`**
- `Submodule.iSup_induction`'s motive is `motive` (not `C`); without `(motive := …)` it is constant.
- `DirectSum.of_eq_of_ne (i j) (x) (h : j ≠ i)`: element third, disequality last; `x : β i` does
  not fix `β` (`?m.281`) — pass `(β := fun n ↦ …)` or a full expected type.
- `Finset.mem_antidiagonal` (not `Finset.Nat.…`); `finrank_bot` is root (not `Module.`).
- `SetLike.GradeZero` gives `𝒜 0` two `Semiring` paths: write
  `CommRingCat.ofHom (R := k) (S := ↥(𝒜 0)) (algebraMap k _)`; `RingEquiv.toCommRingCatIso` will
  not take an `AlgEquiv` into `𝒜 0`.
- `inferInstanceAs (IsProper (_ ≫ _))` fails: spell the composite.
- `Submodule.toSubalgebra p h1 hmul` + `toSubalgebra_toSubmodule` make
  `Subalgebra.toSubmodule S = ⨆ 𝒜` hold on the nose.
- `Polynomial.monomial_injective` (bare function) also gives `(monomial m).restrictScalars k`
  injective; `Submodule.equivMapOfInjective _ h _` picks the `F`-linear map unless written out.
- `HomogeneousIdeal` membership is not `toIdeal` membership: name the ideal,
  `x.asHomogeneousIdeal.toIdeal.mul_mem_left _ hax`; `x.isPrime.mul_notMem`/`mem_of_pow_mem`
  accept either. `y ≤ z` on `ProjectiveSpectrum` is the order of `asHomogeneousIdeal`
  (`have : I ≤ y.asHomogeneousIdeal.toIdeal := hy` works; `hy.trans hq` across orders does not).
- `ProjectiveSpectrum.le_iff_mem_closure _ x y` takes `𝒜` explicitly;
  `V.mem_nonunits_iff_or.1` (subring explicit).
- Two `(by lia)` proofs of one `Prop` in one binder list: the second is "No goals"; take a binder.
- No `Polynomial.ne_zero_iff` (`leadingCoeff_ne_zero.2`).
- `Proj` is `@[expose]`d: its carrier is `ProjectiveSpectrum 𝒜` by `rfl`.

**Tensor products and `Over`**
- `PiTensorProduct` needs `Mathlib.RingTheory.PiTensorProduct` (else "Function expected at");
  `⨂[k] _ : Fin N, O` is a parse error, write `PiTensorProduct k fun _ : Fin N ↦ O`.
- In `Over S`, `Over.snd_left`/`fst_left` (`rfl`) are the only unfolding: `UniversallyClosed
  (snd X Y).left` needs `simp only [Over.snd_left]`; `IsProper (X ⊗ Y).hom` etc. after `dsimp`,
  `IsOpenImmersion (f ⊗ₘ g).left` after `rw [Over.tensorHom_left]`.
- `∏` of ideals of `DualNumber k ⊗[k] O`: `set_option synthInstance.maxHeartbeats 200000 in`.

**Mathlib has / lacks** for this area: `.claude/rules/mathlib-inventory/03-function-fields.md`
(path-scoped; read it when no file it covers has been read).
