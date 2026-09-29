# Pitfalls 6: moving the Mathlib pin

Source: `records/20260922_013530` (ninth and twenty-eighth follow-ups: v4.33.1 → v4.34.0 → v4.34.1).

**Procedure** (only on the user's decision): bump `lean-toolchain` and `lakefile.toml`;
`lake update mathlib` (a bare `lake update` also moves `loogle`); `lake exe cache get`; full
`lake build`, repairing bottom-up — `ToMathlib/`, `FiniteFreeCurves/`, subprojects, `comparator/`
— and rebuilding until green with no new module attempted (failures come in waves). Rebuild
`../.comparator-tools/lean4export` with its `lean-toolchain` set to the pin if no revision targets
it. At v4.34.1 `import Mathlib` and `lake exe loogle` work.

**Checks at every bump**: every Mathlib path a `ToMathlib/` docstring cites exists
(`grep -rhoE 'Mathlib/[A-Za-z0-9_/]+\.lean' ToMathlib/ | sort -u`), and no `public import` names
a `deprecated_module` (`grep -rl '^deprecated_module' .lake/packages/mathlib/Mathlib/`).

**v4.34.0 changes still worth knowing**
- `Mathlib/Basic/`: `Logic/Nontrivial/` moved there; `Data.Real.Basic` → `Basic.Real.Basic`.
- `if_pos`/`if_neg`/`dif_pos`/`dif_neg`/`if_true` → `ite_eq_left`/`ite_eq_right`/`dite_eq_left`/
  `dite_eq_right`/`ite_true`.
- `GoingUp.lean` speaks `Ideal.under` (`abbrev`; `rw` via `Ideal.under_def`, `(Ideal.mem_under A
  P)`): `exists_ideal_over_…` conclude `Q.under R = P`;
  `isMaximal_under_of_isIntegral_of_isMaximal` (`isMaximal_comap_…` now takes a `RingHom`);
  `under_ne_bot_of_integral_mem`; `Ideal.under_bot` needs `[FaithfulSMul A B]`.
- `MvPolynomial.ringKrullDim_of_isNoetherianRing` uses `ENat.card` (`ENat.card_eq_coe_fintype_card`).
- `rw [map_zero]` can hit `(taylor r f).coeff 0` (put the `coeff` lemma first); `convert` may now
  close by `exact`.
