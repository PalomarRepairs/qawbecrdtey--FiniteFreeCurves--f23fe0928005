# Pitfalls 6: moving the Mathlib pin

Sources: `records/20260922_013530` (ninth, twenty-eighth follow-ups), `records/20261023_022517`;
v4.33.1 → v4.34.0 → v4.34.1 → v4.35.0.

**Procedure** (only on the user's decision): bump `lean-toolchain` and `lakefile.toml`;
`lake update mathlib` (a bare `lake update` also moves `loogle`); `lake exe cache get`; full
`lake build`, repairing bottom-up — `ToMathlib/`, `FiniteFreeCurves/`, subprojects — and
rebuilding until green with no new module attempted (failures come in waves, four at v4.35.0);
then `lake comparator` (`.claude/comparator.md`), `lake exe loogle`, the book (`make`,
`make check-lean`) and the checks below.

**Checks at every bump**: every Mathlib path a `ToMathlib/` docstring cites exists
(`grep -rhoE 'Mathlib/[A-Za-z0-9_/]+\.lean' ToMathlib/ | sort -u`), and no `public import` names
a `deprecated_module` (`grep -rl '^deprecated_module' .lake/packages/mathlib/Mathlib/`).

**v4.35.0**
- Mathlib imports far more *privately*, so names stop reaching us ("Unknown constant", "does not
  contain `Polynomial.continuousAt`"): `public import` the home file in the `ToMathlib/` mirror
  (the merge cost is unchanged — say so in its docstring). Moved: `algEquivOfTranscendental`
  (`RingTheory/Adjoin/Polynomial/Transcendental`, `_apply_X s h`), `ClassGroup.mulEquiv`
  (`ClassGroup/ExtendedHom`), `Data/Int/ConditionallyCompleteOrder` → `Order/Int/…`.
- `IsAddTorsionFree` lost `nsmul_right_injective`; derivative-degree lemmas want `HasUniqueDiv`.
  `equivQuotMaximalIdeal` is an `AlgEquiv`; `FractionalIdeal.spanSingleton` is a `→*₀`
  (`map_zero`/`map_one`/`map_mul`).
- Instance search on `B[i]` (`HeltonVinnikov/`) is slower: erase the instances that cannot apply
  (pitfall `02`). `GradedMonoid.GradeZero.smul`, prominent in the traces, costs little.

**v4.34.0, still worth knowing**: `if_pos`/`if_neg`/`dif_pos`/`dif_neg` → `ite_eq_left`/
`ite_eq_right`/`dite_eq_left`/`dite_eq_right`; `GoingUp.lean` speaks `Ideal.under` (`abbrev`;
`Ideal.under_def`, `Ideal.mem_under A P`), `Ideal.under_bot` needs `[FaithfulSMul A B]`;
`rw [map_zero]` can hit `(taylor r f).coeff 0`.
