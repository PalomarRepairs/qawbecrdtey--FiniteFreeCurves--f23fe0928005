# Pitfalls 6: moving the Mathlib pin

Sources: `records/20260922_013530` (ninth, twenty-eighth follow-ups), `records/20261023_022517`,
`records/20261209_010420`; v4.33.1 → v4.34.0 → v4.34.1 → v4.35.0 → v4.36.0.

**Procedure** (only on the user's decision): bump `lean-toolchain` and `lakefile.toml`;
`lake update mathlib` (a bare `lake update` also moves `loogle`); `lake exe cache get`; full
`lake build`, repairing bottom-up — `ToMathlib/`, `FiniteFreeCurves/`, subprojects — and
rebuilding until green with no new module attempted (failures come in waves, three at v4.36.0);
then `lake comparator` (`.claude/comparator.md`), `lake exe loogle`, the book (`make`,
`make check-lean`) and the checks below.

**Checks at every bump**: every Mathlib path a `ToMathlib/` docstring cites exists
(`grep -rhoE 'Mathlib/[A-Za-z0-9_/]+\.lean' ToMathlib/ | sort -u`), and no `public import` names
a `deprecated_module` (`grep -rl '^deprecated_module' .lake/packages/mathlib/Mathlib/`).

**v4.36.0**
- `Polynomial` became `AddMonoidAlgebra R ℕ` (pitfall `01`) and `Matrix.add_apply` and its
  siblings are `protected` (pitfall `00`): these broke most of the 14 failing modules. `lake
  shake` now asks for `Mathlib.Tactic.TypeStar`, which is never added (`.claude/library-rules.md`).
- Upstreamed ("already declared"; ours deleted): `Module.Projective.trans`,
  `MvPolynomial.IsHomogeneous.eval_smul`. `RingTheory/DedekindDomain/AdicValuation` is a
  `deprecated_module`, split into `AdicValuation/{Valuation,Completion,Ramification}`; the
  `ToMathlib/` mirror moved to `AdicValuation/Valuation.lean`.
- `ContDiffAt.hasStrictFDerivAt` takes the derivative (old form: `hasStrictFDerivAt_fderiv`); a
  `def` using a noncomputable one must be marked `noncomputable`.
- Renamed: `FractionalIdeal.coe_{spanSingleton,mul,dual}` → `coeToSubmodule_…`, `mem_coe` →
  `mem_coeToSubmodule`, `count_coe` → `count_coeIdeal`, `coe_ideal_mul_inv` → `coeIdeal_mul_inv`;
  `Derivation.{add,zero}_apply` → root; `Submodule.le_of_le_smul_of_le_jacobson_bot` →
  `le_of_le_smul_of_le_jacobson` (`I ≤ Ring.jacobson R`; local: `ringJacobson_eq_maximalIdeal`);
  `X_pow_sub_C_irreducible_of_prime` → `irreducible_X_pow_sub_C_of_prime`;
  `Module.End.pow_apply` → `pow_apply_eq_iterate`; `trailingCoeff_nonzero_iff_nonzero` →
  `trailingCoeff_ne_zero`; `div_left_inj'` → `div_left_inj₀`; `PowerSeries.X_prime` →
  `prime_X`; `finrank_eq_one_iff_of_nonzero'` → `…_of_ne_zero'`.
- `lake comparator` still stops on a missing `/run/user`: keep `comparator/bwrap-compat.sh`.

**v4.35.0, still worth knowing**: Mathlib imports far more *privately*, so names stop reaching
us ("Unknown constant"): `public import` the home file in the `ToMathlib/` mirror (the merge cost
is unchanged — say so in its docstring). `equivQuotMaximalIdeal` is an `AlgEquiv`;
`FractionalIdeal.spanSingleton` is a `→*₀` (`map_zero`/`map_one`/`map_mul`).

**v4.34.0, still worth knowing**: `if_pos`/`if_neg`/`dif_pos`/`dif_neg` → `ite_eq_left`/
`ite_eq_right`/`dite_eq_left`/`dite_eq_right`; `GoingUp.lean` speaks `Ideal.under` (`abbrev`;
`Ideal.under_def`, `Ideal.mem_under A P`), `Ideal.under_bot` needs `[FaithfulSMul A B]`;
`rw [map_zero]` can hit `(taylor r f).coeff 0`.
