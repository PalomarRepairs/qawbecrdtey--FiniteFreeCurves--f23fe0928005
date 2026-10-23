# Session 2026-10-23 02:25 UTC — Lean 4.35.0, and the built-in `lake comparator`

## Prompt

> Please update the codebase to Lean4 version 4.35.0. You should be aware that comparator is
> actually embedded in lean by that version.

At the start the user had already changed `lean-toolchain` to `v4.35.0` and filled in
`project.authors` in `formalization.yaml` (both left as they were). Nothing was committed; the
deletion of `comparator/run.sh` is in the working tree only (index untouched).

## Outcome

* **Pin**: Lean `v4.35.0`, Mathlib `v4.35.0` (`56a0058`), via `lake update mathlib` (`loogle`
  unchanged at `9f11169`). The Mathlib cache was already local (9030 files, nothing downloaded).
* **`lake build`**: 4488 jobs, **no warning, no `sorry`**, after four waves of repairs (below).
* **`lake comparator --config comparator/config.json`**: `Your solution is okay!`, exit 0, 5 min.
  **With `--paranoid`**: all six kernels (`leanchecker`, `leanchecker-paranoid`, `lean4lean`,
  `nanoda`, `con-leche --verified`, `con-ron --verified`) accept the 91 242 declarations of the
  closure; 15m39s. Both runs needed a workaround for this machine (`/run/user`, below).
* `python3 tools/check-formalization-yaml.py --lean`: OK (19 main results, 78 alignment entries,
  144 declarations resolved). `make` in `papers/`: every guard passes; `make -C papers
  check-lean`: 1428 declarations resolve, 27 examples compile. Pages 37 and 268 rendered and read.
* `lake exe loogle` works (index rebuilt on first call, 2m17s); `import Mathlib` in a scratch file
  works (8 s).
* Pin-move checks: no import names a `deprecated_module` (164 exist); every Mathlib path a
  `ToMathlib/` docstring cites exists, except new-file destinations, none of which existed at
  v4.34.1 either.

## Comparator is part of Lake

Lean 4.35.0 ships `lake comparator` and `lake check` (`lake help comparator`; source
`src/lean/lake/Lake/CLI/Check.lean` in the toolchain) and, in `bin/`, `leanexport`,
`leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`. `lake comparator`
reads the same JSON as the external comparator (`challenge_module`, `solution_module`,
`theorem_names`, `permitted_axioms`; optional `definition_names`, `external_kernels`), default
file `comparator.json` in the current directory. It evaluates the package configuration, builds
and exports in a `bwrap` sandbox (`/` read-only, `/home`, `/root`, `/tmp`, `/run`, `/var` covered,
only `.lake` writable, network only for dependency resolution), and replays the export with the
toolchain's `leanchecker --from-export` in another sandboxed process. The exporter is the
toolchain's own and deliberately not configurable.

So **`comparator/run.sh` is deleted**, `../.comparator-tools/` (the external comparator and the
`lean4export` built at 4.34.1) is no longer used, and the config stays where it was
(`comparator/config.json`, passed with `--config`), so `formalization.yaml`'s sixteen
`comparator_config` entries and the checker are unchanged. Updated: `comparator/README.md`
(rewritten: point 3, a "Not a different Lean" bullet in place of the landrun one, the sandbox
paragraph, `Running`, the `/run/user` note), `.claude/comparator.md`, `.claude/commands.md`,
`README.md`, the `lakefile.toml` comment, the book §2.5.2 (`ssec:lean-comparator`: the command,
the sandbox, `--paranoid` and its result; the "different Lean build" claim removed, since the
default kernel is now the same toolchain's), `formalization.yaml` (`tool_setup`, `review.notes`,
`acknowledgements`).

**`/run/user` does not exist on this machine** (Gentoo, OpenRC, no elogind). Lake's sandbox
passes `--tmpfs /run/user` after `--ro-bind / /`, and bwrap stops with `bwrap: Can't create file
/run/user: Read-only file system` (exit 1 in 0.05 s). Both runs above used
`COMPARATOR_BWRAP=<scratchpad>/bwrap-skip-missing-tmpfs.sh`, a wrapper that drops `--tmpfs P`
when `P` does not exist on the host (covering a missing directory hides nothing) and `exec`s
`/usr/bin/bwrap`. The wrapper is **not** in the repository. The user's options: `sudo mkdir -p
/run/user` (gone at reboot, `/run` is a tmpfs; persistent through `/etc/tmpfiles.d` or an OpenRC
`local.d` script), or keep such a wrapper. `comparator/README.md` and `.claude/comparator.md`
say so.

`lake check` (the whole default-target closure through the kernel, failing on any non-standard
axiom) was **not run**: it would export all of the Mathlib the five libraries import.

## The repairs, wave by wave

Each wave is what `lake build` reached once the previous one compiled.

1. **Nine modules.** The dominant cause: **Mathlib v4.35.0 imports many files privately**
   (`import`, not `public import`), so a name used through a transitive import is "Unknown
   constant" / "environment does not contain" downstream.
   - `ToMathlib/Analysis/Polynomial/Order.lean` (`Polynomial.continuousAt`: `Topology/Algebra/Polynomial`),
     `NumberTheory/FunctionField.lean` (`IsAlgebraic.adjoin_singleton`: `RingTheory/Adjoin/Polynomial/Bivariate`),
     `RingTheory/PowerSeries/WeierstrassPreparation.lean` (`IsLocalRing.residue_eq_zero_iff`:
     `LocalRing/ResidueField/Basic`), `NumberTheory/FunctionField/Chart.lean`
     (`Polynomial.algEquivOfTranscendental`, moved from `RingTheory/Algebraic/Basic` to the new
     `RingTheory/Adjoin/Polynomial/Transcendental`): `public import` added, and each module
     docstring now says the merge cost is unchanged (the destination imports it privately) or,
     for `Chart`, names the two imports the new file would need. `FiniteFreeCurves/Curve/Pencil.lean`:
     `Analysis.Calculus.Deriv.Linear` (`ContinuousLinearMap.hasDerivAt`).
   - **Torsion-freeness refactored** (Mathlib `e9626a5`, #42407): `IsAddTorsionFree` lost
     `nsmul_right_injective`; the new class `HasUniqueDiv` has it, and Mathlib's derivative-degree
     lemmas (`natDegree_derivative`, `leadingCoeff_derivative`) now assume `[HasUniqueDiv R]`.
     `Polynomial.IsMonicOfDegree.wronskian` therefore takes `[HasUniqueDiv R]` instead of
     `[IsAddTorsionFree R]` (for a commutative ring the same thing; Mathlib's docstring prefers
     `HasUniqueDiv` for commutative monoids); the book's excerpt (ch. 14 §1.2) and a sentence
     explaining the class are updated. `Fintype.exists_ne_of_sum_eq_zero` keeps
     `[IsAddTorsionFree M]`; its proof uses `nsmul_eq_zero_iff_right`.
   - `IsLocalization.AtPrime.equivQuotMaximalIdeal` is an `AlgEquiv` now:
     `HeightOneSpectrum.residueFieldEquivQuotient` takes `.toRingEquiv` (its `rfl` lemma survives).
   - `contDiff_apply 𝕜 F' i` takes a dependent family: `contDiff_apply ℝ (fun _ ↦ ℝ) i`
     (`Convolution/Smooth.lean`).
   - Deprecations: `AlgHom.coe_ringHom_injective` → `toRingHom_injective`,
     `dualSubmoduleParing_spec` → `dualSubmodulePairing_spec` (also in
     `HeltonVinnikov/HermitianCodifferent.lean`), `RingEquiv.coe_ringHom_refl/_trans` →
     `toRingHom_refl/_trans`, `LinearMap.baseChange_eq_ltensor` → `_lTensor`,
     `SetLike.not_le_iff_exists`/`exists_of_lt` → `IsConcreteLE.…`, `MonoidHom.coe_coe` →
     `coe_ofClass`; `FractionalIdeal.spanSingleton` is a `P →*₀ FractionalIdeal S P`, so
     `spanSingleton_zero/_one/_mul_spanSingleton` → `map_zero/map_one/map_mul`.
2. **Three modules.** `Chart.lean`: `algEquivOfTranscendental_apply_X s h` (the ring is implicit
   now). `Contraction/Jacobian.lean`: `hasDerivAt_pi` needs `Analysis.Calculus.Deriv.Prod`.
   `HeltonVinnikov/ComplexCodifferent.lean`: instance-search timeouts (below).
3. **Four modules.** `Contraction/Transport.lean`: `Even.strictConvexOn_pow` needs
   `Analysis.Convex.SpecificFunctions.Deriv`. `ToMathlib/NumberTheory/FunctionField/ClassGroup.lean`:
   `ClassGroup.mulEquiv` moved to `RingTheory/ClassGroup/ExtendedHom.lean` (Mathlib `bf620d1`,
   #41732; now defined via `ClassGroup.map`, same signature). `RiemannRoch.lean`: deprecated
   module `Mathlib.Data.Int.ConditionallyCompleteOrder` → `Mathlib.Order.Int.ConditionallyCompleteOrder`
   (import and docstring; also pitfall 05). `ComplexCodifferent` again.
4. **`HeltonVinnikov/Hanselka.lean`**: `finiteType_complexNormalization` hit `isDefEq`'s 200 000
   heartbeats synthesizing `IsScalarTower ℝ ℝ[X] ↥(ComplexNormalization f)`. Isolated in a
   scratch copy: the instance (`Subalgebra.isScalarTower_right`) is found with 2 000 000; the
   theorem needs `maxHeartbeats 400000` (an explicit `IsScalarTower.of_algebraMap_eq … Subtype.ext`
   proof also timed out). Fixed with `set_option maxHeartbeats 400000 in` plus the comment.

**`ComplexCodifferent`, diagnosed.** `SMul ℝ[X] ↥(ComplexNormalization f)` (needed by `instance :
IsScalarTower ℝ[X] ℂ[X] (ComplexNormalization f)`) timed out at 20 000 synthesis heartbeats. The
trace (`trace.Meta.synthInstance`) shows the search trying `GradedMonoid.GradeZero.smul` before
`Algebra.toSMul`: it unifies `ℝ[X]` (`@Polynomial ℝ Real.semiring`) with a grade-zero piece `?A
0`, and then searches `AddZeroClass (Semiring ℝ)` → `Ring (Semiring ℝ)` → `NormedField (Semiring
ℝ)` … before failing over. The same file without the later instances finds it at the default
budget. The two `Algebra.IsIntegral` instances after it fail the same way through
`IsScalarTower (Normalization f) (ComplexNormalization f) (ComplexCurveField f)` (found with
100 000). **First fix tried and dropped**: declaring `noncomputable instance : Algebra ℝ[X]
(ComplexNormalization f) := Subalgebra.algebra' _` and `SMul … := Algebra.toSMul` (the latter
alone first, which also needed `noncomputable`). It cured the `SMul` search but not the
`IsIntegral` ones, and added instances to the file. **Kept**: the file's own idiom,
`set_option synthInstance.maxHeartbeats 1000000 in` with its existing comment, on the three
instances.

## Instruction files and the budget

`.claude/mathlib-pitfalls/06-pin-moves.md` rewritten (procedure without lean4export, with
`lake comparator`, Loogle and the book; a v4.35.0 section; the v4.34.0 section shortened to the
items still likely to matter). `00`: the private-import trap. `01`: `contDiff_apply`'s family.
`03`: `HasUniqueDiv`. `05`: the `Order/Int` path. `CLAUDE.md` and `.claude/commands.md`: the
pin, the comparator command, Loogle. Budget: 99 220 before, **99 748 after** (limit 100 000) —
the next session that adds to these files has to compact something first.

Memory: `mathlib-pin-moves.md` updated (no lean4export to rebuild; the remark "X is built in by
that version" is a request to adopt the built-in; `/run/user`).

## Mathlib names searched

Found (v4.35.0): `HasUniqueDiv` (`Algebra/Group/Monoid.lean`, `nsmul_right_injective` exported),
`nsmul_eq_zero_iff_right`, `AddCommute.nsmul_right_inj`, `IsLocalization.AtPrime.equivQuotMaximalIdeal`
(`AlgEquiv`), `Polynomial.algEquivOfTranscendental` and `_apply_X` (new file, `R` implicit in the
lemmas), `IsAlgebraic.adjoin_singleton` (`Adjoin/Polynomial/Bivariate.lean`),
`ClassGroup.mulEquiv`/`ClassGroup.map` (`ClassGroup/ExtendedHom.lean`), `FractionalIdeal.spanSingleton : P →*₀ _`,
`Even.strictConvexOn_pow` (`Convex/SpecificFunctions/Deriv.lean`), `hasDerivAt_pi`
(`Deriv/Prod.lean`), `ContinuousLinearMap.hasDerivAt` (`Deriv/Linear.lean`),
`Polynomial.continuousAt` (`Topology/Algebra/Polynomial.lean`).

## Files changed

Lean (27; census unchanged at 164 / 949 / 148): the 20 `ToMathlib/` files of waves 1–3, `FiniteFreeCurves/{Convolution/Smooth,
Curve/Pencil, Contraction/Jacobian, Contraction/Transport}.lean`,
`HeltonVinnikov/{ComplexCodifferent, Hanselka, HermitianCodifferent}.lean`. Configuration:
`lakefile.toml` (rev, comment), `lake-manifest.json`. Deleted: `comparator/run.sh`. Docs:
`comparator/README.md`, `README.md`, `formalization.yaml` (prose; `wall_time` now "42 days
(2026-09-12 to 2026-10-23), in 31 recorded sessions"), the book (ch. 2 §2.4.1 version, §2.5.2;
ch. 14 §1.2), `CLAUDE.md`, `.claude/{commands,comparator}.md`, pitfalls `00`, `01`, `03`, `05`,
`06`. No `sorry`; no open stub.

## Follow-up prompt: the plan for the follow-ups

> Let's discuss and plan of how to proceed.

Planned in plan mode (`~/.claude/plans/let-s-discuss-and-plan-clever-hearth.md`). The user's
answers: the `/run/user` problem confused them at first ("I thought lean itself contains a
comparator functionality") — it does; the snag is only that Lake's built-in sandbox (`bwrap`, a
system program) assumes `/run/user` exists. Offered then: create the directory (root, one
command), Lake's own `--inadvisably-no-sandbox`, or the wrapper; they chose **the wrapper in the
repository**. Also chosen: run `lake check`, a `lake shake` report (no fixes), a root
`comparator.json`, moving the "Mathlib has / lacks" lists to path-scoped rules, and a code review.
Some statements in the sections above were overtaken; the working tree now holds:

* **M1.** `comparator/bwrap-compat.sh` (drops `--tmpfs P` for a missing `P`, finds `bwrap` with
  `command -v` since Lake runs it under `env -i`, `exec`s it; a no-op where every path exists).
  The config is **`comparator.json` at the root** (Lake's default; `comparator/config.json`
  deleted in the working tree), named by the sixteen `comparator_config` entries of
  `formalization.yaml`, `CLAUDE.md`, `.claude/{comparator,formalization-yaml,commands}.md`,
  `README.md`, `comparator/README.md` and the book (§2.5.2, §2.5.3). Plain `lake comparator`
  fails here with the `/run/user` error, as expected; with `COMPARATOR_BWRAP=$PWD/comparator/bwrap-compat.sh`
  it passes (`Your solution is okay!`, 5m12s).
* **M2.** The "Mathlib has / lacks" paragraphs of pitfalls `01`–`09` (17 394 characters, moved
  verbatim; checked line by line against the removed text) are the path-scoped
  `.claude/rules/mathlib-inventory/01-paper.md` (pitfalls `01`, `03`),
  `02-helton-vinnikov.md` (`02`, `04`) and `03-function-fields.md` (`05`, `07`–`09`) — three
  files, not the two planned, because one Helton–Vinnikov file would have been ~14.6k against the
  15k per-file rule. Each pitfall file keeps a pointer line; `CLAUDE.md` gained a row in the
  path-scoped table and the rule "a Mathlib name found present or missing goes in the area's
  inventory". Budget **99 748 → 84 245**.
* **M3. `lake check` passes**: `Lean default kernel accepts the solution`, `Uses axioms:
  propext, Quot.sound, Classical.choice`, exit 0, **19m07s**; the export of the five default
  targets and their closure is 3.5 GB. (`checkUsedAxioms` lists every axiom any declaration of
  the export uses, so the whole package with everything it imports uses exactly the three.)
  Recorded in the book (§2.5.1 "The axioms"), `README.md`, `formalization.yaml` `review.notes`,
  `.claude/commands.md`. `--paranoid` for `lake check` not run (hours, by the comparator's ratio).
* **M4. `lake shake` report, nothing applied** (9 s; exit 1 because it has suggestions). It flags
  222 files (`ToMathlib/` 130, `FiniteFreeCurves/` 59, `HeltonVinnikov/` 19, `Fujie/` 5,
  `Walsh/` 4, the five roots): 387 `public import` → private `import` demotions, 168 imports
  dropped, 838 finer imports added. Most of it goes against the project's rules: 52 `ToMathlib/`
  mirrors would lose the import of their own Mathlib destination (the merge-cost statement of
  their docstrings), all five roots would change (they must import every module), and the
  three consumer files would lose their `Statement` imports in their current form. Only 14
  files have pure removals (nothing added); several of those are destination imports too
  (`ToMathlib/LinearAlgebra/Matrix/{Trace,Symmetric}.lean`), the rest small
  (`FiniteFreeCurves/Polynomial/Affine.lean`: `Mathlib.Tactic.Ring`). Left to the user.
* **M5. `/code-review high --fix`** (a forked agent; it re-ran `lake check` itself, same result).
  No correctness finding in the Lean changes; `lake build` green, `check-formalization-yaml.py
  --lean` OK, the static book guards and the pin-move checks pass. Fixed: the book still said
  Comparator re-checks the headline theorems "in an independent kernel" (ch. 2 §5 summary,
  ch. 13 §3.4) — now "in a separate process, and in five independent kernels as well"; pitfall
  `01` said `natDegree_derivative` is unconditional (it needs `[HasUniqueDiv R]`);
  `comparator.json` added to the layouts of `README.md` and `.claude/repository-layout.md`; the
  inventories' headings; two overlong lines. **Reported, not applied**: the three
  `synthInstance.maxHeartbeats` raises of `HeltonVinnikov/ComplexCodifferent.lean` treat the
  symptom; a local `attribute [-instance] GradedMonoid.GradeZero.smul` (or a priority) might
  cure the cause, untried. Memory `mathlib-pin-moves.md` updated for the root config.

## Follow-up prompt: the `lake shake` cleanup

> Please start the lake shake cleanup.

Scope: the import removals that keep the project's conventions (every import `public`, roots
import every module, one consumer per `Statement.lean`, `ToMathlib/` mirrors import their
destination); not shake's wholesale `--fix`. Three passes, each built green with no warning:

1. **Unused private imports**: `lake shake --keep-public --keep-implied --keep-prefix --add-public
   --fix` — 27 files, 62 lines, almost all `Mathlib.Tactic.{Ring,FieldSimp,Linarith,Positivity,
   LinearCombination}` (plus `Algebra.Polynomial.Monic`, `SpecialFunctions.ExpDeriv`,
   `Fin.Tuple.Sort`, `SpecialFunctions.Log.Basic`). A private import is not re-exported, so only
   the file itself could break. `--fix` leaves a doubled blank line where a whole private block
   goes; collapsed by script (21 files).
2. **Redundant `public import`s**: those `lake shake --keep-public` lists, i.e. implied by
   another import of the same file, so the file's public closure — and every downstream module —
   is unchanged. Kept (42): a `ToMathlib/` file's own destination (3) and every import the file's
   docstring mentions by module name or path (39; deliberately broad). Removed 67 by script, then
   **restored two** a short-form docstring check found cited as dependencies
   (`SesquilinearForm/Harder.lean`: `Basis/Fin.lean`; `FunctionField/GeneralDivisor.lean`:
   `Differential.lean`): 65 lines in 49 files.
3. **The fixed point**: after pass 2, shake found three more redundant private tactic imports
   (`Walsh/Laguerre.lean`, `Walsh/Statement.lean`, `Score/HermiteRoots.lean`, 8 lines); removed.

Total: **135 import lines removed in 68 files, none added**. Now `lake shake --keep-public
--keep-implied --keep-prefix --add-public` reports nothing, and `lake shake --keep-public` only the
42 kept imports and two `Mathlib.Tactic.Ring` → `Mathlib.Tactic.Ring.RingNF` swaps
(`ToMathlib/Algebra/BigOperators/{Fin,Ring/Finset}.lean`, finer imports, not removals; left).
Plain `lake shake` still flags 217 files (the demotions and finer splits, declined). Checks: `lake
build` (4488 jobs, no warning), `check-formalization-yaml.py --lean` OK, `make -C papers` and
`check-lean` (1428 declarations, 27 examples), `lake comparator` (with the wrapper) okay. The rule
is in `.claude/library-rules.md` ("Imports carry no dead weight"). Backups of every touched file
were kept in the session scratchpad only.

## Follow-up prompt: the instance fix in `ComplexCodifferent.lean`

> Try the ComplexCodifferent instance fix, too.

The review's suggestion (above) was to erase `GradedMonoid.GradeZero.smul` instead of raising the
heartbeats. **That hypothesis was wrong in its culprit, right in its method.** Each step below was
measured with `lake env lean` and the lakefile's options passed as `-D` flags:

1. Erasing `GradeZero.smul` alone in `ComplexCodifferent.lean` did not remove the timeout. Without
   the three new raises, `IsScalarTower ℝ[X] ℂ[X] B[i]` still failed, on `SeminormedRing
   ↥(ComplexNormalization f)`. `trace.Meta.synthInstance` showed why: `SMul ℝ[X] B[i]` reached
   `Algebra.toSMul`, whose `Algebra ℝ[X] B[i]` tries **`NormedAlgebra.toAlgebra`** before
   `Subalgebra.algebra'` and spends seconds failing to find a norm on `B[i]`. The bump's own
   attempt with shortcut `Algebra`/`SMul ℝ[X] B[i]` instances had failed on the same
   `SeminormedRing` search in the next declarations.
2. Erasing `NormedAlgebra.toAlgebra` as well removed **all nine raises** of the file: the bump's
   three and the six older ones. Erasing `NormedAlgebra.toAlgebra` alone does the same in the same
   time, so `GradeZero.smul` was dropped from the line. It is prominent in the traces but cheap.
3. `Hanselka.lean`: the same erase left `finiteType_complexNormalization` timing out. The trace
   showed **`Real.isScalarTower`** (`Topology/Instances/RealVectorSpace.lean`, needs `T2Space` on
   `B[i]`) in `IsScalarTower ℝ ℝ[X] B[i]`, and **`Algebra.complexToReal`** (pitfall `02`) in
   `Algebra ℝ B[i]`. Erasing `NormedAlgebra.toAlgebra` and `Real.isScalarTower` (the necessary
   two) gives 8.8 s but fails at half the heartbeats. Adding `Algebra.complexToReal` gives 4.6 s
   with a 2× margin.

Kept, with every raise of both files removed (all 14, including the bump's
`maxHeartbeats 400000`):

| File | `attribute [-instance]` | Raises | Elaboration | At half the default heartbeats |
|---|---|---|---|---|
| `ComplexCodifferent.lean` | `NormedAlgebra.toAlgebra` | 9 → 0 | 31.1 s → 13.6 s | passes (fails at a quarter) |
| `Hanselka.lean` | `NormedAlgebra.toAlgebra Real.isScalarTower Algebra.complexToReal` | 5 → 0 | 25.6 s → 4.6 s | passes |

Notes:
- Erasing an instance is file-local, so each file carries its own line with a comment.
  `ComplexCodifferent.lean`'s module docstring says why the file needs no heartbeat raise.
- Nothing either file states changes: an erased instance only takes failing branches out of the
  search.
- Pitfall `02` now names the three instances and the cure, and `06` points to it.
- The book needs no change: its excerpts from these files hold no `set_option`.
- `formalization.yaml` needs no change.

**Not done**: six other Helton–Vinnikov files carry 72 raises, 42 of them with the `B[i]`
comment: `HermitianCodifferent` (32/17), `HermitianHarder` (18/10), `HermitianMain` (14/9),
`ClassGroup` (3/3), `HermitianSquare` (3/2), `Main` (2/1). The plan miscounted them as 69 in five
files. They are left for the user's decision.

Checks:
- `lake build`: 4488 jobs, no warning.
- `check-formalization-yaml.py --lean`: OK.
- `make -C papers` and `check-lean`: 1428 declarations resolve, 27 examples compile.
- Instruction budget: 85,165 characters.
- `lake comparator` (with the wrapper): "Your solution is okay!", 5m14s.

## Follow-up prompt: the same fix in the other Helton–Vinnikov files

> Apply the same fix to the other Helton–Vinnikov files.

Six files carried 72 raise lines (the previous section's count is right). Method, by a script in
the session scratchpad:
1. Strip every raise block and add the erase line.
2. Elaborate with `lake env lean` and the lakefile's options as `-D` flags.
3. Restore the block of each declaration that still times out, until the file is clean.

Then:
- trace each restored declaration with `trace.Meta.synthInstance`;
- test whether a stacked block needs both of its lines;
- drop each erase in turn to find the smallest set;
- check the result at half the default heartbeats (`synthInstance` 10000, `maxHeartbeats`
  100000).

The timings are sequential, before → after.

| File | Raise lines | `attribute [-instance]` | Elaboration |
|---|---|---|---|
| `ClassGroup` | 3 → 0 | `NormedAlgebra.toAlgebra` | 22.9 s → 9.4 s |
| `HermitianHarder` | 18 → 0 | none needed | 3.4 s → 3.4 s |
| `HermitianCodifferent` | 32 → 2 | none needed | 36.7 s → 36.0 s |
| `HermitianMain` | 14 → 1 | `NormedAlgebra.toAlgebra` | 43.3 s → 36.4 s |
| `HermitianSquare` | 3 → 3 (unchanged) | none | — |
| `Main` | 2 → 2 (unchanged) | none | — |

Findings:
- **48 raise lines were dead**: all of `HermitianHarder`'s and 30 of `HermitianCodifferent`'s
  elaborate without them, with no erase at all. No record says when they stopped being needed.
- **`ClassGroup` and `HermitianMain`**: only `NormedAlgebra.toAlgebra` matters. `Real.isScalarTower`
  and `Algebra.complexToReal` each tested droppable, unlike in `Hanselka.lean`.
- **What stays, and why** (from the traces):
  - `HermitianCodifferent`'s `dual_eq_conjIdeal` and `mem_dualSubmodule_iff` (`maxHeartbeats
    2000000`) and `HermitianMain`'s `exists_transpose_map_charpoly_eq_of_basis` (`maxHeartbeats
    2000000`) time out in elaboration (`isDefEq`, `whnf`), not in instance search. Their
    `synthInstance` halves were dropped. The comments now say what is slow: unifying `dual`
    against `conjIdeal`; a long proof, heartbeats being per declaration.
  - `HermitianSquare`'s `map_differentIdeal_ne_bot` spends its search on the genuine algebraic
    routes to `FaithfulSMul B B[i]` (`FaithfullyFlat`, `Subalgebra.instFaithfulSMulSubtypeMem`,
    `Free`).
  - `HermitianSquare`'s fixed-primes theorem has `map_sub`/`map_add`/`map_mul` on several maps
    out of `B` and `B[i]`. Each `FunLike` class search runs into norm and continuity classes:
    `RingHomClass.toLinearMapClassRat`, `SemilinearIsometryClass.toSemilinearMapClass`,
    `AlgHom.instContinuousLinearMapClassOfAlgHomClass`, `Subalgebra.seminormedCommRing`.
    Erasing those four as well only moved the failure to `SeminormedAddCommGroup B[i]`, so the
    approach does not converge there; reverted.
  - `Main`'s `isClassGroupDivisible` hypothesis: `IsDomain B[i]` finds its instance at once and
    then spends the budget unifying `ComplexNormalization f` with `integralClosure …`. That is
    real cost, not a detour.
- The erase line speeds up `HermitianSquare` (about 49 s → 38 s under parallel load) without
  freeing a raise, so it was not added there or in `Main`.

Docs:
- The module docstrings of `HermitianCodifferent` and `HermitianHarder` no longer claim every
  declaration raises the heartbeats. They keep the reason `I` is a binder.
- Pitfall `02` lists the files, the raises that stay and why, and "test a raise before keeping
  it".

Checks:
- `lake build`: 4488 jobs, no warning.
- `check-formalization-yaml.py --lean`: OK.
- `make -C papers` and `check-lean`: 1428 declarations resolve, 27 examples compile.
- `lake comparator` (with the wrapper): "Your solution is okay!", 5m14s.
- Instruction budget: 85,456 characters.

Across the eight Helton–Vinnikov files of this and the previous section, raise lines went from
86 to 8.

## Follow-up prompt: code review

> /code-review xhigh --fix

The review found no correctness bug in the Lean changes. It found ten problems in the prose and
instruction files and fixed nine:
1. **`--paranoid`**: the book (ch. 2 §5, ch. 13 §3.4), `README.md`, `comparator/README.md` and
   `.claude/comparator.md` called all five checkers independent kernels. `leanchecker-paranoid`
   is Lean's own checker on a hardened allocator, so four are independent; all six places now
   say so.
2. **`formalization.yaml`**: `automation.prompting_notes` spoke of "the one Mathlib pin bump" and
   "a last session" rewriting the book; it now says three moves (v4.33.1 → v4.35.0) and "a late
   session".
3. **The book's count of direct `ToMathlib` imports** of the main library: 36 → 34 after the
   shake cleanup. `.claude/rules/tomathlib-census.md` now states the figure with a recompute
   command.
4. **`comparator/README.md`, exit codes**: a sandbox setup failure exits 1 (Lake turns a nonzero
   `bwrap` exit into `return 1`), not 2.
5. **Pitfall `04`**: the `conjIdeal f I * I = complexCodifferent f` binder elaborates at the
   default heartbeats now, not with 4M.
6. **Path-scoped rules**: `helton-vinnikov/07` pointed at `comparator/config.json` and `run.sh`
   (deleted); `04` cited the deprecated `Data/Int/ConditionallyCompleteOrder`; `05` said the pin
   was v4.34.0 and that every rename is in pitfall `06`.
7. **`ToMathlib/NumberTheory/FunctionField/Chart.lean`**: the merge-cost sentence now names all
   four imports of the destination (docstring only).

Not fixed, because only the user commits: **four new paths are untracked** and must be
`git add`ed with the commit, or a clean checkout fails the checker, the book's `\file` guard and
`lake comparator` (the old `comparator/config.json` and `run.sh` are deleted in the tree):
- `comparator.json`
- `comparator/bwrap-compat.sh`
- `.claude/rules/mathlib-inventory/`
- `records/20261023_022517/`

Checks after the fixes: `lake build` green with no warning; `check-formalization-yaml.py --lean`
printed only its OK line; `lake shake` as `.claude/library-rules.md` describes; `make -C papers`
and `check-lean` pass. Instruction budget: 85,538 characters. Nothing staged.
