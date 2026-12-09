# Session 2026-12-09 01:04 UTC — the pin moves to Lean and Mathlib v4.36.0

## Prompt

> The current version of Lean used in the project is v4.35.0. Please fix it to use the most
> recent version of Lean.

Asked in plan mode. `git ls-remote --tags` on lean4 and mathlib4 showed v4.36.0 (2026-11-16) as
the newest stable tag of both; v4.37.0 existed only as rc1/rc2. "Most recent" was read as newest
stable, as at the earlier moves, and the plan (v4.36.0 for both, the procedure of
`.claude/mathlib-pitfalls/06-pin-moves.md`) was approved.

## Outcome

- `lean-toolchain` is `leanprover/lean4:v4.36.0` (commit `611c117b`), `lakefile.toml` has `rev =
  "v4.36.0"`. `lake update mathlib` moved Mathlib (`56a00585` → `fc4f59e5`) and its own
  dependencies (plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries,
  Cli); **loogle is unchanged** at `9f11169a`. `lake exe cache get` fetched the `.olean`s.
- `lake build`: **9026 jobs, no warning, no error, no `sorry`**.
- `python3 tools/check-formalization-yaml.py --lean`: OK (19 main results, 78 alignment
  entries, 144 declarations resolved).
- `COMPARATOR_BWRAP=$PWD/comparator/bwrap-compat.sh lake comparator`: **`Your solution is
  okay!`**, exit 0, 6 min 13 s. With `--paranoid`: all six checkers (`leanchecker`,
  `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`)
  accept, `lean4lean` checking 91 292 declarations (91 242 at v4.35.0); 18 min 49 s, exit 0.
- Book: `make` passes every guard (593 pages); `make check-lean`: 1428 declarations resolve, 27
  examples compile. Pages 45, 47, 464, 566, 570, 571 rendered and looked at.
- `lake exe loogle 'Polynomial.roots'`: 200 hits after a 2 min 25 s rebuild of the index; an
  `import Mathlib` scratch file elaborates in 3.7 s.
- Nothing committed. The git index was left as found (one accidental `git rm` staged a deletion
  and was undone at once with `git reset -q -- <file>`; deletions since by plain `rm`/`mv`).

## The repairs, wave by wave

Failures came in three waves: 13 modules, then 5 (errors the first ones had hidden, in the same
files), then 1. Files sharing a failing pattern were fixed by `grep` before their turn came, so
14 modules failed in all while about 55 files changed.

**Wave 1** (13 modules):
- `ToMathlib/Algebra/Module/Projective.lean`: "already declared". Mathlib v4.36.0 has
  `Module.Projective.trans (R S M)` (`Mathlib/Algebra/Module/Projective.lean`, over semirings
  with `[Module R S] [IsScalarTower R S S]`, more general than ours). **Ours deleted**; its one
  user `ToMathlib/RingTheory/Ideal/Section.lean` now imports Mathlib's file (docstring updated;
  the call `Module.Projective.trans R (S ⧸ J) _` is unchanged). Import removed from
  `ToMathlib.lean`.
- `ToMathlib/RingTheory/MvPolynomial/Homogeneous.lean`: "already declared" for
  `IsHomogeneous.eval_smul` (Mathlib now has it, with `aeval_smul`). Ours deleted; the module
  keeps its other lemmas, retitled "Homogeneous polynomials on lines through the origin", the
  docstring saying what Mathlib has.
- `ToMathlib/LinearAlgebra/Matrix/Charpoly/{Basic,Coeff}.lean`, `Matrix/Trace.lean`:
  `Matrix.add_apply`, `smul_apply`, `mul_apply` (and `sub`, `neg`, `zero`, `one`, `sum`,
  `natCast`, `intCast`, `mul_pow_mul`) are now `protected`. Under `namespace Matrix` the bare
  name resolves to the new root `FunLike` lemma (`IsAddApply`,
  `Mathlib/Algebra/Group/IsApply.lean`), which never fires on a matrix. Qualified every use.
- `ToMathlib/Analysis/Calculus/ImplicitFunction/Polynomial.lean`: `ContDiffAt.hasStrictFDerivAt`
  now takes the derivative (`hf'`). Rewritten as `(hf.differentiableAt hk).hasFDerivAt` (old form
  `hasStrictFDerivAt_fderiv`).
- The polynomial refactor (`abbrev Polynomial R := AddMonoidAlgebra R ℕ`, `p.coeff` the field
  `AddMonoidAlgebra.coeff : ℕ →₀ R`):
  - `coeff_smul` (deprecated, protected) → `AddMonoidAlgebra.coeff_smul_apply` in
    `ToMathlib/RingTheory/Polynomial/{Vieta,ScaleRoots}.lean`, `FiniteFreeCurves/Convolution/Def`,
    `Fujie/Span`, `Walsh/Laguerre`, and ahead of their turn in
    `Convolution/{Derivative,Covariance}`, `Score/{Quadrature,Transport,Hermite}`,
    `Outlook/Coupling`, `Equality/Hermite`, `Contraction/Jacobian`. Bracket lists reflowed by a
    scratch script; `finsetSum_coeff` and `coeff_smul_apply` were dropped where "simp argument
    is unused": neither is `@[simp]`, but `simp` reaches both through the unapplied
    `AddMonoidAlgebra.coeff_smul`/`coeff_sum` (this line first said they were `@[simp]`; the
    code review below corrected it).
  - `Polynomial.coeff` is no longer a constant: `congrArg (fun q : ℂ[X] ↦ q.coeff n) h`
    (`FieldTheory/RatFunc/Complex.lean`), an explicit `motive` in `SectionRing.lean`.
  - `Polynomial.ext` (deprecated) → `AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ …` in
    `RatFunc/Complex`, `DedekindDomain/SplitUnramified`, `Convolution/Symbol`, `Score/Hermite`,
    `Score/Quadrature`, `HeltonVinnikov/{ClassGroup,Unramified}`.
  - `coeff_monomial` now means `(monomial n r).coeff = Finsupp.single n r`: the pointwise lemma
    is `coeff_monomial_apply` (`PowerSeries/NewtonPuiseux`, `FunctionField/{Proj,SectionRing}`,
    `HeltonVinnikov/Reduction`).
- `ToMathlib/NumberTheory/FunctionField/Divisor.lean`: `principalDivisors` must be
  `noncomputable def`.

**Wave 2** (5 modules: `Charpoly/{Basic,Coeff}`, `RatFunc/Complex`, `PowerSeries/NewtonPuiseux`,
`FunctionField/Divisor`): more of the same patterns further down the same files.

**Wave 3**: `FunctionField/Incidence.lean`, `tuplePoints` must be `noncomputable def`.

**Deprecation warnings** (the build must be warning-free), renamed:
`FractionalIdeal.coe_spanSingleton`/`coe_mul`/`coe_dual` → `coeToSubmodule_…`, `mem_coe` →
`mem_coeToSubmodule`, `count_coe` → `count_coeIdeal`, `coe_ideal_mul_inv` → `coeIdeal_mul_inv`,
`Derivation.add_apply`/`zero_apply` → root `add_apply`/`zero_apply`,
`Submodule.le_of_le_smul_of_le_jacobson_bot` → `le_of_le_smul_of_le_jacobson` (now takes `I ≤
Ring.jacobson R`, bridged with `(maximalIdeal_le_jacobson ⊥).trans_eq Ideal.jacobson_bot`),
`X_pow_sub_C_irreducible_of_prime` → `irreducible_X_pow_sub_C_of_prime`, `Module.End.pow_apply` →
`pow_apply_eq_iterate`, `trailingCoeff_nonzero_iff_nonzero` → `trailingCoeff_ne_zero`,
`div_left_inj'` → `div_left_inj₀`, `PowerSeries.X_prime` → `prime_X`,
`finrank_eq_one_iff_of_nonzero'` → `finrank_eq_one_iff_of_ne_zero'`. Files: `ClassGroup/Basic`,
`DedekindDomain/{Different,Factorization}`, `Derivation/Flow`, `FractionalIdeal/Operations`,
`Kaehler/{DedekindDomain,DualNumber}`, `FunctionField/RiemannRoch`,
`HeltonVinnikov/{ClassGroup,HermitianSquare,Unramified}`, `Contraction/Mixing`,
`Convolution/{Symbol,Multiplicity}`, `Score/Hermite`.

**A deprecated module.** `Mathlib.RingTheory.DedekindDomain.AdicValuation` is a
`deprecated_module`, split into `AdicValuation/{Valuation,Completion,Ramification}`. Our mirror
`ToMathlib/RingTheory/DedekindDomain/AdicValuation.lean` moved to `…/AdicValuation/Valuation.lean`
(where `valuationSubringAtPrime` and `exists_primeCompl_mul_eq_of_integer` now live), with its
importers (`ToMathlib.lean`, `FunctionField/Place`, `Valuation/Discrete/IsDiscreteValuationRing`),
the book's excerpt path (ch. 22), Appendix C, the census, and the `paths:` header of
`.claude/rules/helton-vinnikov/03`. Past records naming the old path were left as they are
(they describe their time).

**Last two warnings**: line length in `Homogeneous.lean` (docstring) and `Incidence.lean`
(`tuplePoints`'s header); rewrapped.

## Checks of the pin move

- Mathlib paths cited in `ToMathlib/` docstrings: 59 do not exist, the same 59 as before the move
  (all named as destinations of new files); none disappeared.
- No import names a `deprecated_module`.
- `lake shake --keep-public --keep-implied --keep-prefix --add-public` asks only to add `public
  import Mathlib.Tactic.TypeStar` to 87 files, and `lake shake --keep-public` asks the same of 166
  files (every file writing `Type*`) and lists 47 imports to remove (44 at v4.35.0: 42 kept and
  the two `Tactic.Ring` swaps of `records/20261023_022517`). Each of the 47 is a mirror's own
  destination, cited in its file's docstring, or one of the two swaps, all of which the rule
  keeps (which three are new was not traced). The `TypeStar`
  advice is an artefact: Mathlib v4.36.0's `Mathlib/Init.lean` imports `Mathlib.Tactic.TypeStar`
  as `public meta import` (v4.35.0: plain `public import`), which shake does not count, and no
  Mathlib file imports it either. Not followed; the rule in `.claude/library-rules.md` says so.
- `lake comparator` **without** the wrapper still stops at once with "bwrap: Can't create file
  /run/user: Read-only file system": the wrapper stays, its comment now says Lake 4.35.0 and 4.36.0.

## Text updated

`CLAUDE.md` (toolchain line), `.claude/commands.md` (pin, "moved four times", Loogle line),
`.claude/mathlib-pitfalls/06-pin-moves.md` (a v4.36.0 section, the v4.35.0 one trimmed),
`00` (protected `Matrix.*_apply`), `01` (the polynomial refactor), `03` (`pow_apply_eq_iterate`),
`.claude/library-rules.md` (the `TypeStar` advice), `.claude/rules/tomathlib-census.md` (163
modules, 947 lemmas, 148 definitions, 34 imported by the main library; `Module/` 2,
`AdicValuation/Valuation`), `.claude/rules/mathlib-inventory/{01,02,03}` (`eval_smul`/`aeval_smul`
and `Module.Projective.trans` now in Mathlib, `irreducible_X_pow_sub_C_of_prime`),
`.claude/rules/helton-vinnikov/{03,05,06}`, `README.md` (toolchain, 163 modules),
`comparator/bwrap-compat.sh` (comment), the book (ch. 2 §2.4.1 `v4.36.0` and 163 in the table,
§2.4.2 the census figures, ch. 22 excerpt path, Appendix C regenerated by
`papers/tools/gen-library-tables.py`), `formalization.yaml` (`prompting_notes`: four moves, v4.33.1
to v4.36.0; `wall_time`: "89 days (2026-09-12 to 2026-12-09), in 33 recorded sessions" — the
count is taken from `records/`, since only this session's transcript is still on disk; the
2026-10-23 paper-notes session had not been counted). The "since Lean 4.35.0" mentions of
Comparator stay (historical). Memory `mathlib-pin-moves` notes this move.

`CLAUDE.md` with its imports: 87.6k characters (budget 100k), largest file 9.2k (budget 15k).

## Noted, not adopted

The v4.36.0 toolchain ships **Lean Beam** (`lean-beam`, `lean-beam-mcp`, `beam-daemon`, an
MCP server and CLI for agents), and Lake has a new `lake samply` command. Neither was asked for.

## Dead ends

- A first rewrapping script for the bracket lists that grew past 100 columns mis-indented
  cascaded wraps (this project indents continuation lines by 2 past the tactic). Backups restored,
  replaced by a script reflowing the whole bracket list.
- The docstring of `Homogeneous.lean` came out overlong twice before the last rewrap.

## Mathlib names

Found: `Module.Projective.trans`, `MvPolynomial.IsHomogeneous.eval_smul`/`aeval_smul`,
`AddMonoidAlgebra.coeff_smul_apply`, `Polynomial.coeff_monomial_apply`,
`ContDiffAt.hasStrictFDerivAt_fderiv`, `Submodule.le_of_le_smul_of_le_jacobson`,
`Ideal.jacobson_bot`, `irreducible_X_pow_sub_C_of_prime`, `pow_apply_eq_iterate`,
`trailingCoeff_ne_zero`, `div_left_inj₀`, `PowerSeries.prime_X`,
`finrank_eq_one_iff_of_ne_zero'`, the `coeToSubmodule_*` and `coeIdeal_*` names above.
Gone as constants: `Polynomial.coeff`; deprecated: `Polynomial.ext`/`ext_iff`, `toFinsupp`,
`ofFinsupp`, `coeff_inj`.

## Open `sorry`s

None.

## Follow-up prompt: code review

> /code-review high Please do the usual code review. Especially, check carefully if the lean code
> is written well, matching the Mathlib standards.

The review (a forked skill) found no correctness bug: `lake build` clean, and
`check-formalization-yaml.py --lean` printing OK. It reported eight points, six nits and two
pre-existing. Each was checked against the pin before planning, and all eight held. The user
approved a plan fixing all of them.

1. `\lean{X_pow_sub_C_irreducible_of_prime}` (book ch. 21 §1) named the deprecated alias
   (`FieldTheory/KummerPolynomial.lean:124`): now `irreducible_X_pow_sub_C_of_prime`.
2. Pitfall `01` said `coeff_smul_apply` and `finsetSum_coeff` had become `@[simp]`. Neither has
   (`MonoidAlgebra/Defs.lean:323`, `Polynomial/Coeff.lean:79`). A scratch file showed that plain
   `simp` proves both applied forms through the unapplied `@[simp]`
   `AddMonoidAlgebra.coeff_smul`/`coeff_sum`, which is why "simp argument is unused" fired. The
   pitfall and the line of this record above are corrected.
3. Pitfall `02` still said `Polynomial.ext`, rule `helton-vinnikov/04` still `count_coe`: updated.
4. `Kaehler/DedekindDomain.lean`: the Nakayama bound `(maximalIdeal_le_jacobson ⊥).trans_eq
   Ideal.jacobson_bot` is now `(ringJacobson_eq_maximalIdeal R).ge`, Mathlib's own idiom
   (`RingTheory/LocalRing/Etale.lean:69`). Pitfall `06` names it.
5. `FractionalIdeal.count_coe_eq_multiplicity` → `count_coeIdeal_eq_multiplicity`, following
   Mathlib's `count_coeIdeal` (`Factorization.lean`, its docstring, book ch. 22 §6.2, rule `04`).
   `formalization.yaml` does not name it; no deprecated alias, as nothing outside uses it.
6. The `ext` tactic replaces `AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ …` in tactic position:
   `DedekindDomain/SplitUnramified.lean`, `Score/Hermite.lean`, `Score/Quadrature.lean`, and
   `HeltonVinnikov/Unramified.lean` with `ext n : 2`. Over `ℝ⸨X⸩` plain `ext n` descends through
   `HahnSeries`'s ext lemma (scratch: "Type mismatch … `(p.coeff n).coeff x✝`"); over a field and
   over `ℂ` it stops at the coefficient. The term form stays where it is an argument:
   `Convolution/Symbol.lean:109`, `HeltonVinnikov/ClassGroup.lean:81` (`show … from`),
   `RatFunc/Complex.lean:248`. Pitfalls `01` and `02` say so.
7. `MvPolynomial/Homogeneous.lean` (pre-existing): `hdeg` is
   `(hφ.degree_eq_sum_deg_support hd).symm`, the lemma Mathlib's `eval₂_smul` uses, instead of a
   copy of its proof.
8. `RatFunc/Complex.lean` (pre-existing) imported `FieldTheory.KummerExtension` for one lemma of
   `FieldTheory.KummerPolynomial`. Switching to `KummerPolynomial` built, but `lake shake
   --keep-public` then listed it as removable: `RatFunc/AsPolynomial.lean` already reaches it.
   The import is dropped and the docstring says where the lemma comes from; the package builds
   9024 jobs instead of 9026.

In passing, the 149-column bullet of pitfall `01` (from before this session) was rewrapped.

**Checks.** `lake build`: 9024 jobs, no warning, no `sorry` (the first docstring edit of
`Complex.lean` gave a line-length warning, rewrapped). `check-formalization-yaml.py --lean`: OK.
`lake shake --keep-public --keep-implied --keep-prefix --add-public`: only the 87 `TypeStar`
lines; the `--keep-public` report is identical to the one at the move. `lake comparator`
(with the wrapper): "Your solution is okay!", exit 0. The book: `make` passes every guard,
`make check-lean` resolves 1428 declarations and compiles 27 examples; pages 440 and 482
rendered and read. Budget 87.9k, largest file 9.2k.

**Dead end.** The first Comparator run was stopped after its build step, so that the import
removal of item 8 could be rebuilt without racing it, and run again.

**Mathlib names.** Found: `IsLocalRing.ringJacobson_eq_maximalIdeal`
(`LocalRing/MaximalIdeal/Basic.lean`), `MvPolynomial.IsHomogeneous.degree_eq_sum_deg_support`,
`AddMonoidAlgebra.coeff_sum` (`@[simp]`), `AddMonoidAlgebra.ext` (`@[ext]`),
`irreducible_X_pow_sub_C_of_prime` (`FieldTheory/KummerPolynomial.lean`).

**Open `sorry`s.** None.

## Follow-up prompt: second code review

> /code-review medium Please do the usual code review. Especially, check carefully if the lean
> code is written well, matching the Mathlib standards.

The review again found no correctness bug, and every check it ran passed: the build logs replayed
with `--wfail`, `check-formalization-yaml.py --lean`, strict shake (only `TypeStar`) and a recount
of the `ToMathlib/` census (163 modules, 947 lemmas, 148 definitions, 34 direct imports). It
reported three nits, each checked before planning.

1. **The term form `AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ …` was left at three sites**,
   the ones item 6 above kept because they are arguments. At this pin `Polynomial.ext` and
   `Polynomial.ext_iff` are both deprecated (`Polynomial/Basic.lean:599-605`), so no
   polynomial-level term is left, and `by ext n` is the form that hides the representation. This
   reverses item 6's choice. `Convolution/Symbol.lean` (`conv_assoc`) now ends its `refine` with
   `?_` and runs `ext k`. `HeltonVinnikov/ClassGroup.lean` has `show … by ext n : 2; rw […]`, with
   depth 2 because the coefficients are in `ℝ⸨X⸩`, as in `Unramified.lean`. `RatFunc/Complex.lean`
   has `⟨by ext n; simpa using (key n).1, by ext n; simpa using (key n).2⟩`. All three built at
   the first try. No term-form site is left in the project. Pitfall `01` says to write `by ext n`
   in term position too.
2. **Pitfall `05` named `AdicValuation.lean`**, now a `deprecated_module`. A walk over Mathlib's
   import graph showed that `DedekindDomain/Factorization.lean` reaches none of
   `AdicValuation/{Valuation,Completion,Ramification}` and none of them reaches it. The pitfall
   now says that. In passing, its 102-column first bullet was rewrapped.
3. **Past records name moved module paths** (`records/20260922_013530/summary.md:237`, `:4064`),
   while `.claude/library-rules.md` said a module move "visits … the records that name the old
   path". In practice, this record and `20260922_013530` (line 4850) both left past records as
   written. Asked, **the user chose to reword the rule to match the practice**: the session's
   record names the move, and past records keep the old path. The two records are untouched.

The book quotes none of the three changed proofs, and `formalization.yaml` names none of the
changed declarations.

**Checks.** `lake build`: 9024 jobs, no warning, no `sorry`. `check-formalization-yaml.py
--lean`: OK (19 main results, 78 alignment entries, 144 declarations). `lake comparator` (with
the wrapper): "Your solution is okay!", exit 0. The book: `make` passes its guards (no `.tex`
changed), `make check-lean` resolves 1428 declarations and compiles 27 examples. No import
changed, so shake was not rerun. Budget 88.0k, largest file 9.2k. No line over 100 columns in
the changed files.

**Open `sorry`s.** None.

## Follow-up prompt: third code review

> /code-review high

The review found no correctness bug. Every check it ran passed: `lake build --no-build --wfail`
(9024 jobs), `check-formalization-yaml.py --lean` (no line to report), the book's `check-lean`,
`gen-statement-map --check`, `gen-library-tables --check` and `check-voice`, and a recount of the
`ToMathlib/` census (163 modules, 947 lemmas, 148 definitions, 34 direct imports). Both of its two
nits were checked against the files before planning.

1. **The moved module is untracked.** `ToMathlib/RingTheory/DedekindDomain/AdicValuation/`
   (holding `Valuation.lean`) and this record's directory show as `??` in `git status`. The old
   `AdicValuation.lean` shows as deleted and three files import the new path. A `git commit -a`
   would leave the module out, and a fresh clone would fail to build. The user owns commits, so
   nothing was changed. The fix is `git add ToMathlib/RingTheory/DedekindDomain/AdicValuation/
   records/20261209_010420/` before committing.
2. **Two texts disagreed about where `IsDiscreteValuationRing.maximalIdeal` lives.** The module
   docstring of `ToMathlib/RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean` said "the
   file below it", and `.claude/rules/helton-vinnikov/03-theorem-4-1-places.md` said "the file
   *above* it". It is defined in the destination itself,
   `Mathlib/RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean:41`, which imports
   `Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation` (line 8). Both texts now name the
   destination and say it imports `AdicValuation/Valuation.lean`. The docstring's title line, the
   one Appendix C quotes, is unchanged.

`formalization.yaml` names no changed declaration, and no `.tex` file changed.

**Checks.** `lake build`: 9024 jobs, no warning, no `sorry`. `check-formalization-yaml.py
--lean`: OK (19 main results, 78 alignment entries, 144 declarations). `gen-library-tables.py
--check`: Appendix C agrees. No line over 100 columns in the changed module.

**Open `sorry`s.** None.
