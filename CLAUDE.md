# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this repository is

A Lean 4 / Mathlib formalization of the paper *When Finite Free Curves Split* (Hashemi–Hyun,
arXiv:2609.10367, `When Finite Free Curves Split.pdf` at the repo root), together with two
non-code deliverables that are part of the project, not afterthoughts:

- `papers/` — a LaTeX book that lays out *what* is formalized, *in which order*, and explains each
  milestone (definitions, lemmas, proof ideas) for undergraduates and early graduate students.
- `records/` — a log of the formalization process itself. This is also an experiment in
  autoformalization, so each Claude Code session gets its own summary.

Toolchain: `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1` (pinned in `lakefile.toml`; do not bump
without asking), plus `loogle` as a dependency for searching Mathlib.

## Commands

```bash
lake build                                   # build every default target
lake build FiniteFreeCurves.Convolution.Def  # build one module
lake env lean FiniteFreeCurves/Foo.lean      # typecheck a single file, prints errors/warnings/#eval output
lake exe cache get                           # fetch Mathlib .oleans (already present in .lake/; only needed after a fresh clone)
```

Mathlib is prebuilt in `.lake/packages/mathlib`; never run `lake build Mathlib` or `lake update`
(the latter would move the pinned revision and force a multi-hour rebuild).

There is no test suite. "Tests" are: the file compiles with no `sorry` warnings, and
`#check`/`example` blocks placed at the bottom of a file while developing (remove before finishing).
To check that a batch of *statements* is well-typed before committing to a design, put them with
`sorry` proofs in a scratch file outside the repo and run `lake env lean` on it (this was how the
book's Lean listings were validated; see `records/20260912_082729`).

The book: `make` in `papers/` builds `main.pdf` (LuaLaTeX + biber via latexmk); `make clean`
removes everything generated, including the PDF. Build products are git-ignored.
`make` also runs three guards, all of which fail the build, because all three failures they catch
are otherwise silent: `papers/tools/check-listings.py` before LuaLaTeX, for Unicode characters the
`listings` package cannot place; `make check-glyphs` after it, for characters LuaTeX had to
drop for want of a glyph; and `make check-overflow`, for content that ran off the bottom of a
page (see "Unicode in Lean listings" and the two paragraphs after it). Each can be run on its own
(`make check-listings`, `make check-glyphs`, `make check-overflow`).

### Searching Mathlib

Loogle is built into the workspace. From the command line:

```bash
lake exe loogle 'Polynomial.roots'                         # by constant
lake exe loogle '⊢ Polynomial.natDegree (_ * _) = _'        # by conclusion shape
lake exe loogle --json 'Multiset.card, Polynomial.roots'    # machine-readable
lake exe loogle -i                                          # interactive, reads queries from stdin
```

The first call builds and caches a search index next to the Mathlib `.olean`s (slow, minutes);
later calls take seconds. The `#find` command from `Loogle.FindCommand` also works inside a Lean
file, but never leave `import Loogle...` in a committed module — it is a search tool, not a
dependency of the mathematics. Plain `grep -rn` over `.lake/packages/mathlib/Mathlib` is often
the fastest way to confirm that a name exists at the pinned version.

Other in-file search tools that work without extra imports: `exact?`, `apply?`, `rw?`, `simp?`,
`#check @Name`, `#print Name`.

### Reading the PDF

`pdftotext`/poppler are not installed, so the `Read` tool cannot render the PDF. Extract text with
Python instead (`pypdf` is available):

```bash
python3 -c 'import pypdf; r=pypdf.PdfReader("When Finite Free Curves Split.pdf"); print("\n".join(p.extract_text() for p in r.pages))'
```

Math symbols come out garbled (`∥𝑤∥ 2 2` for `‖w‖₂²`); read formulas in context or ask the user
when a statement is ambiguous. The book (`papers/`) already restates every numbered result of the
paper in readable form, so read the book's chapter first and consult the PDF only to double-check.

## Lean conventions enforced by `lakefile.toml`

- `weak.linter.mathlibStandardSet = true`: Mathlib's style linters run on this project. Treat
  linter warnings as errors to fix (docstrings on `def`/`theorem`, line length 100, no
  trailing `.` in names, etc.).
- `relaxedAutoImplicit = false`: only single-letter auto-bound implicits are allowed. Declare
  variables explicitly.
- `weak.linter.style.header = false`: the one Mathlib style linter that is off, since this is not
  a Mathlib file and carries no copyright header. Every other linter warning is still to be fixed.
- `maxSynthPendingDepth = 3`, `pp.unicode.fun = true`.

**Arithmetic side goals: `lia`, never `omega`.** `lia` is Lean core's thin wrapper around `grind`
with only the linear-integer-arithmetic solver enabled ("Please use `grind` instead if you need
additional capabilities" — `Init/Grind/Tactics.lean`). It is the house tactic for every `ℕ`/`ℤ`
side goal, truncated subtraction included. `omega` is not used in this project. Reach for `grind`
only when a goal needs a solver `lia` does not have — case splitting, congruence closure,
ematching — and say in a comment which one, because as of `records/20260914_082611` no goal in the
library needs it: every arithmetic side goal is `lia` (166 as of `records/20260917_145632`).
The point of the narrow tactic is that it documents the step as *only* arithmetic, and that a
later edit which changes the goal's character fails loudly instead of succeeding slowly.

**Unicode in Lean listings (the book).** `listings` only knows how to typeset characters up to
U+00FF. Anything above that used to be emitted before the characters it should follow, silently:
`(α : Fin n → ℝ)` printed as `α( : Fin n → ℝ)`, `t₀` as `₀t`, `hα` as `αh`. `papers/preamble.tex` now extends
listings' extended-character table over the code blocks Lean notation uses (`\lstuniRanges`);
a character outside those blocks reverts to the old behaviour with no warning, so
the check that `make` runs lists any such character, and `\lstuniRanges` and the
`RANGES` table in `papers/tools/check-listings.py` must be extended together. Fixed in
`records/20260914_003817`.

**Characters with no glyph (the book).** A second, unrelated silent failure: the mono font is
DejaVu Sans Mono, which lacks many of the characters Lean uses (`ℓ`, `𝒟`, `𝔼`, …).
`papers/preamble.tex` gives it a luaotfload fallback to `latinmodern-math.otf`, which covers them
— but only inside normal text and `lstlisting`. It does **not** apply inside `\lean{}` and
`\file{}`, which are `\path`: there the character is dropped from the PDF and LuaTeX only writes
`Missing character:` into `main.log`, so the build succeeds with the character simply absent. Use
such a character in an `lstlisting`, never in `\lean{}`. `make check-glyphs` greps the log and
fails the build on any dropped character. Found in `records/20260914_030224`.

**Content that runs off the page (the book).** A third silent failure: a `tabular` cannot break
across pages, so once one outgrows a page its remaining rows are simply absent from the PDF, and
LuaTeX says so only as `Overfull \vbox … while \output is active`. The file tables of Appendix
A.1.3 had been losing rows that way for several sessions (found in `records/20260917_180012`,
ninth part). They are `longtable` now — the package is loaded, and `\endhead` repeats the header
row — and **any table that can grow must be one**; `make check-overflow` fails the build on any
overfull `\vbox`.

Pitfalls found at this Mathlib version (details in `records/20260912_082729`): the root-namespace
`Finset.antidiagonal` resolves to the `Set.IsPWO` version, so write
`Finset.HasAntidiagonal.antidiagonal k` from outside `namespace Finset`; infix notation for the
convolution needs explicit precedences (`p:71 " ⊞[" n "] " q:71`) or it swallows a following `=`;
`Polynomial.Splits` takes no ring-hom argument. More in `records/20260914_055709`: the antidiagonal
sum lemmas are `Finset.Nat.sum_antidiagonal_swap` / `Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk`
(namespace `Finset.Nat`), `Nat.succ_mul_choose_eq` does not exist (use `Nat.choose_succ_right_eq`
with `Nat.choose_mul_succ_eq`), `finset_sum_coeff`/`eval_finset_sum` are deprecated for
`finsetSum_coeff`/`eval_finsetSum`, and a `(by lia)` passed to a lemma whose index is still a
metavariable sees no goal — name the implicit (`(n := m + k)`) first. More in `records/20260914_150828`: the same trap with `have := lemma _ (by lia)`
where the `_` is only fixed by a later `rw` (give the argument explicitly); after `set k := e with hk`,
a lemma that produces a fresh `e` gives `lia` a different atom from `k` (`rw [← hk]` first, or state
`k ≤ n` as a `have`); `classical` inside a proof whose *statement* mentions `Multiset.toFinset` on `ℝ`
makes the `DecidableEq` instances disagree (drop `classical`); `push_neg` is deprecated at this
version, use `push Not`; `natDegree_derivative` (unconditional, `= natDegree - 1`) exists, and
`degree_derivative_eq` is deprecated. More in `records/20260917_064020`: `convert … using 1` on a `HasDerivAt` goal with
a `Pi`- or product-valued function leaves an unprovable instance goal, use
`HasDerivAt.congr_deriv` + `funext`; `HasFDerivAt.comp`/`comp_hasDerivAt_of_eq` need the
composition written syntactically (`(fun w ↦ …) ∘ fun σ ↦ …`) or elaboration times out;
`HasDerivAt.sum` returns a `Finset` sum of *functions* (`Finset.sum_fn` converts);
`ContDiffAt.differentiableAt`/`hasStrictFDerivAt` take `n ≠ 0`; `contDiff_apply 𝕜 E i` takes
`𝕜 E` explicitly; `.comp` dot notation on a `HasDerivAt` resolves to `HasFDerivAtFilter.comp`
when `Mathlib.Analysis.Calculus.Deriv.Comp` is not imported; `open Set` with `open Finset` makes
`mem_Ioi`/`card_le_card` ambiguous; a literal `1` typed only through an implicit `K` elaborates
as `ℕ` (write `(K := K)`); `𝔼` needs `open scoped BigOperators`. More in
`records/20260917_145632`: `Set.mem_setOf_eq` is deprecated (use `change`); there is no
`Pi.single_ne_zero` for plain `Pi`; `ℙ` is scoped to `LinearAlgebra.Projectivization`;
`conjStarAlgAut_apply` is in namespace `Unitary`, not root; `submatrix_mul_equiv` with
`Equiv.refl` does not match `id` (use `submatrix_mul … Function.bijective_id`); unqualified
`add_apply`/`smul_apply` are ambiguous with `Matrix.*` under `open Matrix`;
`X_pow_dvd_iff.1 … (by lia)` leaves the exponent a metavariable; `hasDerivAt_pi` needs
`Mathlib.Analysis.Calculus.Deriv.Prod`; `Multiset.prod_X_sub_C_coeff` is in
`Mathlib.RingTheory.Polynomial.Vieta`; Mathlib has no Jacobi formula for `det`, no
`trace (Mᵀ * M) = ∑ Mᵢⱼ²`, and no ordered orthogonal diagonalisation (all now in `ToMathlib/`).
More in `records/20260917_160239`: `Mathlib.Algebra.Order.Ring.Lemmas` does not exist (use
`Order/Ring/Defs`); `Polynomial.natDegree_pow` needs `[NoZeroDivisors R]`, use
`natDegree_pow_le` over a bare semiring; `Finset.le_sup hi` and `Finset.sum_le_sum` usually
cannot infer the function, pass `(f := …)` or name the majorant in a `have`; after
`set x := e with h` (`h : x = e`) a later lemma still mentions `e`, so chain equations
(`h.trans h'`) instead of rewriting; `rw [submatrix_smul]` produces a `Pi`-smul of a *function*
that `Matrix.det_smul` no longer matches (state the `rfl` yourself, with both coercions
ascribed); `rw [Matrix.charpoly_map]` leaves the type displayed as `Fin n → Fin n → ℝ`, so
dot-notation on the result fails without an ascription; `rw [Matrix.charpoly_add_smul_eq_map]`
with no explicit arguments rewrites the wrong occurrence (`(A.map C + X • B.map C).charpoly`
matches with `t := X`); `rw [← Fintype.sum_prod_type]` does not fire on `∑ i, ∑ j, f i j`
(higher-order pattern) — supply the equation as a `have` proved by `(Fintype.sum_prod_type _).symm`;
`ext i j` on an equation of `Matrix _ _ ℝ[X]` descends *three* levels (it also applies
`Polynomial.ext`), use `refine Matrix.ext fun i j ↦ ?_`; `simp [mul_comm]` on
`a * y = y * a` loops, finish with `ring`. Mathlib has `IsRealClosed`
(`Mathlib/FieldTheory/IsRealClosed/Basic.lean`, very basic) and Sylvester's law of inertia
(`Mathlib/LinearAlgebra/QuadraticForm/Signature.lean`), but **no Puiseux series** and no
Jacobians of curves. Its code review added: `Polynomial.eq_of_infinite_eval_eq`
(`Mathlib/Algebra/Polynomial/Roots.lean`) is the "two polynomials agreeing on an infinite set
are equal" lemma — do not rebuild it from `eq_zero_of_infinite_isRoot`; `show` where `change`
would do trips the `linter.style.show` linter; and `interval_cases n` can be avoided (and with
it the `Mathlib.Tactic.IntervalCases` import) by `match n, hn, … with` listing the small cases,
which also lets the dependent hypotheses be re-bound. More in `records/20260917_180012`
(follow-up, `ms:hv-sylvester`): **a Mathlib `def` that is not `@[expose]`d (e.g.
`QuadraticForm.sigNeg`) cannot be unfolded from a `module` file** — `unfold`, `change`, `rfl`
all fail although they succeed in a plain `import Mathlib` scratch file, so a scratch file is
not a faithful test of that; Mathlib exports the defining equation as a lemma for exactly this
reason (`QuadraticForm.sigPos_neg : sigPos (-Q) = sigNeg Q`), so look for that lemma before
restating the definition (the code review caught a duplicate). Bounds on `sigPos` are
`QuadraticForm.sigPos_le_card_of_ker_nonpos` / `card_le_sigPos_of_pos` in `ToMathlib/`. `AdjoinRoot.liftHom` does not exist (use `liftAlgHom f (Algebra.ofId R S)`,
and pass the `aeval` root proof directly, not through `rwa [aeval_def]`, or later `rw`s hit
"motive is not type-correct"); `Complex.reLm_apply` is `reLm_coe`; `push_cast` does not move
`ofReal` through an `if`; `Finset.sum_ite_eq'` is the `if x = a` form; `positivity` cannot use
`a ≠ 0` (`sq_pos_iff.2`); `AdjoinRoot.powerBasis'_basis` is not generated by `@[simps]`;
`Ideal.inf_eq_mul_of_isCoprime` is deprecated for `mul_eq_inf_of_isCoprime`; `roots_one` gives
`∅` not `0`; `Monic.natDegree_eq_zero` is the `= 0 ↔ = 1` lemma; Mathlib has no trace formula
for `AdjoinRoot` beyond the generator, no CRT for `AdjoinRoot`, no signature of a trace form
(all now in `ToMathlib/`). More in the same record (third part, `ms:hv-codifferent`): Mathlib's
`Different.lean` has the complementary module (`Submodule.traceDual`, `FractionalIdeal.dual`,
`dual_eq_mul_inv`), the different (`differentIdeal`, `coeIdeal_differentIdeal`) and Dedekind's
different theorem (`not_dvd_differentIdeal_iff`, with `Algebra.IsUnramifiedAt`) — use them, do
not restate; what it lacked was the perfectness of `LinearMap.BilinForm.dualSubmoduleToDual` on
a lattice (its own `TODO`), now `ToMathlib/LinearAlgebra/BilinearForm/DualLattice.lean`, via
"a submodule spanning over the fraction field is a localized module"
(`Submodule.isLocalizedModule_subtype`, `ToMathlib/RingTheory/Localization/Module.lean`).
`FunctionField` is a Mathlib name (a `Prop`). `IsDedekindDomain (integralClosure A L)`,
`IsFractionRing`, `Module.Finite` and `IsLocalization` for the integral closure are instances
only when `K = FractionRing A`; with `K = RatFunc ℝ` apply `integralClosure.isDedekindDomain A K L`
etc. explicitly. `IsTorsionFree ℝ[X] (AdjoinRoot g)` over `RatFunc ℝ` times out in instance
search (prove it by hand); `IsTorsionFree B L` does not follow from `IsFractionRing B L` by
instance search either. `LinearMap.BilinForm.Nondegenerate` is a pair
`SeparatingLeft ∧ SeparatingRight`. `LinearEquiv.ofLinear` is deprecated for `ofLinearMap`.
Passing a lemma about `((I : Submodule B L) : Set L)` where `(N : Set L)` with `N : Submodule R L`
is expected unifies `R := B`; name `N := (…).restrictScalars A` explicitly. `rw [inv_inv]` on
fractional ideals fails (instance path); `exact (inv_inv (…)).symm` works. A theorem that does
not mention an explicit `variable` does not take it as an argument (`module_finite ℝ[X] I`).
`Module.IsTorsionFree.trans_faithfulSMul R A M` is the torsion-freeness of a tower (do not
prove it by hand). Before writing a ToMathlib docstring's "merge cost", check the import
direction between the two Mathlib files involved (the review caught a cycle), and follow the
destination's imports *transitively*, not just its header — a later review found four merge
costs overstated because the import was already reached through an intermediate file. More in
the same
record (fourth part, `ms:hv-harder`): Mathlib has orthogonal bases of bilinear forms only over
fields (`exists_orthogonal_basis`, `isCompl_span_singleton_orthogonal`), no Harder theorem and
no reduction theory for `K[X]`-lattices (all now in `ToMathlib/LinearAlgebra/BilinearForm/`,
following Knus, *Quadratic and Hermitian Forms over Rings*, VII §2 — Djoković's paper itself is
behind a 403 for the fetch tool; Knus's scan on Ranicki's site has no text layer, render pages
with `gs` and read them as images). `Basis` is `Module.Basis` (a file needs `open Module`, else
"unknown identifier `Basis`" with a misleading auto-implicit note). `Real.sqrt` needs
`Mathlib.Analysis.Real.Sqrt`. `WithTop ℕ` has no `WellFoundedLT` instance by that name, `ℕ∞`
has; `WithBot ℕ` has no `SuccAddOrder` (so `Order.lt_add_one_iff` fails there). `Pi.Lex` is
exposed: `toLex x < toLex y` is proved by `⟨i, fun j hj ↦ _, _⟩`; but define a measure as a
plain function and apply `toLex` only in the `<`, or `rw [dif_pos]` fails under it.
`Submodule.linearProjOfIsCompl` is deprecated for `Submodule.projectionOnto`;
`LinearEquiv.ofLinear` for `ofLinearMap`; `ENat.coe_lt_top` for `natCast_lt_top`.
`LinearMap.map_smul₂` rewrites `B (c • x) y` and leaves the result already applied. A
class-valued `def` needs `@[instance_reducible]`; `letI` on a `Prop` goal is linted (use
`let`/`have`); `unusedDecidableInType`/`unusedFintypeInType` fire only in `lake build`, not in
`lake env lean`. `?_` inside `obtain … := ih _ (fun i ↦ ?_)` is silently absorbed (state the
`∀ i` fact as a `have` first). `exact_mod_cast` does not identify `WithBot.some` with
`Nat.cast` on `WithBot ℕ` (`Nat.cast_withBot`, `← WithBot.coe_add` first). `simp` turns
`Fin.castSucc ⟨i, h⟩` into `⟨i, _⟩` before `Fin.lastCases_castSucc` can fire (`simp only` with
the two lemmas, then `rfl`). `linear_combination` is not imported by the bilinear-form files.
More in the same record (fifth part, Newton–Puiseux): Mathlib has **Weierstrass preparation**
(`Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean`:
`PowerSeries.exists_isWeierstrassFactorization`, `IsWeierstrassDivision.unique`,
`Polynomial.IsDistinguishedAt.algEquivQuotient`, `IsWeierstrassFactorization.natDegree_eq_toNat_order_map`)
and **`PowerSeries.expand p hp : R⟦X⟧ →ₐ[R] R⟦X⟧`** for `X ↦ X ^ p`
(`Mathlib/RingTheory/PowerSeries/Expand.lean`, with `order_expand`, `expand_mul`, `expand_X`,
`coeff_expand_mul`) — look for both before building anything; it has **nothing** named Puiseux,
no Newton polygon, no henselian instance for `k⟦X⟧`, no factorization-lifting along a henselian
ring (an explicit `TODO` in `RingTheory/Henselian.lean`), and no `Valued`/`NormedField` instance
on `HahnSeries`. `IsAdicComplete (Ideal.span {X}) (PowerSeries R)` is an instance and
`PowerSeries.maximalIdeal_eq_span_X` is a theorem, but Mathlib never combines them, so
Weierstrass preparation does not apply to `k⟦X⟧` until one does (now in
`ToMathlib/RingTheory/AdicCompletion/Completeness.lean`). `AlgHom.toRingHom` is **not** the
simp-normal form (`AlgHom.toRingHom_eq_coe` is `@[simp]`), but the ascription
`(PowerSeries.expand e he : K⟦X⟧ →+* K⟦X⟧)` does not elaborate — the implicit ring is still a
metavariable when the coercion is inserted — so write
`(PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)`, and use `RingHom.coe_coe` inside proofs.
**Inside `namespace PowerSeries` the `C` and `X` are the power-series ones**, and a `Finset.sum`
of polynomials over `K⟦X⟧` then fails to elaborate ("typeclass instance problem is stuck"); a
file mixing the two belongs in `namespace Polynomial` with `open scoped PowerSeries`, qualifying
`PowerSeries.X`/`PowerSeries.coeff`/`PowerSeries.expand`. `div_le_div_iff` does not exist (it is
`div_le_div_iff₀`); `WithTop.mul_top` does not rewrite in `ℕ∞` (use `ENat.mul_top`); `lia`
cannot prove `(n - j) * p + p * j = n * p`, which is nonlinear (`mul_comm`, `← Nat.add_mul`,
`Nat.sub_add_cancel`); `taylor_apply` takes `r` before `f`, so `taylor_apply e` silently fills
`r`; a definition copied from Mathlib may need `noncomputable` here that it does not need there
(`PowerSeries.divXPowOrder`); and `lake env lean` on a file whose `ToMathlib` dependency has
never been built fails with "object file … does not exist". More in the same record (sixth
part, Newton–Puiseux over Laurent series): `Polynomial.Splits` is **unary** at this version and
has `Splits.prod`, `Splits.X_sub_C`, `Splits.map`, `Splits.roots_ne_zero`,
`splits_iff_card_roots` and — the lemma that makes clearing denominators reversible —
**`Polynomial.Splits.scaleRoots`**; `Polynomial.lifts_and_natDegree_eq_and_monic` turns "every
coefficient is in the range of a ring hom" into an actual monic preimage of the same degree, so
never build one by hand. `HahnSeries.embDomainAlgHom` **cannot** be used to define a
substitution on `R⸨X⸩`: `Algebra R R⸨X⸩` resolves to `HahnSeries.powerSeriesAlgebra`, which is
not defeq to the `HahnSeries.instAlgebra` that lemma produces, so the `AlgHom` is a type
mismatch — use `embDomainRingHom` (a `RingHom` is what `Polynomial.map` wants anyway).
`PowerSeries.coeff_coe (i : ℤ) : (↑f).coeff i = if i < 0 then 0 else coeff i.natAbs f` is the
bridge every coefficient computation over `K⸨X⸩` goes through. `mul_le_mul_left` is not the iff
(`mul_le_mul_iff_of_pos_left` is); `Int.neg_natAbs_le` does not exist (`neg_abs_le` with
`Int.abs_eq_natAbs`); `positivity` does not prove `¬ (a < 0)` (`not_lt.2 (by positivity)`); a
file mixing `Polynomial` and `HahnSeries` needs `open HahnSeries hiding C`, and one that only
wants the `R[X]` notation needs `open scoped Polynomial` or `R⸨X⸩[X]` elaborates to nonsense
("Invalid field notation"); `set` on `f.natDegree` inside a proof over `K⸨X⸩` causes
"(deterministic) timeout at whnf". **The book cannot print `⸨⸩`**: U+2E28/U+2E29 have no glyph
in `latinmodern-math.otf` and are outside `\lstuniRanges`, so write `(LaurentSeries K)[X]` in
listings. More in the same record (seventh part, `ms:hv-ramified`): **`lake env lean` does not
apply `lakefile.toml`'s `leanOptions`**, so `relaxedAutoImplicit = false` and the Mathlib linter
set are *not* in force there — a file can typecheck under `lake env lean` and fail under
`lake build` (an out-of-scope section variable was silently auto-bound twice); verify with
`lake build <module>`. Mathlib has **no bundled ring hom for `HahnSeries.map`** (now
`HahnSeries.mapRingHom` in `ToMathlib/`; it needs `Semiring`, not `NonAssocSemiring`, because
`HahnSeries.map_one` needs `MonoidWithZero`, and the bundled coercions `f.toMonoidWithZeroHom`
etc. do not unify inside `HahnSeries.map` unless the goal is first fixed with `change`), no
statement of the degree of `K((x)) | K((x^e))`, and **nothing about the finite extensions of a
Laurent series field**; `Mathlib/FieldTheory/IsRealClosed/Basic.lean` is still only the
definition (no Artin–Schreier). `Finset.mem_val` is an `Eq` of `Prop`s, not an `Iff`, so `.1`
does not apply (use `Finset.mem_def.2`); `minpoly.natDegree_le` names its rings `A`, `B`;
`IntermediateField.finrank_top` is `finrank ↥⊤ E = 1` and the useful one is `finrank_top'`;
`rw [← finrank_fieldRange_expand he]` fails with "motive is not type correct" because `e` occurs
in the proof argument of `expand K e he` (rewrite forward in a hypothesis instead); `congr 2` on
`A * single a 1 = A * single b 1` leaves an equation of *functions* `single a = single b`;
a `ring` that only closes through `ring_nf` reports its failure as an **info**, and the build
still succeeds; `lia` cannot see through `Nat.div`/`Nat.mod` with a variable modulus (supply
`Nat.div_add_mod m p` first); and `omit … in` goes *before* the docstring, not between it and
the `theorem`. More in the same record (eighth part, `ms:hv-realsplit`): with `open Polynomial`
in scope a bare `mapRingHom` resolves to `Polynomial.mapRingHom`, silently and in the wrong
direction, so qualify `HahnSeries.mapRingHom` in any file that opens both; `ext x` on an
equation of ring homomorphisms of Laurent series descends *two* levels (it also applies
`HahnSeries.ext`), use `refine RingHom.ext fun x ↦ ?_`; `lia` does not prove
`(e * 2 : ℤ) ∣ 2 * n → (e : ℤ) ∣ n` (the divisor is not a literal, so the witness equation is
nonlinear — destructure and cancel with `mul_left_cancel₀`); and chaining two lemmas that share
an implicit unit leaves both metavariables open ("don't know how to synthesize implicit
argument"), so name the intermediate step as a `have` or pin it with `(z := (u : ℂ))`. Mathlib
**does** have the completion (`LaurentSeries.ratfuncAdicComplRingEquiv`), Dedekind's different
theorem (`not_dvd_differentIdeal_iff`), signatures over any linearly ordered commutative ring
(`QuadraticForm.sigPos`) and the lexicographic order on Hahn series
(`Mathlib/RingTheory/HahnSeries/Lex.lean`, `IsStrictOrderedRing (Lex R⟦Γ⟧)`), but **no
decomposition `L ⊗_K K_v ≅ ∏_w L_w`** of a finite extension over a completion, which is what
Hanselka's Corollary 3.5 needs. More in the same record (ninth part, `ms:hv-laurentsplit`):
`Lex α` carries the algebraic instances (`Algebra/Order/Ring/Synonym.lean`, `Field (Lex K)` in
`Algebra/Field/Basic.lean`), so `Lex ℝ⸨X⸩` *is* a linearly ordered field and `toLex` commutes
with the ring operations by `rfl` — positivity of `x : ℝ⸨X⸩` is written `0 ≤ toLex x` without
leaving the type, with `HahnSeries.lt_iff` as the coefficient criterion; `Polynomial.continuousAt`
applied to a neighbourhood membership returns a `(𝓝 0).1 …`, not an `∀ᶠ`, so bind it to a
`have h : ∀ᶠ …` before using `.filter_mono`; a `?_` inside `obtain … := lemma a ?_ c` opened **no**
second goal (the next bullet reported "no goals"), so prove such a side condition as a `have`
first; `rw [Multiset.sum_eq_zero …]` rewrote the first sum in the goal rather than the intended
one; naming a section variable `C` shadows `Polynomial.C`; `linear_combination` is the tool for
`i * i = -1` computations, in the field and in the polynomial ring over it; `push_cast` does not
push a ring homomorphism through `Nat.cast` (`simp only [map_neg, map_mul, map_pow, map_natCast]`
first); a `rfl` equation `algebraMap R E = ψ` still has to be rewritten in both directions for
`rw` and then `ring` to see one atom; `letI` for an instance in a proof of a `Prop` is linted
(`let _ : Algebra R E := …`); and `(q : ℝ⟦X⟧)` and `algebraMap ℝ[X] ℝ⟦X⟧ q` are defeq but not
syntactically equal. Mathlib has `WfDvdMonoid.max_power_factor`,
`Irreducible.coprime_iff_not_dvd` (needs `[IsBezout R]`), `Polynomial.lifts_iff_coeff_lifts`
(surjectivity on coefficients lifts a whole polynomial), `Polynomial.compRingHom`,
`Polynomial.expand_eq_comp_X_pow` (a `rfl`), `Polynomial.comp_C_mul_X_coeff`,
`PowerSeries.coeff_coe_trunc_of_lt`, and `algebraMap ℝ[X] ℝ⸨X⸩`, which is definitionally
`(ofPowerSeries ℤ ℝ).comp coeToPowerSeries.ringHom`; but **`Mathlib/RingTheory/PowerSeries/Expand.lean`
does not import `Mathlib/Algebra/Polynomial/Expand.lean`**, so `Polynomial.expand` is not in
scope there. More in the same record (tenth part, `ms:hv-unramified`): **an error inside a
`have h : _ := term` aborts the rest of the tactic block**, so a term-level error can surface as
"unsolved goals" at the `by` with no error at the tactic that failed — read the *first* error;
`open Algebra` makes `id` ambiguous with `Algebra.id`; `Matrix.dotProduct` is root-namespace
`dotProduct` and `ᵀ` is scoped to `Matrix`; `Polynomial.coe_injective` takes the ring explicitly
and is stated for `toPowerSeries`; `IsIntegralClosure.isIntegral A L b` is about `b : B`, not
its image in `L` (compose with `.algebraMap`), and `IsIntegralClosure.isIntegral_iff` needs
`(A := B)`; a `refine` whose type variables are pinned only by a later argument reports
"typeclass instance problem is stuck" (name them); `AlgebraicClosure F` already carries
`Algebra K (AlgebraicClosure F)` and the tower when `F` is a `K`-algebra, and defining them
again gives a `SMul` diamond; `Basis.repr (∑ j, c j • b j) j = c j` needs
`simp [Finsupp.single_apply]`; a theorem added to a file whose section variables already carry
the same instances gets "Overlapping instance parameters". **Installing a non-canonical algebra
structure locally works**: `ℝ[x] → ℝ⟦x⟧`, `p ↦ p(x + a)` is not the canonical instance, and
`let _ : Algebra ℝ[X] ℝ⟦X⟧ := ψ.toAlgebra` inside a proof shadows it cleanly (together with
`Algebra ℝ[X] ℝ⸨X⸩`, `Algebra (RatFunc ℝ) ℝ⸨X⸩` by `IsFractionRing.lift`, and the two
`IsScalarTower`s) — but a theorem quoted inside that proof carries the *canonical* instance in
its type, so a `have` whose statement is written by hand gets the local one and the two do not
match; state such a `have` through maps that are unaffected (`algebraMap ℝ⟦X⟧ ℝ⸨X⸩` and a named
`ψ`). Mathlib has `IntermediateField.exists_algHom_of_splits_of_aeval`,
`IntermediateField.adjoin_root_eq_top`, `IntermediateField.adjoin_rootSet_isSplittingField`,
`Normal.of_isSplittingField`, `minpoly.algHom_eq`, `Polynomial.Splits.roots_map_of_injective`,
`minpoly.isIntegrallyClosed_eq_field_fractions'`, `Polynomial.scaleRoots_eval₂_mul`,
`Algebra.discr_localizationLocalization`, `Basis.localizationLocalization`,
`isIntegral_discr_mul_of_mem_traceDual`, `IsIntegralClosure.isLocalization_of_isSeparable`,
`Module.free_of_finite_type_torsion_free'`, `Matrix.exists_mulVec_eq_zero_iff`,
`PowerSeries.X_prime`, `PowerSeries.maximalIdeal_eq_span_X` and, crucially,
**`AlgHom.card_of_splits`**, which already takes "all minimal polynomials split in `L`" as its
hypothesis; it has **no** charpoly-of-multiplication formula for `AdjoinRoot` beyond the
generator (`Algebra.charpoly_leftMulMatrix`), no `trace_eq_sum_embeddings` without
`[IsAlgClosed E]`, no `discr_mem_differentIdeal` outside number fields, and no
`L ⊗_K K_v ≅ ∏_w L_w` — which, as the tenth part shows, the chain never needed. More in the
same record (eleventh part, `ms:hv-classgroup`): **an equality of ring homomorphisms into
`ℝ⸨X⸩` that mentions `algebraMap ℝ[X] ℝ⸨X⸩` makes `isDefEq` diverge** (a million heartbeats is
not enough), so state such facts pointwise (`∀ p, φ (algebraMap _ _ p) = algebraMap _ _ p`) and
get the polynomial consequence with `Polynomial.ext` + `coeff_map`, never `RingHom.ext`;
`Ideal.Quotient.field` is a `def`, activated with `attribute [local instance]` as Mathlib does,
and without it `RingHom.injective` fails for want of `IsSimpleRing`; nested integral closures
(`B[i] ⊆ L(i)` over `B ⊆ L`) exceed the default `synthInstance.maxHeartbeats`, the symptom being
a search for a nonsensical `SMul`, and the style linter wants the explanatory comment *after*
the `set_option … in` line; `set x := e with h` blocks a later `rw [← h']` whose motive mentions
`x`, so introduce such data opaquely with `obtain ⟨a, b, …⟩ : ∃ a b, … := ⟨…⟩`;
`Finset.prod_pow` is `∏ (f i)^n = (∏ f i)^n` (used forwards), and
`finprod_eq_prod_of_mulSupport_subset` leaves the summand unbeta-reduced;
`Ideal.comap_ne_bot_of_integral_mem` takes the integrality proof explicitly and
`Algebra.IsIntegral.isIntegral` needs `(R := …)`; `set_option … in` goes *before* a docstring;
`lia` is for `ℕ`/`ℤ` only, a discriminant argument over `ℝ` wants `linarith`; and **the book
cannot print `⧸` (U+29F8) even inside an `lstlisting`** (neither the mono font nor the
`latinmodern-math` fallback has it), so write `HasQuotient.Quotient A I`, which elaborates.
Mathlib has `FractionalIdeal.count` (the `v`-adic order of a fractional ideal, *not* in
`HeightOneSpectrum`) with `count_mul`/`count_zpow`/`count_inv`/`count_coe`/`finite_factors` and
`finprod_heightOneSpectrum_factorization'`, `Ideal.relNorm` with `relNorm_singleton`,
`relNorm_algebraMap` and `relNorm_eq_pow_of_isMaximal` (needing `PerfectField (FractionRing R)`),
`Ideal.inertiaDeg_eq_of_isMaximal`, `ClassGroup.mk0_surjective`, `ClassGroup.mk0_eq_mk0_iff`
(stated with integral ideals, so the whole argument can stay integral), `Algebra.intNorm` with
`Algebra.algebraMap_intNorm`, `Ideal.comap_ne_bot_of_integral_mem`,
`Associates.count_ne_zero_iff_dvd`, `Irreducible.natDegree_le_two` for `ℝ[X]`,
`exists_quadratic_eq_zero`, `X_pow_sub_C_irreducible_of_prime` (root namespace),
`PerfectField.ofCharZero`, `charZero_of_injective_algebraMap`,
`basisOfLinearIndependentOfCardEqFinrank` and `differentIdeal_ne_bot`; it has **no** narrow
class group, no notion of a real prime, no trace or norm formula for `F(i)`, no
`IsSumSq.map`/`inv`/`div`, no `Polynomial.exists_root_of_splits` (extract a root from
`Splits.roots_ne_zero`, which takes `natDegree ≠ 0`) and **no global `Algebra (RatFunc K) K⸨X⸩`
instance** although its own `LaurentSeries.lean` uses that `algebraMap` — build the map with
`IsFractionRing.lift`. `isUnit_of_mul_eq_one` is now `IsUnit.of_mul_eq_one`, and there is no
`even_zero` to `exact`. More in the same record (twelfth part, `ms:hv-main`): **elaboration
blows up on the size of the terms in the context, not on the tactic** — three timeouts, all
cured by making a term opaque or by naming an implicit: `charpoly_leftMulMatrix` needs
`(R := …) (S := …)` given (inferring them from `PowerBasis R S` is what diverges); a `have`
that quotes it still timed out inside a long proof and had to become its own theorem; and a
matrix `LinearMap.toMatrix b b (DistribSMul.toLinearMap ℝ[X] _ θ)` appearing in a later `have`
made two rewrites diverge until the endomorphism was introduced opaquely with
`obtain ⟨T, hT⟩ : ∃ T : … →ₗ[ℝ[X]] …, ∀ x, T x = θ • x := ⟨_, fun _ ↦ rfl⟩` (the same trick as
the eleventh part's `obtain ⟨a, b, …⟩`). All three appeared **only under `lake build`**, because
`lakefile.toml` sets `maxSynthPendingDepth = 3`. A `def` whose body fails to elaborate is
reported again at every use site as "Function expected at … but this term has type …" — fix the
definition, not the application. `conv_rhs => rw [← b.sum_repr x]` followed by a plain `simp` is
a no-op, since `Basis.sum_repr` is itself `@[simp]` (use `simp only`). With two `set_option … in`
stacked, the comment the style linter wants goes right after the `maxHeartbeats` one.
`induction hc with | @sq_add a s hs ih` is how the implicit tail of `IsSumSq.sq_add` gets a name.
`DistribMulAction.toLinearMap` is deprecated for `DistribSMul.toLinearMap`. Mathlib has
`Module.Basis.ofIsLocalizedModule` with `ofIsLocalizedModule_apply` and
`ofIsLocalizedModule_repr_apply` (a basis of a lattice is a basis of the ambient space),
`charpoly_leftMulMatrix` (root namespace), `LinearMap.charpoly_toMatrix`,
`Algebra.toMatrix_lmul_eq`, `AdjoinRoot.minpoly_root` and `Polynomial.map_injective`; it has
**no `Algebra (RatFunc K) K⸨X⸩` instance even with all of Mathlib imported**, although its own
`LaurentSeries.lean` defines `RatFunc.coeToLaurentSeries` as the coercion for one (hence
`RatFunc.toLaurentSeries` in `ToMathlib/`), and no "the coordinates in a basis orthonormal for a
bilinear form are the values of the form" outside inner product spaces. More in the same record
(thirteenth part, restating the assumption): `Complex.liftAux (i : A) (h : i * i = -1) :
ℂ →ₐ[ℝ] A` is the universal property of `ℂ` (`Mathlib/LinearAlgebra/Complex/Module.lean`;
`Complex.lift` is the equiv form) — but **an `Algebra ℂ` instance on a concrete type that
already has an `Algebra ℝ` one is a trap**, because `Algebra.complexToReal` (priority 900)
then displaces the `Algebra ℝ` instance the type had (`Subalgebra.algebra'` has priority 500)
and breaks every scalar tower through it; put the `ℂ`-structure on a *variable* instead, where
the `Algebra ℝ R` binder is a local instance and wins. `algebraMap` of a `RingHom.toAlgebra`
is not visible to `rfl` once the instance is named (the `Semiring` paths differ and the defeq
needs Mathlib definitions the module system does not expose):
`rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]` gets through.
`Algebra.FiniteType.trans` leaves the middle ring a metavariable, pass `(S := …)`;
`Algebra.FiniteType.of_restrictScalars_finiteType` takes its three rings explicitly;
`Module.Finite R A → Algebra.FiniteType R A` is an instance. Mathlib has `FunctionField` and
`FunctionField.ringOfIntegers` (`Mathlib/NumberTheory/FunctionField.lean`) and `CommRing.Pic`
(`Mathlib/RingTheory/PicardGroup.lean`, with `ClassGroup.equivPic`), but **no genus, no
Riemann–Roch, no Jacobian and no Picard group of a scheme**, which is why Hanselka's
Theorem 4.1 cannot be proved and is the package's `sorry`. More in
`records/20260919_091713` (chapter 6): **an implicit matrix argument that only the `by simp`
side goals would determine stays a metavariable**, so
`defect_eq_offDiagEnergy hout hB hrep (by simp) (by simp)` fails with
"function expected `(?Uᵀ * diagonal z * ?U) i`" and a cascade of "simp made no progress" — pass
`(U := 1)`; `rw [← Matrix.diag_apply]` fails because the pattern `?A ?i ?i` is a metavariable
(use `congrFun` on the function-level equation and let defeq turn `M.diag i` into `M i i`);
`rw [h]` rewrites *every* occurrence of the instantiated pattern, so in
`U * (Uᵀ * A * U) * Uᵀ = A` a `rw [hU' : U * Uᵀ = 1]` fires on both copies at once; one
`Matrix.mul_assoc` too many in a `rw` chain is an *error*, since `rw` closes a goal that has
become `rfl` and the next rewrite then has nothing to match; `simp` turns `C (p ^ 2)` into
`C p ^ 2` (`map_pow`) and the `coeff` lemmas stop applying, so state coefficient lemmas of
`X ^ 2 - C w` for a generic `w`; `Polynomial.coeff_X_pow` produces `if n = k`, but after
`coeff_sub` the goal shows `if k + 3 = 2`, so `if_neg (by lia : ¬(2 = k + 3))` fails where
`¬(k + 3 = 2)` works; `norm_num` normalises `((0 : ℝ) + 1) / (0 + 2)` to `1 / 2`, not `2⁻¹`;
`simp` on `(1ᵀ * diagonal z * 1) i j = 0` expands the products into sums and leaves
`z i = 0 ∨ 1 i j = 0` (rewrite `transpose_one, Matrix.one_mul, Matrix.mul_one,
diagonal_apply_ne` instead); and `field_simp` only clears `(a i)⁻¹` when `a i ≠ 0` is a
hypothesis *in the context*, so `have hai := ha i` first. `Matrix.mul_eq_one_comm` does not
exist at this version: it is the root-namespace `mul_eq_one_comm` for
`IsDedekindFiniteMonoid`, whose instance for matrices over a commutative semiring is in
`Mathlib/LinearAlgebra/Matrix/SemiringInverse.lean` (not `NonsingularInverse.lean`, which the
`ToMathlib` trace module used to import for it). Mathlib has `Matrix.charpoly_fin_two`,
`Matrix.trace_fin_two_of`, `Matrix.det_fin_two_of`, `Polynomial.natDegree_linear_le`,
`Polynomial.leadingCoeff_linear`, `Polynomial.leadingCoeff_prod`, `Finset.sum_le_card_nsmul`,
`Finset.add_sum_erase`, `inv_anti₀`, `Finset.expect_add_distrib`/`expect_sub_distrib`; it has
**nothing about `Matrix.IsSymm` under conjugation** (now
`ToMathlib/LinearAlgebra/Matrix/Symmetric.lean`). More in `records/20260919_154912`
(chapter 7): the Finset-comprehension notation `#{i | p i}` is scoped to `Finset`, so a file
that does not `open Finset` needs `open Finset in` before the declaration, and a `def` using it
over `ℝ` needs `noncomputable` (`Real.decidableEq` is); `{i | p i}` in a position whose
expected type is not propagated — inside `#(… ∩ …)`, say — elaborates as a **`Set`**, so
introduce the finsets through a `∀ I J : Finset _` helper; `Multiset.count_map` produces
`filter (fun a ↦ b = f a)`, with the equation reversed, so finish with `simp only [eq_comm]`
and `rfl`; `Finset.card_le_univ` already gives `Fintype.card α`, with no `card_univ` step;
`rw [Prod.ext_iff] at h` leaves `(u, v).1` unreduced, so a later `rw [h.1]` finds nothing —
use `congrArg Prod.fst h`, whose type reduces; `simpa using hρ h01` does **not** reduce
`(⟨0, _⟩ : Fin n) = ⟨1, _⟩` to `False` (apply `congrArg Fin.val` first); and a lemma stated
about `sortedRoots n (…)` does not `rw` inside `rootMap` (a plain `def`) — quote it as a
`have` with the `rootMap` spelling, which typechecks by unfolding. Mathlib has
`Finset.card_le_one`, `Finset.card_union_add_card_inter`, `Fintype.linearIndependent_iff`,
`finrank_span_eq_card` (root namespace, indexed by a `Fintype`), `Submodule.mem_span_insert`,
`Submodule.mem_span_pair`, `Submodule.mem_span_singleton`, `Matrix.range_cons_cons_empty`,
`Ioi_mem_nhds`, `Fintype.balance_add`/`balance_sub`/`sum_balance` and `Tuple.monotone_sort`;
it has no "two finsets of a fintype overlap unless they are small" (now
`ToMathlib/Data/Fintype/Card.lean`). More in `records/20260921_003521` (chapter 8): **`π` is
`Real.pi` notation, so it is not a legal identifier in a file that `open`s `Real`** (the error
is `unexpected token 'π'; expected identifier`, which does not mention the `open`) — and **`λ`
is never a legal identifier**, being `fun`, so the paper's convex weights `λ, 1-λ` are `a, b`
with `a + b = 1`; `HasDerivAt.scomp_of_eq` takes the point `x` explicitly *before* the two
derivative hypotheses; `ContinuousAt.comp` unifies `g ∘ f` from its first argument, so for a
goal `ContinuousAt (fun c ↦ entropy (F c)) 0` it picks the wrong split (`refine
ContinuousAt.comp ?_ hf`, or rewrite the goal to `entropy ∘ F`, fixes it); `rw [hα]` with
`hα : α = fun i ↦ …` rewrites `α` *everywhere*, including inside the intended right-hand side
(state the target as a `have` and finish with `HasDerivAt.congr_of_eventuallyEq`);
`Tendsto.congr'`/`rw` against a `𝓝 ((fun c ↦ e c) 0)` needs the value stated beta-reduced;
`inv_pow` is `(a⁻¹)^n = (a^n)⁻¹`, used *forwards* to turn `(√a)⁻¹ ^ 2` into `a⁻¹`;
`div_inv_eq_mul` is `a / b⁻¹ = a * b`; `Set.left_mem_Ici` does not exist (`Set.mem_Ici.2 le_rfl`);
`congr 1` closes `(b * c⁻¹) • v = (b / c) • v` by itself, since `/` is `* ⁻¹`, so a following
`field_simp` errors with "no goals". Mathlib has `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`
(a polynomial of degree `< #ι` vanishing at `ι` distinct points is zero),
`antitoneOn_of_deriv_nonpos`, `tendsto_finsetSum` (the `ContinuousAt`-friendly form of
`continuous_finsetSum`), `Real.tendsto_sqrt_atTop`, `Real.log_sqrt`, `Real.sqrt_div`,
`Real.sqrt_inv`, `Real.exp_eq_one_iff`, `ContinuousAt.log` and — the one a first grep missed —
**`smul_right_injective M hc : Function.Injective ((c • ·) : M → M)`** for a module with no zero
smul divisors, so do *not* restate it (grep the use sites, not the file it "should" be in; its
own file only shows the torsor version `smul_right_injective'`). Its shape is
`Function.Injective ((fun x ↦ c • x) ∘ ρ)`, defeq to but not syntactically
`Function.Injective (c • ρ)`, so a call that later gets `rw`n needs the implicit pinned
(`(α := Real.sqrt a • α)`) — that pinning is gone since the code review of the same session,
which put the pointwise form in `ToMathlib/Algebra/Module/Torsion/Free.lean` as
`Function.Injective.const_smul` (`hρ.const_smul hc : Function.Injective (c • ρ)`); use it and do
not go back to the composition. `positivity`, which cannot use a `≠ 0` hypothesis, *does* read
`0 < atom` out of the local context — it is how `(√(𝒩 α))⁻¹ ≠ 0` is proved — so a
`have hA := entropyPower_pos …` that no later line mentions is not dead and deleting it breaks
the `by positivity` below it. `Polynomial/SmoothRoots.lean` has **no `k = 0` version** — its
hypothesis is `ContDiffAt ℝ k` with `k ≠ 0` — so continuity of the ordered roots at a point
where the family is merely continuous is not available; design the argument so that it is never
needed. **A fourth silent failure mode of the book:** `\lean{}` is
`\path`, so using it inside `\[ … \]` breaks the math environment (`! Extra \endgroup`) and
every math character is then typeset in the *text* font, which the log reports as
`Missing character: There is no 𝛼 (U+1D6FC) in font "Latin Modern Roman"` — the
missing-character messages are the symptom, and the cause is a few lines earlier in the log.

Git: the working branch is `master`. **Never create commits**; the user makes every commit
themselves. Leave changes in the working tree and describe them in the session record.

## Repository layout: one main library, three subprojects, and `ToMathlib/`

```
ToMathlib.lean, ToMathlib/                 general lemmas destined for Mathlib (imports Mathlib only)
FiniteFreeCurves.lean, FiniteFreeCurves/   the paper itself (Sections 2–8)
Walsh/                                     Walsh's theorem: ⊞_n preserves real-rootedness (proved)
Fujie/                                     Fujie's atom theorem: multiplicities of repeated output roots
HeltonVinnikov/                            Helton–Vinnikov theorem (Lax conjecture in three variables)
papers/                                    the book
records/                                   session summaries
```

The three external theorems the paper relies on are not in Mathlib and have substantial proofs.
By the user's decision each is a **separate subproject**: its own top-level directory (a sibling of
`FiniteFreeCurves/`, not inside it), its own Lean library, and its own chapter in the book. Each is
to be *proved eventually*, not assumed permanently, but until then the main library may take it as
an assumption. The rules:

- **One named statement per subproject**, in one file (`Walsh/Statement.lean`,
  `Fujie/Statement.lean`, `HeltonVinnikov/Statement.lean`), stubbed with a documented `sorry`
  until proved (`sorry -- the Fujie subproject; see the book, the chapter on Fujie's theorem`).
  Walsh's is **proved** (session `records/20260914_055709`, no `sorry`); Fujie's is **proved**
  (session `records/20260914_150828`, no `sorry`); Helton–Vinnikov's is **proved**
  (`records/20260917_160239`) from an *internal* assumption, `HeltonVinnikov.hanselka`, which is
  itself **proved** since `records/20260917_180012` from a smaller one,
  `HeltonVinnikov.classGroup_exists_pow_eq` in `HeltonVinnikov/Hanselka.lean` (Hanselka's
  Theorem 4.1: the class group of a Dedekind domain finitely generated over an algebraically
  closed field of characteristic zero is divisible), the package's only `sorry`. A subproject
  may hold such an internal documented stub for a planned milestone; what the rule forbids is a second
  copy of the *interface* statement, and `heltonVinnikov` is still stated exactly once.
  Exactly one file of `FiniteFreeCurves/` imports it and restates it in the forms the rest
  of the library uses; everything else consumes
  the restatements. Both consumer files exist since `records/20260915_053916`:
  `Convolution/RealRooted.lean` (Walsh; root-vector forms `realRooted_rootPoly_conv`,
  `rootPoly_sortedRoots_conv`, `exists_rootPoly_conv`) and `Convolution/Atoms.lean` (Fujie;
  `SimpleRooted.conv_of_left/right`, and since `records/20260919_154912` also
  `exists_collision_blocks_of_not_nodup`). `Atoms.lean` restates neither `RealRooted.conv` nor
  `exists_atom_of_two_le_rootMultiplicity_conv`: both are already in main-library vocabulary, so
  a restatement would be a verbatim copy, and downstream modules apply them directly, seeing them
  through the `public import` (`records/20260915_145524`). What it does add for the atom theorem
  is the passage to *root vectors*, `exists_collision_blocks_of_not_nodup`, where a multiplicity
  becomes the size of a block of coordinates (`rootMultiplicity_rootPoly`) — that is real work,
  not a copy, and it keeps only `m + k ≥ n + 2` without hiding the exact multiplicity, which
  every consumer still reaches through the atom theorem itself. The mechanical invariant is on
  imports, not on the name: no module of `FiniteFreeCurves/` other than the consumer file
  imports a subproject's `Statement.lean`. No ad-hoc `axiom`s anywhere; no second copy of the
  statement.
  Finishing a subproject must discharge the assumption without touching consumers. The interface
  declarations live in namespace `FiniteFree`; a subproject's internal lemmas live in its own
  namespace (`Walsh`, `Fujie`, `HeltonVinnikov`).
- **Every session that touches the consumers leaves the statement unchanged** unless the change is
  recorded in the session summary and mirrored in the book in the same session.
- **Import direction.** The statements are phrased in terms of the main library's foundational
  definitions (`RealRooted`, `SimpleRooted`, `⊞[n]`, `IsMonicTernaryForm`, `Represents`), so a
  subproject may
  import the foundational modules of `FiniteFreeCurves/` it needs (`Polynomial/…`,
  `Convolution/Def`), and downstream modules of `FiniteFreeCurves/` import the subproject's
  statement module. Keep the module import graph acyclic; put a definition in the lowest layer
  that needs it rather than duplicating it. Subprojects may import each other's `Statement.lean`
  in one direction only: `Fujie/` imports `Walsh.Statement` (its pencil argument needs Walsh's
  theorem).
- **Lake wiring.** All five libraries are declared (`[[lean_lib]]` entries, root modules
  `Walsh.lean` / `Fujie.lean` / `ToMathlib.lean` / `HeltonVinnikov.lean`, all in
  `defaultTargets`); `HeltonVinnikov` since `records/20260917_145632`, which wrote
  `HeltonVinnikov/Statement.lean` (the documented `sorry`, the only one in the package). The
  statement's hypothesis `IsMonicTernaryForm` and its conclusion `Represents` both live in the
  main library's `Curve/TernaryForm.lean`. That was the only module of `FiniteFreeCurves/` the
  subproject imported while it was a stub; since `records/20260917_180012` it also imports
  `Polynomial/RealRooted.lean` (in `Bivariate.lean`) and `Polynomial/RootVector.lean` (in
  `Degree.lean`), both foundational modules the import rule allows.
  The conclusion names `Represents` rather than unfolding it: the consumers state their
  side of the interface with that predicate, so unfolding it here would be the forbidden second
  copy of the statement.
- **Where the book describes them.** Chapter 1, §1.2.4 (the layout and the two rules above),
  the assumption boxes in the chapters "Walsh's theorem", "Fujie's atom theorem", and "The
  Helton–Vinnikov theorem" (Part VI, one chapter per subproject, same three-section shape:
  theorem / interface / proof strategies), and the file tables in Appendix A.1.3. The main
  library's single importer of each statement is `Convolution/RealRooted.lean`
  (Walsh, done), `Convolution/Atoms.lean` (Fujie, done) and `Curve/Defect.lean`
  (Helton–Vinnikov, done in `records/20260919_091713`: the restatement is `exists_symm_pencil`
  in terms of `Represents`, and `#print axioms` separates what rests on the assumption —
  the declarations asserting a pencil *exists* — from everything that takes a representation
  as a hypothesis, which is unconditional).

What is planned to be proved where (from the book):

- **Walsh** (`Walsh/`): **done.** `FiniteFree.RealRooted.conv {p q : ℝ[X]} (hp : RealRooted p)
  (hq : RealRooted q) (hpn : p.natDegree = n) (hqn : q.natDegree = n) : RealRooted (p ⊞[n] q)`
  (no `Monic` hypotheses; the book's planned statement had them). Proved via Laguerre's theorem
  for half-planes (`Walsh/Laguerre.lean`), a polarization pairing `pair n g P` and the
  Grace–Walsh–Szegő theorem for open half-planes (`Walsh/Polarization.lean`), and the coincidence
  theorem for `⊞[n]` (`Walsh/Coincidence.lean`); no permutation formula and no
  `MvPolynomial`. Internal lemmas are in namespace `Walsh`. `Walsh/Easy.lean` (easy cases) was
  postponed by the user's decision. Consumer file `Convolution/RealRooted.lean` is written
  (derived from `RealRooted.conv`, not from the internal `Walsh.realRooted_rootPoly_conv`);
  hyperbolicity of `h_w` (book §5.1.3) is to be derived from it in `Curve/Form.lean`.
- **Fujie** (`Fujie/`): **done.** Part (ii), `FiniteFree.exists_atom_of_two_le_rootMultiplicity_conv
  {p q : ℝ[X]} (hp : RealRooted p) (hq : RealRooted q) (hpn : p.natDegree = n)
  (hqn : q.natDegree = n) {c : ℝ} (hc : 2 ≤ (p ⊞[n] q).rootMultiplicity c) : ∃ a b, a + b = c ∧
  p.IsRoot a ∧ q.IsRoot b ∧ p.rootMultiplicity a + q.rootMultiplicity b = n + (p ⊞[n] q).rootMultiplicity c`
  (no `Monic` hypotheses; the book's planned statement had them). Part (i),
  `FiniteFree.rootMultiplicity_conv_add`, is proved in the **main library**
  (`Convolution/Multiplicity.lean`) directly from the coefficient formula (trailing degrees after
  translation), not via Theorem 6.1. The proof of (ii) follows Fujie's paper (arXiv 2505.15575,
  Appendix A) with Laguerre's inequality `F F'' ≤ F'²` (`Fujie/Laguerre.lean`) replacing his
  continuity-of-roots facts: induction on `n` (multiplicity ≥ 3 via `derivative_conv`,
  `Fujie/Derivative.lean`), and for multiplicity exactly 2 a descent on the number of distinct
  roots of `p` (`Fujie/Pencil.lean`, `Fujie/Descent.lean`, `Fujie/DoubleRoot.lean`; the span
  lemma of `Fujie/Span.lean` is Fujie's Lemma A.1 via Mathlib's `Lagrange.interpolate`).
  `Fujie/Easy.lean` (easy cases) was postponed by the user's decision. Consumer file
  `Convolution/Atoms.lean` is written: "simple ⊞ real-rooted is simple" and the collision form.
- **Chapter 5 layout** (`Curve/`, done in `records/20260917_145632`): `TernaryForm.lean`
  (`IsMonicTernaryForm`, `HyperbolicFamily`, `SplitsIntoLines n h` — the last moved down from
  the book's planned `Curve/Defect.lean`, defined with `rootPoly (y • γ + t • z)`; this is the
  layer `HeltonVinnikov/` imports, no convolution), `Form.lean` (`curvePoly α β u v y t :=
  rootPoly (y • α + t • u) ⊞[n] rootPoly (y • β + t • v)`, fibers, `curvePoly_smul` via
  `scaleRoots` for every `c`, `isMonicTernaryForm_curvePoly` through
  `Multiset.prod_X_sub_C_coeff`/`Finset.esymm_map_val`, `hyperbolicFamily_curvePoly` from
  Walsh, `curve` as a subset of `Projectivization ℝ (Fin 3 → ℝ)` tested on `P.rep`), `Pencil.lean`
  (`hyperbolicFamily_of_represents`, `hasDerivAt_sortedRoots_charpoly_add_smul` with hypotheses
  `Uᵀ * U = 1`, `Uᵀ * A * U = diagonal γ`, `StrictMono γ` and *no* symmetry hypotheses,
  `sum_sq_sortedRoots_charpoly`, `offDiagEnergy U B`). `Represents A B h := ∀ y t,
  (y • A + t • B).charpoly = h y t` is in `TernaryForm.lean` with the four lemmas that only
  unfold it, because it is the Helton–Vinnikov *conclusion* as well as the curve chapters'
  hypothesis; only what needs the spectral theorem is in `Pencil.lean`. Matrix facts about
  Mathlib's objects only are in `ToMathlib/` (`LinearAlgebra/Matrix/Charpoly/{Basic,Coeff}.lean`,
  `LinearAlgebra/Matrix/Trace.lean` — including `Matrix.IsSymm.trace_mul_self` and
  `Matrix.sum_sq_apply_conj` —, `Analysis/Matrix/Charpoly.lean`
  (`Matrix.contDiff_coeff_charpoly_add_smul`), `LinearAlgebra/Matrix/Polynomial.lean`,
  `Analysis/Matrix/Spectrum.lean`, the last with the
  ordered orthogonal diagonalisation
  `Matrix.IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone` via `Tuple.sort`, which gives
  only `Monotone γ` — the `StrictMono γ` of the velocity theorem is the extra assumption that the
  eigenvalues are distinct).
- **Chapter 6 layout** (`Curve/`, done in `records/20260919_091713`): `Defect.lean` (Theorem 1.1
  and paper Example 3.1; **the single module of `FiniteFreeCurves/` that imports
  `HeltonVinnikov.Statement`**) and `Stam.lean` (Corollary 3.2). Nothing in the chapter carries
  a hypothesis on `n` (for `n ≤ 1` the defect is `0`, `h_w` already splits, and `invFisher` is
  `0` because `4/(n(n-1)²)` is `4/0 = 0`) and `defect_eq_offDiagEnergy` does not assume
  `A.IsSymm` (`hU` and `hdiag` force it, `Matrix.isSymm_of_transpose_mul_mul_eq_diagonal` in
  `ToMathlib/LinearAlgebra/Matrix/Symmetric.lean`). Two routes are shorter than the paper's:
  the `t²`-coefficient of eq. (31) is extracted as the **second difference**
  `f(1) + f(-1) - 2f(0) = 2c₂` at `t = 0, ±1`, so neither side has to be seen as a
  `Polynomial` in `t`; and "split ⟹ defect `0`" goes through
  `represents_diagonal_of_splitsIntoLines` (`TernaryForm.lean`, strengthened with
  `Monotone γ` for this) and the identity with `U = 1`, instead of the paper's
  "`γ + tz` is still increasing for small `t`, so `Jw = z`", which would need an ε-argument.
  `TernaryForm.lean` also gained `IsProductOfLinearForms` and
  `splitsIntoLines_iff_isProductOfLinearForms`, which is what makes "Paper Theorem 1.1" an
  honest docstring for the statements about `SplitsIntoLines`: the paper's conclusion is the
  unnormalised product of linear forms. **`#print axioms` is the right tool for saying how much
  of the chapter rests on the assumption**: everything taking a representation as a hypothesis
  is unconditional, and only `exists_symm_pencil`, `exists_represents_and_eigenbasis`,
  `defect_nonneg`, `defect_eq_zero_iff` and the four mathematical declarations of `Stam.lean`
  (`sum_sq_jacobian_le`, `weighted_score_contraction`, `invFisher_le_invFisher_rootMap`, `stam`
  — its two arithmetic lemmas `inv_add_inv_le_iff`/`inv_add_inv_eq_iff` are unconditional)
  reach `sorryAx`. Paper
  Example 3.1 is two named theorems (`curvePoly_quadratic`, `represents_quadratic`), not the
  planned anonymous `example`s — the paper numbers eqs. (35) and (36), and the second is proved
  from the first — and it is sorry-free, which retires the book's reason for wanting an
  unconditional degree-two case of Helton–Vinnikov.
- **Chapter 7 layout** (`Curve/`, done in `records/20260919_154912`): `Collision.lean`
  (Lemma 3.3, `collision_param_unique` and its affine-chart form `collision_time_unique`),
  `Rigidity.lean` (Lemma 3.4, `exists_common_collapse`, and `variance_velocity_add`),
  `Split.lean` (`splitLocus`, eq. (46) as `curvePoly_smul_one_add_smul_balance`, Theorem 1.2 as
  `splitsIntoLines_curvePoly_iff`, `finrank_splitLocus`) and `SingularDirection.lean`
  (Corollary 1.3 as `sum_sq_jacobian_eq_iff`, with `jacobian_balance`,
  `sum_sq_jacobian_balance` and `splitLocus_inf_separatelyCentered`). **The whole chapter is
  unconditional except `sum_sq_jacobian_eq_iff`**, which is the only declaration reaching
  `sorryAx` — so the split classification, which the book had listed as needing only Fujie,
  really does rest on nothing. No statement carries a hypothesis on `n` except
  `finrank_splitLocus`, which genuinely needs `2 ≤ n`. Three planned hypotheses were dropped as
  unnecessary: `(y, t) ≠ 0` in Lemma 3.3 (the conclusion `y₁t₂ = y₂t₁` is true at the origin),
  `hγ` in Lemma 3.4 (the trajectory at `t = 0` plus Fujie give it) and `hβ` in
  `finrank_splitLocus` (one nonzero `α°` suffices). Two routes are shorter than the paper's:
  paper eq. (42), the shear reducing to the separately centered space, is **not formalized at
  all** — both branches of the classification produce the two translation speeds directly, so
  nothing needs recentering — and the paper's one use of Theorem 1.1 is replaced by
  `variance_velocity_add`, the `t²`-coefficient of variance additivity along the trajectory,
  again as a second difference at `t = 0, ±1`. Lemma 3.4 and everything below it are phrased in
  **convolution vocabulary** (`rootPoly (α + t • u) ⊞[n] rootPoly (β + t • v) = rootPoly
  (γ + t • z)`), not with `curvePoly`, through the new `curvePoly_one`; the trajectory
  hypothesis is the polynomial form of the paper's "as unordered root multisets", which is
  equivalent for monic real-rooted polynomials of the same degree.
- **Chapter 8 layout** (`Equality/`, done in `records/20260921_003521`): seven modules, one more
  than the book planned. `Hermite.lean` is the vocabulary — `IsHermiteRoots α τ :=
  ∃ m, rootPoly α = taylor m (heatPoly n τ)` with its calculus (the explicit form
  `isHermiteRoots_iff_exists`, the radial score `IsHermiteRoots.score_eq_smul` and its converse
  `isHermiteRoots_of_score_eq_smul`, `.pos`, the four statistics, dilation
  `isHermiteRoots_smul_iff`, convolution `isHermiteRoots_rootMap`, heat flow
  `isHermiteRoots_heatFlow` and its **cancellation** `IsHermiteRoots.of_heatFlow`) —, then
  `WeightedScore.lean` (Proposition 4.1 as `weighted_score_eq_iff`), `Stam.lean`
  (`stam_eq_iff`), `WeightedFisher.lean` (eq. (53), Corollary 4.2), `DeBruijn.lean` (eq. (55)),
  `EntropyConcavity.lean` (eq. (56), Theorem 4.3) and `EntropyPower.lean` (Theorem 4.4, and
  Theorem 1.5 as the equivalence `invFisher_eq_iff_entropyPower_eq`, not as a conjunction of the
  two `iff`s already proved). **`Equality/Hermite.lean`, `Equality/DeBruijn.lean` and ten of the
  fourteen declarations of `EntropyConcavity.lean` are unconditional**; every inequality and every
  equality case reaches `sorryAx`, through `sum_sq_jacobian_eq_iff`/`sum_sq_jacobian_le`.
  Four deviations from the book's plan, all mirrored in it: `IsHermiteRoots` got its own module;
  **`λ` is not a legal Lean identifier** (it is `fun`), so the paper's `λ`, `1-λ` are `a`, `b`
  with `a + b = 1`, Mathlib's convex-combination idiom, which the book's listings had wrong;
  **Theorem 4.3 is proved along the heat flow, not along the book's `√t` interpolation** —
  substituting `t = 1/(1+σ)` and factoring `√t` out makes the three `log √t` cancel (the weights
  sum to 1) and leaves `G σ = χ[L_σ ρ] - a χ[L_σ α] - b χ[L_σ β]` on `[0,∞)`, with no square
  root of the variable anywhere, so the endpoint non-differentiability of `Real.sqrt` never
  arises and `Polynomial/SmoothRoots.lean`'s `k ≠ 0` (there is no `ContinuousAt`-only version)
  is never a problem; the limit `G σ → 0` is `G σ = g(σ^{-1/2})` with `g` continuous at `0`,
  which works because `Ω(0, ȟ) = ȟ` is *simple*; and **the equality case needs no limit
  `t ↑ 1`**, since `G ≡ 0` gives `G' σ = 0` at every `σ > 0` and the heat operator is invertible.
  de Bruijn is stated in heat time `σ`, not the paper's `t = (n-1)σ` (the `t`-form is a
  chain-rule corollary nothing uses). `entropy_concave` carries no hypothesis on `n`
  (`entropy_of_le_one`); `entropyPower_add_le` genuinely needs `2 ≤ n`, since in degree `n ≤ 1`
  every entropy power is `1`.
- **Chapter 4 layout** (`Score/`, done): `Def.lean` (score, log-derivative form, radial pairing),
  `Information.lean` (`fisherInfo`, `invFisher`, `gapDisc`, `entropy`, `entropyPower`, scaling;
  entropy and gap product use the ordered-pairs sum `∑ i, ∑ j ∈ univ.erase i`), `Hermite.lean`
  (`heatOp`, `heatPoly`, Hermite equation and its uniqueness, `heatPoly_one`, `conv_heatPoly`,
  semigroup law, `scaleRoots_heatPoly`; over any `[Field K] [CharZero K]`),
  `HermiteRoots.lean` (simple real roots for `τ > 0`, mean, variance, radial score, Fisher
  information; over `ℝ`), `RootMap.lean` (`rootMap`, `jacobian := fderiv …`, `hasFDerivAt_rootMap`,
  swap and permutation covariance), `Transport.lean` (`heatFlow`, `hasDerivAt_heatFlow` and, since
  `records/20260921_003521`, its arbitrary-time form `hasDerivAt_heatFlow_of_simpleRooted` with
  the flow property `heatFlow_heatFlow` and the smoothing property
  `simpleRooted_heatOp_rootPoly`, `separatelyCentered`, `jacobian_score`). The smooth-roots theorem lives in
  `Polynomial/SmoothRoots.lean`. `RootMap.lean` consumes Walsh through `Convolution/RealRooted`
  and Fujie through `Convolution/Atoms`; no `Score/` module imports a `Statement.lean`.
- **Helton–Vinnikov** (`HeltonVinnikov/`): **`heltonVinnikov` is proved**
  (`records/20260917_160239`), from Hanselka's theorem, which is the one remaining assumption.
  The interface is unchanged: hypotheses `IsMonicTernaryForm n h` on a family
  `h : ℝ → ℝ → ℝ[X]` (fields `monic`, `natDegree`, and `homogeneous : ∀ m, ∃ P :
  MvPolynomial (Fin 2) ℝ, P.IsHomogeneous (n - m) ∧ ∀ y t, (h y t).coeff m = eval ![y, t] P`,
  indexed by the coefficient index for every `m`, not the book's first draft `∀ k ≤ n`) and
  `∀ y t, RealRooted (h y t)`, conclusion
  `∃ A B, A.IsSymm ∧ B.IsSymm ∧ Represents A B h`. Theorem 1.2 does *not* need it; Theorem 1.1
  and Corollary 1.3 do.
  Hanselka's paper (arXiv:1610.06634) was read in full in `records/20260917_160239` and the
  book's chapter 14 §3 now describes the actual proof. **The one deep input is the divisibility
  of the class group of a smooth affine curve over ℂ** (his Theorem 4.1 — surjectivity of
  multiplication by `n` on the Jacobian), which Mathlib cannot support at all (no Jacobians, no
  Riemann–Roch, no Abel–Jacobi); his Corollary 3.5 needs Newton–Puiseux, also absent. So the
  subproject is a milestone chain and the top of it is done:
  `Bivariate.lean` (`RealRootedFamily (f : ℝ[X][X])`, closure lemmas, and the easy direction
  `realRootedFamily_charpoly`), `Hanselka.lean` (`hanselka {n} {f : ℝ[X][X]} (hf : f.Monic)
  (hn : f.natDegree = n) (hr : RealRootedFamily f) : ∃ M : Matrix (Fin n) (Fin n) ℝ[X],
  M.IsSymm ∧ M.charpoly = f`, proved from `classGroup_exists_pow_eq`, which is **the only
  `sorry`**;
  the file sits at the *top* of the subproject's import graph since `ms:hv-main`), `Degree.lean` (Hanselka §6: for real
  symmetric `S`, `∑ᵢⱼ Sᵢⱼ² = charpoly.coeff (n-1)² - 2·charpoly.coeff (n-2)` for `2 ≤ n`, whence
  `natDegree_le_one_of_isSymm`; the Frobenius-norm route
  replaces Hanselka's valuation argument, and the eigenvalue route through
  `Matrix.IsHermitian.eigenvalues` is what avoids importing `Curve/Pencil.lean`),
  `Reduction.lean` (`exists_bivariate`, dehomogenise at `t = 1`; `represents_of_forall_charpoly`,
  rehomogenise by scaling, with `(1,0)` reached by a density argument in `t`), `Statement.lean`
  (the proof). "Linear entries, therefore a pencil" is **not** in `Degree.lean`: it is
  `Matrix.exists_isSymm_map_C_add_X_smul` in `ToMathlib/LinearAlgebra/Matrix/Polynomial.lean`,
  over any `CommRing` and any index type, moved there by the code review of
  `records/20260917_160239`. The two theorems that did stay in `Degree.lean` state only Mathlib
  facts but *prove* them through `FiniteFree.rootPoly`, which is project vocabulary, so moving
  them would mean reproving them through `Multiset.prod_X_sub_C_coeff`. `Unramified.lean` is done
  and holds both `ms:hv-laurentsplit` and `ms:hv-unramified` (see below); `ClassGroup.lean` is
  done from one hypothesis (`ms:hv-classgroup`, see below); `Main.lean` is the assembly
  (`ms:hv-main`, see below) and closes the chain. **`Irreducible.lean` (`ms:hv-irreducible`) is done**
  (`records/20260917_180012`): `hanselka_of_irreducible` takes the irreducible case as an
  explicit hypothesis `H` (so it carries no `sorry` of its own; `ms:hv-main` closes `hanselka`
  by supplying `H`), proved by strong induction on the degree with Mathlib's
  `Polynomial.Monic.irreducible_iff_natDegree` (a reducible monic polynomial is a product of
  two monic factors of positive degree — do not restate it) and
  `Matrix.exists_isSymm_charpoly_eq_mul` (block sum reindexed along `finSumFinEquiv`, over any
  commutative ring, in `ToMathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean` with
  `exists_isSymm_charpoly_eq_one`). Gauss's lemma is *not* part of the reduction;
  `hanselka_of_irreducible_ratFunc` is the corollary whose hypothesis is irreducibility over
  `RatFunc ℝ`, the form Hanselka's field `L` needs (`IsIntegrallyClosed ℝ[X]` comes from
  `Mathlib.Algebra.GCDMonoid.IntegrallyClosed`, not from `GaussLemma.lean`'s own imports). **`Sylvester.lean` (`ms:hv-sylvester`) is done** (`records/20260917_180012`, follow-up):
  Hanselka's Corollary 3.1 in project vocabulary, `realRooted_iff_traceForm_nonneg` (at the
  real point) and `realRootedFamily_iff_eval_trace_nonneg` (for `ℝ[x]` at every real `a`, via
  base change of the trace `AdjoinRoot.map_trace_mk`). Sylvester's theorem itself is in
  `ToMathlib/RingTheory/Trace/Signature.lean` over `ℝ` (`AdjoinRoot.sigPos_traceForm`,
  `sigNeg_traceForm`: the positive/negative index of the trace form of `ℝ[X]/(f)` is the number
  of distinct complex roots with `0 ≤ Im`/`0 < Im`; hence signature = distinct real roots,
  rank = distinct complex roots, PSD ↔ `f.Splits`, PosDef ↔ split and squarefree), proved by
  bounding subspaces with Mathlib's `sigPos_add_finrank_le_of_nonpos`/`le_sigPos_of_posDef`
  (no orthogonal basis), from a trace formula for `AdjoinRoot` in
  `ToMathlib/RingTheory/Trace/Basic.lean` (`trace_mk_eq_sum_roots`, CRT + nilpotents; Mathlib
  has only the generator's trace) and real interpolation in
  `ToMathlib/Analysis/Complex/Polynomial/Basic.lean`. Hanselka's general ordered-field /
  real-spectrum form is *not* formalized (Mathlib has no real closure, no `Sper`).
  **`Codifferent.lean` (`ms:hv-codifferent`) is done** (`records/20260917_180012`, third part):
  Hanselka's §2 in his §5 setting — `CurveField f` (`L = ℝ(x)[t]/(f)`, an `abbrev` for
  `AdjoinRoot` under `[Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]`),
  `Normalization f` (`B = integralClosure ℝ[X] L`, with the AKLB instances: Dedekind, finite
  and torsion-free over `ℝ[X]`, fraction field `L`), `codifferent f` (`Δ = dual ℝ[X] (RatFunc ℝ) 1`,
  the inverse of `differentIdeal`), every fractional ideal of `B` free over `ℝ[X]` of rank
  `deg_t f` when nonzero, and for `c I² = Δ` the scaled trace form `scaledTraceForm h :
  I →ₗ[ℝ[X]] I →ₗ[ℝ[X]] ℝ[X]`, symmetric, `B`-self-adjoint and **bijective** (Bender's lemma,
  `bijective_scaledTraceForm`) — the input of Harder–Djoković. Bender's lemma is in
  `ToMathlib/` in Mathlib's generality (`LinearMap.BilinForm.bijective_dualSubmoduleToDual_comp_inclusion_iff`:
  a lattice is unimodular for a nondegenerate form iff it is its own dual;
  `FractionalIdeal.dualSubmodule_eq_self_iff`: for the scaled trace form on a fractional ideal
  of a Dedekind domain, iff `c I² = dual A K 1`). Hanselka's Lemma 2.3 is Mathlib's
  `not_dvd_differentIdeal_iff` and is not restated.
  **There is no `HeltonVinnikov/Easy.lean`**:
  the easy-cases milestone was dropped by the user's decision (`records/20260917_160239`,
  follow-up) — unlike `Walsh/Easy.lean` and `Fujie/Easy.lean` it is dropped, not postponed. Its
  split case is a fact about diagonal matrices, not about this theorem
  (`Matrix.charpoly_diagonal` against `SplitsIntoLines`), and belongs in the main library's
  `Curve/TernaryForm.lean` as `represents_diagonal_of_splitsIntoLines`, listed in book
  Milestone `ms:defect-split`; its `n = 2` case was a test of the interface, which the proof of
  `heltonVinnikov` now performs end to end. **`Harder.lean` (`ms:hv-harder`) is done**
  (`records/20260917_180012`, fourth part): `exists_basis_scaledTraceForm_eq_ite_C` (for
  `c I² = Δ`, `I` has an `ℝ[X]`-basis of size `deg_t f` orthogonal for the scaled trace form
  with nonzero real constants on the diagonal) and `exists_basis_scaledTraceForm_eq_ite_one`
  (orthonormal, under the hypothesis `∀ x, 0 ≤ (scaledTraceForm h x x).eval a` at one real
  point `a`, which `ms:hv-main` derives at `a = 0` from Sylvester and `c` a sum of squares).
  Harder's theorem itself,
  `LinearMap.BilinForm.exists_basis_iIsOrtho_isUnit` (unimodular symmetric form on a free
  `K[X]`-module of finite rank, `NeZero (2 : K)` ⟹ orthogonal basis with unit diagonal;
  "unimodular" is `Function.Bijective B`), is in `ToMathlib/LinearAlgebra/BilinearForm/Harder.lean`,
  from Djoković's reduction (`DominantDiagonal.lean`: `IsDominant`, the degree formula,
  reduction modulo a dominant family, constant diagonal when unimodular; `Reduction.lean`: the
  descent by well-founded induction on `Lex (Fin n → ℕ∞)`, with a prefix of a basis
  `Basis (Fin k ⊕ J)` and an explicit bijection `Equiv.finSumInsert` instead of permutations — it never assumes
  anisotropy, it stops at the first isotropic basis vector) and the splitting off of a vector of
  unit value over a commutative ring (`Orthogonal.lean`, `Basis.mkFinCons` for the rank
  induction). **Newton–Puiseux is done** (`records/20260917_180012`, fifth part), in
  `ToMathlib/`, as two milestones: `ms:hv-hensel` is Hensel's factorization lemma over a
  complete local ring (`Polynomial.Monic.exists_monic_mul_of_notMem_maximalIdeal`,
  `ToMathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean`) — Mathlib lifts *roots* along
  a henselian ring but says in its own docstring that it does not lift *factorizations*, and the
  only case Newton–Puiseux needs is Weierstrass preparation, which Mathlib **does** have
  (`PowerSeries.exists_isWeierstrassFactorization`) — and `ms:hv-puiseux` is the theorem itself
  (`Polynomial.Monic.exists_isRoot_map_expand`, `exists_map_expand_eq_prod`,
  `ToMathlib/RingTheory/PowerSeries/NewtonPuiseux.lean`): over `K` algebraically closed of
  characteristic zero a monic `f : K⟦X⟧[X]` of positive degree has a root in `K⟦X⟧`, and then
  splits, after the ramified substitution `X ↦ X ^ e` — which is Mathlib's `PowerSeries.expand`,
  so **no field of Puiseux series has to be built**, and none is. The
  **Laurent-series form is also done** (`records/20260917_180012`, sixth part), as
  `ms:hv-laurent`: `LaurentSeries.exists_splits_map_expand` and `exists_isRoot_map_expand` in
  `ToMathlib/RingTheory/LaurentSeries/NewtonPuiseux.lean`, with the substitution
  `LaurentSeries.expand R e he : R⸨X⸩ →+* R⸨X⸩` and the clearing of denominators
  (`exists_scaleRoots_single_mem_lifts`) in `ToMathlib/RingTheory/LaurentSeries.lean`. Over the
  field `K⸨X⸩` the conclusion is Mathlib's `Polynomial.Splits`, so the splitting is the theorem
  and the root form its corollary; the proof scales the roots by `X ^ N`, lifts to `K⟦X⟧[X]`,
  quotes `ms:hv-puiseux` and unscales with `Polynomial.Splits.scaleRoots`. **The finite
  extensions of `K⸨X⸩` are classified** (`records/20260917_180012`, seventh part), as
  `ms:hv-ramified`: for `K` algebraically closed of characteristic zero every finite extension is
  a ramified `K((x^(1/e)))`, i.e. is `K⸨X⸩` again as an algebra over `expand K e`
  (`LaurentSeries.exists_ringEquiv_expand`), and over any `f : R →+* C` into such a `C` every
  finite extension of `R⸨X⸩` at least embeds into one (`exists_ringHom_mapRingHom`), both in
  `ToMathlib/RingTheory/LaurentSeries/FiniteExtension.lean`. **No Galois correspondence is
  used**: the two inputs are the degree (`LaurentSeries.finrank_fieldRange_expand`, from the
  basis `1, X, …, X^(e-1)` obtained by splitting a series by the residue class of its exponent,
  proved for power series and transported) and the `e` rescalings
  `LaurentSeries.rescale u : ∑ aₙ xⁿ ↦ ∑ uⁿ aₙ xⁿ` (the Laurent analogue of
  `PowerSeries.rescale`, which needs `u` a unit), whose fixed series are exactly the series in
  `x^e` (`rescale_eq_self_iff`); with `e` least, the orbit of a root has `e` elements, so its
  degree is at least `e`, which is the whole degree. Supporting new modules:
  `ToMathlib/RingTheory/LaurentSeries/Ramified.lean`,
  `ToMathlib/RingTheory/HahnSeries/Multiplication.lean` (`HahnSeries.mapRingHom`, which Mathlib
  lacks), `ToMathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean`
  (`exists_ringHom_of_isRoot`: extend a ring hom to `F⟮α⟯` along a given root) and
  `ToMathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean` (a primitive root of unity in an
  algebraically closed field). **Hanselka's Lemma 3.4 is done** (`records/20260917_180012`,
  eighth part), as `ms:hv-realsplit`: `LaurentSeries.splits_of_splits_map_expand_rescale_neg_one`
  in `ToMathlib/RingTheory/LaurentSeries/Real.lean` — if `f` over `ℝ⸨X⸩` splits after
  `X ↦ X ^ e` and `f.map (rescale (-1))` splits after `X ↦ X ^ d`, then `f` splits over `ℝ⸨X⸩`.
  That is "real rooted for both orderings implies split", with the real closure of `ℝ((x))`
  (= the union of the `ℝ((x^(1/e)))`) replaced by the concrete family, exactly as
  `ms:hv-puiseux` replaces the field of Puiseux series by `expand`. **It needs no classification
  of the extensions of `ℝ((x))`**, only the rescalings: `rescale ζ` fixes the coefficients of a
  series in `X ^ e` and so permutes the roots, all of which are real, so `ζ ^ n * y n` is real
  and a real root of unity is `±1`, forcing `e ∣ 2n`; the second ordering is `rescale (-1)`,
  which after `X ↦ X ^ 2` becomes `rescale I` over `ℂ` and kills the remaining factor 2.
  Supporting: `Polynomial.splits_of_splits_map` (descent of a splitting along any injective
  change of coefficients, in `ToMathlib/Algebra/Polynomial/Splits.lean`),
  `expand_rescale`/`mapRingHom_rescale`/`expand_comp_expand`/`expand_eq_expand`
  (in `LaurentSeries.lean`) and `IsPrimitiveRoot.dvd_two_mul_of_im_zpow_eq_zero` (in
  `ToMathlib/RingTheory/RootsOfUnity/Complex.lean`). **Therefore the descent of the
  classification from `ℂ((x))` to `ℝ((x))` is not needed anywhere in the chain and is
  deliberately not formalized** — Hanselka uses the classification only inside Lemma 3.4.
  **Hanselka's Lemma 3.3 is done too** (`records/20260917_180012`, ninth part), as
  `ms:hv-laurentsplit`, and with it the whole splitting: `RealRootedFamily.exists_splits_map_expand`
  (a monic real rooted family splits after `x ↦ x ^ e` for some `e`, which is real rootedness over
  `ℝ((x))`), `RealRootedFamily.splits_map` (with Lemma 3.4, it splits over `ℝ⸨X⸩` itself) and
  `RealRootedFamily.splits_map_comp_X_add_C` (the same at every real point), in
  `HeltonVinnikov/Unramified.lean`. **Hanselka's preordering argument is not the one formalized**
  — no preordering, no diagonalization over `ℝ(x)`, and no Sylvester theorem over `ℝ((x))`.
  Instead the trace form is carried to `ℝ⸨X⸩` in two halves: positivity transfers from the real
  points by *approximation* (`AdjoinRoot.nonneg_toLex_trace_mul_self`, in
  `ToMathlib/RingTheory/Trace/LaurentSeries.lean`) — multiply by a power of `x`, a square, to make
  the argument a polynomial over `ℝ⟦x⟧`, reduce modulo `x ^ M`, which the trace commutes with, lift
  the reduction to `ℝ[x]`, where `ms:hv-sylvester` applies, and use that a real polynomial
  nonnegative at every real point has a nonnegative lowest coefficient
  (`Polynomial.coeff_nonneg_of_forall_eval_nonneg`, `LaurentSeries.nonneg_toLex_ofPowerSeries`);
  and a polynomial that splits over `R[i]` but not over `R` makes the trace form take the value
  `-(m c²)` (`AdjoinRoot.exists_trace_mk_mul_self_eq_neg`, in `ToMathlib/RingTheory/Trace/Splits.lean`),
  which is the half of Sylvester's theorem that counts nothing — a monic irreducible factor of
  degree `> 1` is a quadratic `(t - α)² + β²`, and a Bézout combination, not an interpolation,
  exhibits the negative value. The order on `ℝ⸨X⸩` is Mathlib's `Lex`, written `0 ≤ toLex x`.
  **Hanselka's Corollary 3.5 is done** (`records/20260917_180012`, tenth part), as
  `ms:hv-unramified`: `RealRootedFamily.not_dvd_differentIdeal` (no prime of `B` over a real
  point `x - a` divides `differentIdeal ℝ[X] B`) and `RealRootedFamily.isUnramifiedAt` (the same
  through Mathlib's `not_dvd_differentIdeal_iff`, Dedekind's different theorem, which is
  Hanselka's Lemma 2.3 and is not restated), in `HeltonVinnikov/Unramified.lean`. **The
  decomposition `L ⊗_K K_v ≅ ∏_w L_w`, which Mathlib does not have in any form and which the
  milestone had been called blocked on, is not needed**: when `f` splits over `K_v = ℝ((x - a))`
  it supplies the `n` embeddings `σ_j : L → K_v` directly, and they carry the argument. With
  `b_i` an `ℝ[x]`-basis of `B` and `M_{ji} = σ_j(b_i)`: `M` is invertible mod `x - a` (else some
  `b = ∑ c_i b_i` with real `c_i` has all `σ_j(b)` in `(x-a)ℝ⟦x-a⟧`, so every root of
  `minpoly K b` — each root gives an embedding of `K(b)`, which
  `IntermediateField.exists_algHom_of_splits_of_aeval` extends to `L` because `f` splits — lies
  there too, so the coefficients of `minpoly ℝ[x] b` lie in the right powers of `x - a` and
  `b/(x-a)` is again integral, **the one step that uses that `B` is the full integral closure**);
  and `disc = (det M)²` because the trace is the sum over the embeddings, so the discriminant
  does not vanish at `a`, and it lies in the different. The general statement is
  `not_dvd_differentIdeal_of_splits` in
  `ToMathlib/RingTheory/DedekindDomain/SplitUnramified.lean`, with the completion abstracted to
  a domain `O ⊆ F` and four hypotheses on `A → O` (`π` stays prime, `π` stays maximal, the
  residue field does not grow, divisibility by powers of `π` is reflected); supporting:
  `Algebra.trace_eq_sum_algHom` (the trace as a sum over the embeddings into a field that need
  not be algebraically closed) and `algebraMap_discr_mem_differentIdeal` in the two older
  `ToMathlib/` files, `splits_map_minpoly_of_adjoin_simple_eq_top`
  (`ToMathlib/FieldTheory/Normal/Closure.lean`), `AlgHom.mem_range_of_splits` and
  `AlgHom.bijective_comp_of_splits` (`ToMathlib/FieldTheory/Extension.lean`) and
  `Polynomial.coeff_prod_X_sub_C_mem_pow` (`ToMathlib/RingTheory/Polynomial/Vieta.lean`).
  Mathlib's `AlgHom.card_of_splits` already takes the "all minimal polynomials split"
  hypothesis, so no counting lemma was needed.
  **Hanselka's Corollary 4.2 is done** (`records/20260917_180012`, eleventh part), as
  `ms:hv-classgroup`, **from his Theorem 4.1 as an explicit hypothesis** — the 2-divisibility of
  the class group of the complexified curve, which needs Jacobians and is the one input of the
  chain Mathlib cannot support. `HeltonVinnikov/ClassGroup.lean`:
  `exists_spanSingleton_mul_sq_eq_codifferent` gives `Δ = c I²` with `c` a sum of squares, from
  `hdiv : ∀ C : ClassGroup (ComplexNormalization f), ∃ D, D ^ 2 = C`, where
  `ComplexCurveField f = AdjoinRoot (X² + 1)` over `L` and `ComplexNormalization f` is the
  integral closure of `B` in it. Supporting, in the same file: `not_isSquare_neg_one` (`L` is
  formally real — it embeds into the ordered field `ℝ⸨x⸩` by `ms:hv-laurentsplit`), hence
  `irreducible_X_sq_add_one`; `exists_algebraMap_X_sub_C_mem` (a prime whose residue field has
  no square root of `-1` lies over a real point, since over an irreducible quadratic the residue
  field contains `ℂ`); and `count_codifferent_eq_zero` (there `Δ` has order 0, by
  `ms:hv-unramified`). **The search for a concrete substitute for Theorem 4.1 failed and should
  not be repeated**: even when the curve is smooth, so that `Δ = (1/f'(t̄))` is principal, the
  question is whether `f'(t̄)` is a sum of squares times a square, and it is not — `f'`
  alternates in sign along the `n` branches over a real point — so what is missing is exactly
  the correction by a divisor class. Corollary 4.2 itself is in `ToMathlib/`
  (`FractionalIdeal.IsNarrowSquare`, `isNarrowSquare_of_forall_even` in
  `RingTheory/DedekindDomain/NarrowClassGroup.lean`, with `RingTheory/Norm/Quadratic.lean` for
  the extension `R[i]` and `Algebra/Ring/SumsOfSquares.lean`); its "real prime" is *`-1` is not
  a square* in the residue field, which is what the proof gives and agrees with Hanselka's
  notion over a finitely generated `ℝ`-algebra, and its converse is deliberately not formalized.
  **The assembly is done too** (`records/20260917_180012`, twelfth part), as `ms:hv-main`, in
  `HeltonVinnikov/Main.lean`: `hanselka_of_isClassGroupDivisible` proves Hanselka's theorem from
  `IsClassGroupDivisible` (his Theorem 4.1, quantified over `f` and the two `Fact` instances, for
  the concrete rings — the general "every Dedekind domain finitely generated over `ℂ`" form would
  need `Algebra ℂ (ComplexNormalization f)` and `Algebra.FiniteType` built, and buys nothing).
  Its two steps with content: `nonneg_eval_scaledTraceForm`, the positivity of the scaled trace
  form at the real point `0`, and `exists_isSymm_charpoly_eq_of_basis`, the matrix. **The
  positivity is not proved by clearing denominators** — an element of `I` is a quotient of
  elements of `B`, and a sum of squares does not survive a common denominator — **but by
  carrying the form to the ordered field `Lex ℝ⸨x⸩`**, where the induction over `IsSumSq` is
  three lines: `Tr(c y y) = ∑ Tr((cᵢ y)(cᵢ y)) ≥ 0`, by
  `AdjoinRoot.nonneg_toLex_trace_mul_self` (`ms:hv-laurentsplit`) and `AdjoinRoot.map_trace_mk`
  for the base change `ℝ(x) → ℝ⸨x⸩`; a polynomial nonnegative in `ℝ⸨x⸩` has a nonnegative
  constant coefficient (`LaurentSeries.nonneg_coeff_zero_of_nonneg_toLex`, in `ToMathlib/`).
  The matrix is `LinearMap.toMatrix b b T` for `T` multiplication by `t̄`; symmetric by
  `scaledTraceForm_smul_left` and `LinearMap.BilinForm.repr_eq_apply` (in `ToMathlib/`: in a
  basis orthonormal for a bilinear form the coordinates are the values of the form), with
  characteristic polynomial `f` because `Basis.ofIsLocalizedModule` promotes an `ℝ[x]`-basis of
  the lattice `I` to an `ℝ(x)`-basis of `L`, where `charpoly_leftMulMatrix_root` applies.
  **`Hanselka.lean` now sits at the top of the subproject's import graph**: it imports
  `Main.lean`, holds the `sorry` and proves `hanselka` from it, so that the package's single
  `sorry` names the missing classical theorem. The chain is complete. Since the last part of
  the same record the `sorry` is `classGroup_exists_pow_eq`, Hanselka's Theorem 4.1 for an
  arbitrary Dedekind domain finitely generated over an algebraically closed field of
  characteristic zero — no object of this package occurs in it, so what is assumed can be
  checked against the literature without unfolding anything, and `IsClassGroupDivisible` (the
  instance the chain consumes) is **proved** from it, through the real form
  `classGroup_exists_pow_eq_of_isSquare_neg_one` and the `Complexification` section of
  `Hanselka.lean`. **Do not turn that real form back into a direct `ℂ` application**: giving a
  concrete ring a `ℂ`-algebra structure when it already has an `ℝ`-algebra one makes Mathlib's
  `Algebra.complexToReal` (priority 900) displace `Subalgebra.algebra'` (priority 500), after
  which `IsScalarTower ℝ ℝ[X] _` is no longer found; over a *variable* ring the `Algebra ℝ R`
  binder is a local instance and outranks it.

### Structural rules for the main library

- `FiniteFreeCurves.lean` is the library root and must `import` every module under
  `FiniteFreeCurves/`. A file not reachable from the root is not built by `lake build`. The same
  holds for `ToMathlib.lean` and for each subproject's root module.
- The template placeholder `FiniteFreeCurves/Basic.lean` is gone (deleted when the modules of
  `Polynomial/` landed); do not recreate it.
- Organise modules by the paper's sections, following the planned file table in the book's
  Appendix A.1.3: `Polynomial/`, `Convolution/`, `Score/`, `Curve/`, `Equality/`,
  `Contraction/`, `Tangent/`, `Geometry/`. One paper concept per file, small files.
- Every `theorem`/`def` that corresponds to a numbered statement in the paper carries a docstring
  naming it (`/-- Paper Lemma 3.4: common collapse time. -/`). This is what ties the Lean code,
  the book, and the records together.
- **A lemma that is not about the paper does not live in a file about the paper.** A lemma that
  is about Mathlib's own objects and nothing else does not live in this package's mathematics at
  all: it goes in the **`ToMathlib/` library**, in Mathlib's own namespace, over the weakest
  typeclass the proof supports (book §2.1.4, `ms:tomathlib`). `ToMathlib/` mirrors Mathlib's
  directories — a lemma destined for `Mathlib/Algebra/Polynomial/Coeff.lean` goes in
  `ToMathlib/Algebra/Polynomial/Coeff.lean` — so that the path says where it is to be
  upstreamed; its module docstring says what the merge would cost if an import is missing. The
  path and that docstring must agree, or say why they do not (`Trace/Splits.lean` and
  `BilinearForm/Reduction.lean` do say). A rename therefore visits four places besides the file:
  `ToMathlib.lean`, the Appendix A.1.3 table, the chapter-2 census and the directory census
  below — plus every consumer's import and the records that name the old path —
  `FieldTheory/PrimitiveElement.lean` became
  `FieldTheory/IntermediateField/Adjoin/Basic.lean` this way in `records/20260917_180012`, and
  `Data/Finset/Card.lean` became `Data/Fintype/Card.lean` in the review of
  `records/20260919_154912`: the destination is where the lemma the proof *uses* lives
  (`Finset.card_le_univ` is in `Mathlib/Data/Fintype/Card.lean`), not where its own namespace
  would suggest.
  `ToMathlib/` imports Mathlib and nothing else; every other library may import it.
  Seventy-two modules, two hundred and twenty-two lemmas and fourteen definitions, as of
  `records/20260921_003521` (the lemma count is mechanical, `^theorem` outside
  comments, which is how it is to be recomputed — the older figures had drifted by two. Two under
  `Algebra/BigOperators/` (one of them the parallelogram law for a sum of squares, which
  `Curve/Defect.lean` had expanded by hand although `Polynomial/Statistics.lean` states the same
  second difference for the variance as a named lemma), one under
  `Algebra/Order/BigOperators/Ring/` (a sum of squares is
  positive unless the summand vanishes, which `Score/Def.lean` and `Polynomial/Statistics.lean`
  had each proved for themselves), one under `Algebra/Module/Torsion/` (a nonzero multiple of an
  injective family is injective, stated for the pointwise action on `ι → M` so that the result
  needs no pinned implicits — see the `smul_right_injective` pitfall below), two under
  `Algebra/MvPolynomial/`, six under `Algebra/Polynomial/`, one under `Algebra/Ring/`, one under
  `Data/Fintype/`, one under
  `Data/Nat/`, three under `FieldTheory/` (one of them under `FieldTheory/Normal/`, one under
  `FieldTheory/IntermediateField/Adjoin/`), one under `Order/Fin/`, one under
  `Logic/Equiv/Fin/`, one under `RingTheory/MvPolynomial/`, four under
  `RingTheory/Polynomial/`, one
  `RingTheory/AdjoinRoot.lean`, four under `RingTheory/Trace/`, one under `RingTheory/Norm/`,
  three under
  `RingTheory/DedekindDomain/`, one under `RingTheory/Localization/`, five under
  `RingTheory/PowerSeries/`, two under `RingTheory/HahnSeries/`, one under
  `RingTheory/AdicCompletion/`, one under `RingTheory/RootsOfUnity/`, one
  `RingTheory/LaurentSeries.lean` with five under `RingTheory/LaurentSeries/`, seven under `Analysis/`,
  five under `LinearAlgebra/Matrix/`, one under `LinearAlgebra/QuadraticForm/`, six under
  `LinearAlgebra/BilinearForm/`, two under `LinearAlgebra/Basis/`, one under
  `LinearAlgebra/Dimension/` — the last separate from `RingTheory/Localization/Module.lean`
  because Mathlib's dimension file imports the localization file, so a lemma needing both goes
  under `Dimension/`). General lemmas a proof needs go to *their* mirrored file, not to the file
  of the theorem that needs them (the Harder part moved three such lemmas before its review and
  its review moved a fourth, `Equiv.finSumInsert`, and relocated the sum-of-squares degree
  lemma to `Algebra/Polynomial/BigOperators.lean`, the file whose lemma its proof uses).
  A lemma that is general but is about *this project's* vocabulary stays in the main library:
  facts about `RealRooted`/`SimpleRooted` go in `Polynomial/RealRooted.lean`, about root vectors
  in `Polynomial/RootVector.lean`, about means and variances of vectors in
  `Polynomial/Statistics.lean` — including when a subproject is what needs them, since `Walsh/`
  and `Fujie/` may import `Polynomial/…`. Search Mathlib before adding one; if Mathlib has it,
  use Mathlib's and do not restate. Set up in `records/20260917_053415`, which moved seven such
  lemmas out of five files and into `ToMathlib/`.
- `sorry` is allowed only as an explicit, documented stub for a milestone that is planned but not
  yet done; list every open `sorry` in the session record.

## The mathematics, at the level needed to navigate the paper

Objects (paper Sections 1–2): monic degree-`n` real-rooted polynomials `P_α = ∏(x − α_i)`, the
finite free additive convolution `⊞_n` (Walsh / Marcus–Spielman–Srivastava; coefficient formula in
Section 2), the score vector `s(α)_i = Σ_{j≠i} 1/(α_i − α_j)`, finite free Fisher information
`Φ_n`, entropy `χ_n`, entropy power `N_n`, and the Hermite polynomials `H_{n,τ}` with
`H_{n,τ} ⊞_n H_{n,σ} = H_{n,τ+σ}`. The root map is `Ω(α,β)` (roots of `P_α ⊞_n P_β`) with
Jacobian `J = DΩ`.

The central geometric object (Section 3): for velocity directions `w = u ⊕ v ∈ ℝ^{2n}`, the
ternary form `h_w(x,y,t) = F_n(x, yα + tu, yβ + tv)` and the *finite free curve*
`C_w = V(h_w) ⊂ ℙ²_ℝ`. `h_w` is hyperbolic in the `x` direction (by Walsh); Helton–Vinnikov gives
`h_w = det(xI − yA_w − tB_w)` with real symmetric `A_w, B_w`.

Main results and where they are proved:

| Statement | Content | Section | Book |
|---|---|---|---|
| Theorem 1.1 (matrix defect) | `‖w‖² − ‖Jw‖² + 2n ū v̄ = ‖off_{A_w}(B_w)‖²_F` | 3 | ch. 6 |
| Theorem 1.2 (split classification) | `h_{u⊕v}` splits into `n` real lines iff `u = a·1 + c·α°`, `v = b·1 + c·β°`; split locus `L_{α,β}` is 3-dimensional | 3 | ch. 7 |
| Corollary 1.3 (unit singular direction) | `J` restricted to centered directions has operator norm 1, singular value 1 simple, kernel `span{α°⊕β°}` | 3 | ch. 7 |
| Theorem 1.5 (Hermite equality) | Equality in finite free Stam / entropy-power iff both inputs are translated, positively scaled `He_n` | 4 | ch. 8 |
| Section 5 | Strict contraction of the root map under convolution (uses Fujie) | 5 | ch. 9 |
| Theorem 6.x | Tangent convolution at a collision; discriminant and information at the boundary | 6 | ch. 10 |
| Theorem 1.6 / 7.x | Real singularities of `C_w` are ordinary multiple points, in at most one fiber; ≥ `2n−2` non-real discriminant zeros for `n ≥ 3`; entropy detects the equality direction | 7 | ch. 11 |
| Section 8 | Open questions (Conjecture 8.1) | 8 | ch. 13 |

Dependency order for formalization follows the paper: Section 2 (convolution, score, Hermite
identities) → Section 3 (curve, defect, split locus) → Section 4 (equality) → Sections 5–7.
**Status (2026-09-21):** book chapters 2, 3, 4, 5, 6, 7 and 8 are fully formalized (six modules
of `Polynomial/`, nine of `Convolution/`, six of `Score/`, nine of `Curve/`, seven of
`Equality/`, and twenty modules of `ToMathlib/` below them — that last figure is the number of
distinct `ToMathlib` modules `FiniteFreeCurves/` imports, mechanically
`grep -rho 'ToMathlib\.[A-Za-z0-9_.]*' FiniteFreeCurves/ | sort -u | wc -l`, which is how it is
to be recomputed; it had drifted to "twenty-two" before the code review of
`records/20260921_003521`), and chapter 14's reduction of Helton–Vinnikov to Hanselka's theorem is done
(`records/20260917_160239`, five modules of `HeltonVinnikov/`, a sixth — the reduction to an
irreducible factor, `ms:hv-irreducible` —, a seventh — Sylvester's theorem for the trace
form, `ms:hv-sylvester` —, an eighth — Bender's lemma on the scaled trace form,
`ms:hv-codifferent` —, a ninth — Harder–Djoković, `ms:hv-harder` — and a tenth —
Hanselka's Lemmas 3.3 and 3.4 and his Corollary 3.5, `ms:hv-laurentsplit` and
`ms:hv-unramified`, both in `Unramified.lean` — in
`records/20260917_180012`, whose fifth to eighth parts add no `HeltonVinnikov/` module
but work in `ToMathlib/`: Newton–Puiseux over power series as `ms:hv-hensel` and
`ms:hv-puiseux`, over Laurent series as `ms:hv-laurent`, the classification of the finite
extensions of `K⸨X⸩` as `ms:hv-ramified`, and Hanselka's Lemma 3.4 — splitting over `ℝ((x))` —
as `ms:hv-realsplit`; an eleventh — his Corollary 4.2 from his Theorem 4.1 as an explicit
hypothesis, `ms:hv-classgroup`, in `ClassGroup.lean` —; and a twelfth — the assembly,
`ms:hv-main`, in `Main.lean`, which carries that one hypothesis to `hanselka` itself, so that
**the chain is complete**). The only `sorry` in the package is
`HeltonVinnikov.classGroup_exists_pow_eq` (Hanselka's Theorem 4.1, stated for an arbitrary
Dedekind domain finitely generated over an algebraically closed field of characteristic zero,
in `Hanselka.lean`, which imports `Main.lean` and proves `classGroupDivisible` and `hanselka`
from it). Chapter 6 was done in `records/20260919_091713` (`Curve/Defect.lean`, Theorem 1.1:
`exists_symm_pencil` — the single consumer of `heltonVinnikov` —, `defect`,
`diag_eq_jacobian`, `trace_mul_self_eq_of_represents`, `defect_eq_offDiagEnergy`, the splitting
criterion, and paper Example 3.1 as two named theorems; and `Curve/Stam.lean`, Corollary 3.2).
Chapter 7 was done in `records/20260919_154912` and chapter 8 in
`records/20260921_003521`; see the layout paragraphs above. The next chapter is 9
(`Contraction/`: Theorems 5.1–5.3, strict contraction of the root map), whose interface into
chapter 8 is nothing — Section 5 of the paper uses Fujie and not the determinantal
representation, so chapter 9 should be largely unconditional. Chapter 5 was done
in `records/20260917_145632` with the same spec-first, parallel-workers method. Chapter 4 was done in
`records/20260917_064020`, designed as a spec first and implemented by parallel workers each
confined to its own modules; its non-obvious routes: the semigroup law of the heat polynomials
and the dilation formula are both *uniqueness for the Hermite equation* (`eq_heatPoly_of_ode`,
stated for every parameter `τ`, so chapter 8 needs no transport by dilation), the real roots of
`H_{n,τ}` come from a Gaussian–Rolle induction on `n` run for every `τ > 0` at once (no
`hermiteR`, no Rodrigues formula; Mathlib's `hermite` mapped to `ℝ` *is* `heatPoly n 1`), the
smooth-roots theorem is stated for an arbitrary family `P : E → ℝ[X]` with `C^k` coefficients
(`Polynomial/SmoothRoots.lean`, Mathlib's `ContDiffAt.implicitFunction`, applied with `k = ω`),
the heat-flow velocity needs a *sorted* root vector (`heatFlow r 0 = r` only then), and score
transport is proved for sorted inputs and transferred to injective ones by the permutation
covariance of the Jacobian (`jacobian_comp_perm_left`). Chapter 3 was done in
`records/20260915_053916`; its non-obvious route is the permutation formula (paper Lemma 2.1)
proved by induction on `n` through a root-splitting recursion derived from the operator form
(`X_sub_C_mul_conv_rootPoly` in `Convolution/Permutation.lean`) and Mathlib's
`Equiv.Perm.decomposeFin`, not through elementary symmetric polynomials; associativity is proved
through the differential symbol (`Convolution/Symbol.lean`); and every "`n - 1`" statement of the
book (paper eq. (65), `normDeriv_conv`) is stated in degree `n + 1` instead.
Section 4 needs Corollary 1.3, which needs Theorems 1.1–1.2. The book's Chapter 1 has the
dependency graph and the milestone order; its Appendix A.1.1 maps every numbered paper statement
to a book section and a planned Lean name. Design decisions already taken in the book (convolution
defined by the coefficient formula, `H_{n,τ}` by the heat operator, root vectors as `Fin n → ℝ`,
roots as Mathlib multisets, Jacobian as `fderiv`, ternary forms as families `ℝ → ℝ → ℝ[X]`) are
binding unless a session records a reason to change them.

**Use Mathlib's definition whenever one exists, and keep hypotheses minimal** (the user's
instruction, `records/20260914_030224`). This outranks a book design decision: if the book plans a
definition Mathlib already has, change the book. Already applied, and the reason the names below
are what they are — do not reintroduce the left-hand column:

| was | is |
|---|---|
| `translate a p` | `Polynomial.taylor (-a) p` |
| `dilate n c p` | `Polynomial.scaleRoots p c` (no `c ≠ 0` anywhere) |
| `mean ρ` | `Finset.expect`, i.e. `𝔼 i, ρ i` |
| `center ρ` | `Fintype.balance ρ` |
| `realRooted_iff_card_roots`, `RealRooted.card_roots`, `RealRooted.mul` | the `Polynomial.Splits` lemmas themselves |
| `rootPoly (α : Fin n → ℝ) : ℝ[X]` | `rootPoly {R} [CommRing R] (α : Fin n → R) : R[X]` (same name, general ring) |
| `conv n (p q : ℝ[X])`, `convWeight n i j : ℝ` | `conv n (p q : K[X])`, `convWeight K n i j : K` for any `[Field K]` (`[CharZero K]` where `n!` is inverted) |

Before adding a definition, search Mathlib for it (`lake exe loogle`, `grep`), and before adding a
hypothesis, check whether the statement is in fact true without it — Lean's `x/0 = 0`, `0⁻¹ = 0`
and the empty-`Finset` conventions usually make the `n = 0` case come out right on its own, so
`[NeZero n]` is more often an artifact of a proof than a part of a statement.

## The book (`papers/`)

Layout the user has fixed: `papers/main.tex` includes `papers/chapter-X/section-Y.tex`, which
includes `papers/chapter-X/section-Y/subsection-Z.tex`. Chapters are numbered `chapter-1` …
`chapter-15` plus `chapter-A` (appendix); chapters 12–14 are the three subprojects (Walsh,
Fujie, Helton–Vinnikov) and 15 is the outlook. `preamble.tex` defines the `milestone`,
`assumption` and `leannote` boxes and the `\lean{}` / `\file{}` macros. LuaLaTeX is required
(Unicode in Lean listings); build with `make`.

Milestone boxes are `\begin{milestone}[label=ms:slug]{Title}{planned/File.lean}` and are referred
to as `Milestone~\ms{ms:slug}` (number only) or `\cref{ms:slug}`. Never write a milestone number
by hand: the numbers are per-chapter counters and were badly out of sync before labels were
introduced (session `records/20260913_070100`). Every new box gets a label. Every Lean statement
displayed in the book is expected to elaborate against the pinned Mathlib; check new ones in a
scratch file with stubbed definitions before adding them (see the same record). Every box has a
`\deps{...}` line naming the milestones it needs; the dependency graph (Figure 1.1, drawn by hand
in TikZ in `chapter-1/section-3/subsection-1.tex`) is the transitive reduction of those lines
grouped by theme, so a changed `\deps` line means rechecking the arrows into that node. Pages of
the PDF can be rendered for inspection with `gs -sDEVICE=png16m -r110 -dFirstPage=N -dLastPage=N
-o out.png main.pdf`.

Purpose and audience: the book is the formalization *plan and explanation*, readable by
undergraduates and early graduates. Each subproject gets its own chapter. Each milestone gets its
definitions, the lemmas it needs, why they are stated the way they are in Lean (e.g. which Mathlib
notion of polynomial roots is used), and the correspondence to the paper's numbering. Keep the
book in sync with the Lean code, following its own maintenance rules (Appendix A.2.2): when a
milestone is done its box gets a status line naming the declaration and the session record; when a
Lean statement changes shape, the box changes in the same session; when an assumption is
discharged its orange box becomes blue and its consumers' status lines are updated; new files go
into the file table and the library root.

## Session records (`records/`)

Every Claude Code session writes `records/YYYYMMDD_HHMMSS/` where the timestamp is the time the
session's *first prompt* was sent, in UTC (the machine clock; confirmed by the user). At minimum the
directory contains a `summary.md` covering: the prompt(s) given, what was attempted, what compiled,
open `sorry`s, dead ends and why they failed, and Mathlib lemmas that were searched for and found or
missing. Write it before ending the session, and update it if the session continues (append a
"Follow-up prompt" section per additional prompt). The point is to make the autoformalization
process reproducible and analysable, so record failures as carefully as successes. Existing records
are the first place to look for Mathlib names already confirmed or found missing.
