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
`make` also runs two guards, both of which fail the build, because both failures they catch are
otherwise silent: `papers/tools/check-listings.py` before LuaLaTeX, for Unicode characters the
`listings` package cannot place, and `make check-glyphs` after it, for characters LuaTeX had to
drop for want of a glyph (see "Unicode in Lean listings" below). Either can be run on its own
(`make check-listings`, `make check-glyphs`).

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
  (session `records/20260914_150828`, no `sorry`). Exactly one file of `FiniteFreeCurves/`
  imports it and restates it in the forms the rest of the library uses; everything else consumes
  the restatements. Both consumer files exist since `records/20260915_053916`:
  `Convolution/RealRooted.lean` (Walsh; root-vector forms `realRooted_rootPoly_conv`,
  `rootPoly_sortedRoots_conv`, `exists_rootPoly_conv`) and `Convolution/Atoms.lean` (Fujie;
  `SimpleRooted.conv_of_left/right`). `Atoms.lean` restates neither `RealRooted.conv` nor
  `exists_atom_of_two_le_rootMultiplicity_conv`: both are already in main-library vocabulary, so
  a restatement would be a verbatim copy, and downstream modules apply them directly, seeing them
  through the `public import` (`records/20260915_145524`). The mechanical invariant is on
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
  main library's `Curve/TernaryForm.lean`, the one module of `FiniteFreeCurves/` the subproject
  imports. The conclusion names `Represents` rather than unfolding it: the consumers state their
  side of the interface with that predicate, so unfolding it here would be the forbidden second
  copy of the statement.
- **Where the book describes them.** Chapter 1, §1.2.4 (the layout and the two rules above),
  the assumption boxes in the chapters "Walsh's theorem", "Fujie's atom theorem", and "The
  Helton–Vinnikov theorem" (Part VI, one chapter per subproject, same three-section shape:
  theorem / interface / proof strategies), and the file tables in Appendix A.1.3. The main
  library's single importer of each statement is `Convolution/RealRooted.lean`
  (Walsh, done), `Convolution/Atoms.lean` (Fujie, done), and planned as `Curve/Defect.lean`
  (Helton–Vinnikov; as of `records/20260917_145632` no module of `FiniteFreeCurves/` imports
  `HeltonVinnikov.Statement` yet, and the restatement there is to be `exists_symm_pencil` in
  terms of `Represents`).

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
  (`Matrix.contDiff_coeff_charpoly_add_smul`), `Analysis/Matrix/Spectrum.lean`, the last with the
  ordered orthogonal diagonalisation
  `Matrix.IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone` via `Tuple.sort`, which gives
  only `Monotone γ` — the `StrictMono γ` of the velocity theorem is the extra assumption that the
  eigenvalues are distinct).
- **Chapter 4 layout** (`Score/`, done): `Def.lean` (score, log-derivative form, radial pairing),
  `Information.lean` (`fisherInfo`, `invFisher`, `gapDisc`, `entropy`, `entropyPower`, scaling;
  entropy and gap product use the ordered-pairs sum `∑ i, ∑ j ∈ univ.erase i`), `Hermite.lean`
  (`heatOp`, `heatPoly`, Hermite equation and its uniqueness, `heatPoly_one`, `conv_heatPoly`,
  semigroup law, `heatPoly_sq_eq_scaleRoots`; over any `[Field K] [CharZero K]`),
  `HermiteRoots.lean` (simple real roots for `τ > 0`, mean, variance, radial score, Fisher
  information; over `ℝ`), `RootMap.lean` (`rootMap`, `jacobian := fderiv …`, `hasFDerivAt_rootMap`,
  swap and permutation covariance), `Transport.lean` (`heatFlow`, `hasDerivAt_heatFlow`,
  `separatelyCentered`, `jacobian_score`). The smooth-roots theorem lives in
  `Polynomial/SmoothRoots.lean`. `RootMap.lean` consumes Walsh through `Convolution/RealRooted`
  and Fujie through `Convolution/Atoms`; no `Score/` module imports a `Statement.lean`.
- **Helton–Vinnikov** (`HeltonVinnikov/`): **stated** (`records/20260917_145632`, `sorry`
  stub). `heltonVinnikov`, with hypotheses `IsMonicTernaryForm n h` on a family
  `h : ℝ → ℝ → ℝ[X]` (fields `monic`, `natDegree`, and `homogeneous : ∀ m, ∃ P :
  MvPolynomial (Fin 2) ℝ, P.IsHomogeneous (n - m) ∧ ∀ y t, (h y t).coeff m = eval ![y, t] P`,
  indexed by the coefficient index for every `m`, not the book's first draft `∀ k ≤ n`) and
  `∀ y t, RealRooted (h y t)`, conclusion
  `∃ A B, A.IsSymm ∧ B.IsSymm ∧ Represents A B h`. Recommended route:
  Hanselka's algebraic proof (covers singular curves, which split curves are); flagged in the
  book as "verify against the sources before writing Lean". Theorem 1.2 does *not* need it;
  Theorem 1.1 and Corollary 1.3 do.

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
  upstreamed; its module docstring says what the merge would cost if an import is missing.
  `ToMathlib/` imports Mathlib and nothing else; every other library may import it. Fifteen
  modules as of `records/20260917_145632` (one under `Algebra/BigOperators/`, four under
  `Algebra/Polynomial/`, two under `RingTheory/Polynomial/`, five under `Analysis/`, three
  under `LinearAlgebra/Matrix/`).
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
**Status (2026-09-17, evening):** book chapters 2, 3, 4 and 5 are fully formalized (six modules
of `Polynomial/`, nine of `Convolution/`, six of `Score/`, three of `Curve/`, fifteen of
`ToMathlib/`; the only `sorry` is the Helton–Vinnikov stub); the next chapter is 6 (`Curve/Defect.lean`,
Theorem 1.1: the consumer of `heltonVinnikov`, `exists_symm_pencil`, `defect`,
`defect_eq_offDiagEnergy`, the splitting criterion; then `Curve/Stam.lean`). Chapter 5 was done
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
