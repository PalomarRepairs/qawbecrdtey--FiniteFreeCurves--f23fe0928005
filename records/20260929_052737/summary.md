# Session 2026-09-29 05:27 UTC — a new book

## Prompt

> I want you to create a new 'book'. The current `main` will become `main_old`, and the new book
> will be named `main` instead.
> 0. This should be a fresh writing of a project. In other words, there should be no mention of
>    previous decisions, like `We did this because the user said so`.
> 1. The book should well follow the formalization. The book should also mention the difference
>    between the published papers or literature and the formalization. If there were places where
>    the published papers or literatures were wrong, then the book must mention that.
> 2. The book should be easily read by undergraduates or early graduates, if they read from the
>    beginning to the end.

Lean files: **docstrings and comments only** (88 files; verified against `HEAD` with comments
stripped: no code, statement, name, proof or import changed); `lake build` succeeds (4446 jobs, no
warnings). Nothing was committed.

## Outcome

* **The previous edition** is frozen in `papers/old/` (`old/main_old.tex` with its own
  `preamble.tex`, `refs.bib` and `chapter-*/`; unchanged apart from a header comment). It still
  builds: `make old` (244 pages).
* **The new book** `papers/main.tex`: **24 chapters in seven parts plus three appendices, 592
  pages** (420 `.tex` files, 2.1 MB of LaTeX). Parts: I orientation (1 introduction, 2 reading
  Lean); II convolution (3 real roots, 4 `⊞`, 5 Walsh, 6 Fujie); III information (7 score, 8
  Hermite/heat flow, 9 root map); IV the curve (10 forms/pencils, 11 defect, 12 split); V (13
  equality, 14 contraction, 15 collisions, 16 real geometry); VI (17 outlook); VII
  Helton–Vinnikov (18 reduction, 19 trace forms, 20 Laurent series, 21 assembly, 22
  Riemann–Roch, 23 the curve and its powers, 24 divisibility). Appendices: A statement map
  (generated from `formalization.yaml`), B formalization notes and corrections (automatic lists),
  C module tables (generated from module docstrings). Bibliography, index of Lean declarations
  (1429 names), index of terms.
* 488 verbatim Lean excerpts, 27 compiled Lean examples, 119 blue formalization notes, **8 red
  corrections**, 63 background boxes, 19 TikZ figures.

## How requirement 1 ("where the literature was wrong") was answered

A dedicated audit (`departures.md`, a scratch brief, not kept in the repository) went through the
paper, Walsh, MSS, Fujie, GVSS as used, Hanselka's paper (TeX source) and thesis, Knus, Frey (the
PDF in `papers/`) and Stichtenoth against the records, the rules, the old book and the Lean
statements, re-deriving the paper's examples by hand. **Verdict: no ERROR** (no false theorem, no
wrong formula, constant or sign, no invalidating gap) in any source. **Eight IMPRECISION items**,
each a red box where it matters and a row of Appendix B's table:

| Item | Source | Box |
|---|---|---|
| P-3 | paper §2: recalled Fujie omits real-rootedness; `(x²+1) ⊞₂ (x²−1) = x²` | `err:fujie-realrooted` (ch. 6) |
| P-2 | paper: "trivial/nontrivial" undefined, "atom" in two senses | `err:fujie-terminology` (ch. 6) |
| P-1 | paper (56)–(57): dilation `c∗f` defined for `c > 0`, used at `c = 0` | `err:equality-dilation-zero` (ch. 13) |
| P-4 | paper eq. (4) displayed without hypotheses; proved for simple inputs | `err:equality-epi-scope` (ch. 13) |
| I-HV1 | Hanselka, proof of Lemma 3.4: two extensions `ℝ((±x)^{1/e})` for even `e` | `err:hv-laurent-extensions` (ch. 20) |
| I-HV2 | Hanselka §5: "positivity follows easily from Sylvester" | `err:hv-assembly-positivity` (ch. 21) |
| I-HV3 | Hanselka §7: Hermitian square asserted without proof | `err:hv-assembly-hermitian-square` (ch. 21) |
| I-HV4 | Hanselka Thm 4.1 includes the field case its proof skips | `err:ff-rr-field-case` (ch. 22) |

Candidates examined and **cleared** (not reported): the thesis's Knebusch citation (the record of
`20260921_131407` had paraphrased it wrongly — a project slip), Harder "unimodular", Bender (a),
`J = eE²`, the preordering of `ε ± x`, Prop 6.1/Cor 6.2, Cor 4.2, and the project's own old
intermediate claims. Frey's introduction understating his tools is mentioned as a mild remark
only (ch. 24).

## Process

1. Moved the old book (`mv`, no `git mv`), wrote a new `preamble.tex` (boxes `departure`,
   `erratum`, `background` with automatic lists; `leanexcerpt{file}` and `leanexample`;
   `\decl{}` indexed; `\file{}`, `\term{}`, `\paper{}`), `main.tex`, `Makefile` (new guards,
   `make check-lean`, `make old`), and tools: `papers/tools/check-lean.py` (excerpts verbatim,
   `\file` exists, no bare `lstlisting`, no `\decl/\lean/\file` in math; `--lean` resolves every
   `\decl` and compiles every example, two concurrency slots), `check-voice.py` (project-history
   vocabulary), `gen-statement-map.py`, `gen-library-tables.py`; `check-listings.py` updated.
   Each tool was tested on a planted-error chapter before use.
2. Two research briefs by subagents: the literature audit above, and the architecture of the
   Helton–Vinnikov chain down to Theorem 4.1 with a seven-chapter outline for Part VII.
3. A writer's guide, outline with a label registry (exported labels per chapter), notation
   sheet, and a per-chapter draft-build script (in the session scratchpad). Chapters 2–24 were
   written by 16 writer subagents in parallel (disjoint chapter directories, own bib files);
   chapter 1, the preface and Appendices A–C by the lead.
4. Every chapter was then reviewed by a separate reviewer subagent against the Lean statements,
   with every example recomputed (python/sympy), then a cross-chapter consistency pass in four
   ranges (1–6, 7–12, 13–17, 18–24): one symbol per object (sorted roots `λ`, branch velocities
   `η`, the heat operator `e^{-(σ/2)∂²}`), duplicated notes and background reduced to
   back-references, one account of the literature on Theorem 4.1 (§21.6), uniform
   `\section*{Summary}` endings, the chapter-dependency figure and the Part VII road map
   corrected against the actual imports.
6. **Second prompt ("continue the remaining things")**: two chapter-13 fixes; Appendix A and
   `formalization.yaml` now mark Theorem 6.1 (the Rouché half), Proposition 6.3 (eq. (76)'s
   polynomiality) and Theorem 7.2 (the components clause) as `partial`, as the book already said
   (sources `location` and `fidelity` updated); a **docstring pass over 88 Lean files** replaced
   every pointer to the previous edition (`book §9.1.1`, `ms:…` milestones, "the book's planned
   statement") by `(book, ch. N)` or by the plain fact, removed the sorry-era history, and fixed
   the inaccurate docstrings listed below; the declaration index got `\raggedcolumns` and a
   narrower column gap (a 40-letter camelCase name overflowed).
5. Repository documents updated for the new book (below); `formalization.yaml` prose and
   `tools/check-formalization-yaml.py` (reads both statement-map tables, `\decl{}` or `\lean{}`).

**What the reviews caught** (all fixed; none was an error of the Lean library):
* ch. 4: associativity was credited with the Hermite semigroup law (it is uniqueness for the ODE);
  the smooth-roots hypothesis stated as "bounded degree" (it is constant degree + simplicity);
* ch. 6: an invalid step in case C of the double-root argument (now the Lean case split);
* ch. 1 (the lead's own): Fujie and the EPI recalled without their hypotheses, "3-dimensional in
  every degree" without `n ≥ 2`, an incomplete not-formalized list, a missing figure arrow;
* ch. 12: loose `n = 3` coefficient formula; ch. 16: a skipped case in the Cor. 7.7 sketch and a
  misattributed route; ch. 18: false claim on when split curves are singular, a wrong arrow in the
  road map; ch. 20: the I-HV1 box overstated for `e ≥ 3`; ch. 21: the formally-real argument was
  incomplete, the sign-of-`f′` argument used the wrong point; ch. 24: "the four halves of a
  lattice point" (it is of `d₁ + d₂`), "every component" where only some component is proved;
  many smaller precision fixes and ~90 cross-chapter references to internal labels rewritten.
* The positivity step of Hanselka's §5: the rules and `HeltonVinnikov/Main.lean` said a sum of
  squares "does not survive" clearing denominators. Two writers and two reviewers checked that
  clearing denominators and continuity *does* work (`d² Tr(cy²) = Σ Tr((d c_k y)²) ≥ 0`); the
  book says so (§19.6.2, §21.4) and rule 01 is corrected.

**Technical problems met** (and now in `.claude/rules/book-guards.md` where durable):
* cleveref with amsthm on this TeX Live records every shared-counter environment as `theorem`
  (`\cref` printed "Theorem" for lemmas): fixed by a `\crefalias` hook per environment.
* `\index` of a `\path` must be `\protect`ed; the declaration index needs `\footnotesize`
  (camelCase names cannot break).
* Lean's error lines are `error(lean.unknownIdentifier):` — the checker's first regex missed them.
* Missing glyphs inside `\path`: `𝓝 𝔼 𝕜 ⦃⦄ ⋃ ⨅ ⁄` (use `\texttt`), `⸨⸩ ⧸` nowhere (elide).
* `\cref{a,⏎b}` looks up ` b`; `\lean` inside `\caption` breaks (moving argument).
* Em-dashes vanish in Ghostscript renders at ≈110 dpi with microtype expansion; at 300 dpi they
  are there (checked) — a render artifact, not a PDF defect.
* Long chapter titles overflowed the running heads: `\chaptermark{short}` after the `\label`.
* Bibliography: 44 new entries (textbooks and papers) merged into `papers/refs.bib`; `GVSS26`
  gets a `shorthand` (alphabetic style printed "GSS26").

## Files

* `papers/`: new `main.tex`, `preamble.tex`, `Makefile`, `.gitignore`, `refs.bib` (appended),
  `frontmatter/preface.tex`, `chapter-1/` … `chapter-24/`, `chapter-A/`, `chapter-B/`,
  `chapter-C/`, `tools/check-lean.py`, `tools/check-voice.py`, `tools/gen-statement-map.py`,
  `tools/gen-library-tables.py`, `tools/check-listings.py` (patterns); `papers/old/` (the previous
  edition, moved).
* `tools/check-formalization-yaml.py`, `formalization.yaml` (sources note and location,
  automation, notes, fidelity, alignment comment; three entries `partial`), `README.md`,
  `comparator/README.md`; docstrings/comments of 88 Lean files (58 `FiniteFreeCurves/`, 16
  `HeltonVinnikov/`, 6 `Fujie/`, 3 `Walsh/`, 3 `ToMathlib/`, 2 `comparator/`).
* `CLAUDE.md`, `.claude/book.md` (rewritten), `.claude/rules/book-guards.md` (rewritten),
  `.claude/repository-layout.md`, `.claude/library-rules.md`, `.claude/mathematics.md`,
  `.claude/formalization-yaml.md`, `.claude/rules/chapter-status.md` (headings renumbered, heat-time
  substitution corrected to `t = 1/(1+(n−1)σ)`), `.claude/rules/tomathlib-census.md`,
  `.claude/rules/helton-vinnikov/01`, `02`, `03`, `07` (paths headers; rule 01's positivity remark),
  `.claude/mathlib-pitfalls/01`, `03` (titles).

## Open `sorry`s

None (the Lean changes are docstrings and comments only).

## Follow-up prompt

> Please continue the work, if there are remaining things.

Done as item 6 of *Process*: the chapter-13 fixes, the three `partial` statuses, the Lean
docstring pass (then `lake build`), the index layout, and the final checks below.

## Follow-up prompt: `/code-review xhigh --fix`

A background review of the whole working-tree diff. `lake build` (4446 jobs) and
`python3 tools/check-formalization-yaml.py --lean` passed (one line: OK, 144 declarations). It
reported 15 findings and fixed 14; none is in Lean code.

* **Guard bugs in `papers/tools/check-lean.py`** (fixed): excerpt and example bodies were read
  from the comment-stripped text, so everything after a `%` in Lean code (`%ₘ`, `a % b`) went
  unchecked. Now they are read from the raw text at the same offsets; tested with a planted
  `%ₘ … WRONG` excerpt. `--lean` ignored Lean's exit status (an out-of-memory kill would have
  passed); a `sorry` warning in a `leanexample` counted as compiled; the math-mode detector
  missed `\(…\)`, `alignat`, `flalign`, `displaymath`, `math`. All fixed.
* **`papers/Makefile`** (fixed): `main.pdf` depends only on the `.tex` sources, so a Lean rename
  with an up-to-date PDF skipped the excerpt check ("Nothing to be done"). `all` now runs
  `check-static` and the new `check-generated` every time: `gen-statement-map.py --check` and
  `gen-library-tables.py --check` exit 1 when Appendix A or C is stale.
* **Smaller tool fixes**: `gen-library-tables.py` escapes `%`, `#`, `\` and ⸨⸩⧸ in code (tables
  unchanged); `check-voice.py`'s case-sensitive `AI` pattern had never applied (it sat inside a
  combined case-insensitive pattern); `papers/.gitignore` ignores `__pycache__/`.
* **Stale prose** (fixed): `formalization.yaml`'s `description`, `README.md`'s headline and
  `.claude/mathematics.md` claimed every result is formalized, contradicting the three `partial`
  entries; rule `helton-vinnikov/01` still said `Main.lean` overstates the obstacle (the
  docstring was already corrected); `book-guards.md` miscounted the unguarded items; `CLAUDE.md`
  said rules 03–07 load with chapters 22–24 (only 03 and 07 list those paths).
* **Skipped**: 79 Lean docstrings cite "(book, ch. N)", which a chapter reordering would silently
  break, and nothing checks them. Replacing them by labels plus a checker is a design change
  left to the maintainers (below).

After the fixes: `make` (check-static, check-generated; the PDF was current), `check-voice`,
`check-listings`, `check-lean.py --lean` (1428 declarations, 27 examples) and the static
`formalization.yaml` check pass. The instruction files total 98,762 characters.

## Final checks

`python3 tools/check-formalization-yaml.py` and `--lean` (144 declarations): OK. `make` in
`papers/`: check-listings, check-static, check-voice, LuaLaTeX, check-glyphs, check-overflow,
check-hbox all pass (592 pages). `make check-lean`: 1428 declarations resolve, 27 examples
compile. `make old`: 244 pages.

## For the maintainers (project-side findings, deliberately not in the book)

* **Fixed in the docstring pass** (second prompt): all old-book pointers and plan narration in
  Lean docstrings, and the items below marked (fixed).
* Docstrings with wrong equation numbers (fixed): `derivative_conv` "eq. (21)", `rootPoly` and
  `taylor_conv_taylor` "eq. (22)", `sum_rootMap`/`sum_jacobian` "eq. (23)".
* Stale or inaccurate docstrings (fixed, with `Outlook/Coupling` claiming Appendix B unformalized
  and `Geometry/Discriminant` claiming "no genus"): `Score/Quadrature.lean` "Mathlib has no quadrature" (it has the
  trapezoidal rule; no Gaussian quadrature); `Geometry/Covering.lean` "Mathlib has no
  normalization of a curve" (it has `Scheme.Hom.normalization`, `IsCoveringMap.monodromy`);
  `Equality/EntropyConcavity.lean` `t = 1/(1+σ)` (should be `1/(1+(n−1)σ)` in heat time);
  `HeltonVinnikov/Main.lean` on clearing denominators (see above); `HermitianStatement.lean`
  "Unlike `heltonVinnikov` … unconditional" (both are); `nonneg_toLex_trace_mul_self` claims to
  use `splits_map` (it does not); `Curve/Form.lean` says `curve` is used in the geometry chapter
  (it is used nowhere); `Polynomial/Statistics.lean` has a duplicated paragraph;
  `Polynomial/SmoothRoots.lean` cites `thm:roots-smooth`; `Convolution/Multiplicity.lean`
  narrates the old book's plan; `FunctionField/Differential.lean` cites Stichtenoth I.5.15 for
  the sharp form (I.5.17); `RiemannRoch.lean`'s I.4.16 for `riemann` is unconfirmed (left).
* The Lean docstrings' "(book, ch. N)" pointers are unchecked and go stale if chapters are
  renumbered (the review's one unfixed finding): a `ch:` label plus a check in
  `papers/tools/check-lean.py` would guard them.
* Four `ToMathlib/Algebra/Polynomial/*` docstrings still say "moved here in `records/…`"
  (accurate provenance, left).
* Redundant hypotheses (not changed: they would change statements the book quotes):
  `jacobian_score_left` (`hout` follows from `hα` by Fujie),
  `jacobian_comp_of_rootMap_comp` (`h'` from `h`, `hT`), `rootMap_heatFlow_left` (simple-rooted
  where real-rooted suffices). No `invFisher_smul`/`_add_const`/`_comp_perm` lemmas.
* The departures brief's A11 and the HV brief's R12 had the "real prime" direction reversed (the
  library's notion is broader, so its evenness hypothesis is stronger); the book is right.
