# Session 20260917_145632 — Chapter 5 (the curve polynomial `h_w`, hyperbolicity, determinantal pencils); `HeltonVinnikov/` declared

## Prompt

> Now let's work on Chapter 5, taking the route you have suggested. Take care of the design, as
> the project is now getting large.

(As in `records/20260917_064020`, the conversation had been `/clear`ed, so "the route you have
suggested" is the book's own chapter 5: its milestone boxes, listings and leannotes. They were
followed, with the deviations listed under "Design decisions".)

## Outcome

**Every milestone of the book's chapter 5 is done, and the Helton–Vinnikov subproject is
declared and stated.** `lake build` clean (3246 jobs); the only warning is the documented
`sorry` of `heltonVinnikov`, the only `sorry` in the package. Arithmetic census over all five
libraries: `lia` 166 / `omega` 0 / `grind` 0 (4 new `lia`, all in `Curve/Form.lean`; the
pencil module and the four matrix modules need none). The book builds (`make`, both guards
pass). Nothing is committed; all changes are in the working tree.

| milestone (book label) | file | declarations |
|---|---|---|
| `ms:ternary` (**new box**) | **new** `Curve/TernaryForm.lean` | `IsMonicTernaryForm` (fields `monic`, `natDegree`, `homogeneous`), `HyperbolicFamily`, `SplitsIntoLines n h`, `HyperbolicFamily.monic/.realRooted`, `IsMonicTernaryForm.hyperbolicFamily/.natDegree_eq/.ne_zero` |
| `ms:curvepoly` | **new** `Curve/Form.lean` | `isMonicTernaryForm_rootPoly_smul_add_smul`, `SplitsIntoLines.isMonicTernaryForm`, `curvePoly`, `curvePoly_monic`, `natDegree_curvePoly`, `curvePoly_zero_zero/_one_zero/_zero_one`, `curvePoly_smul` (every `c`), `isMonicTernaryForm_curvePoly`, `curve`, `mem_curve_mk`, `mk_pi_single_zero_notMem_curve` |
| `ms:hyperbolic` | `Curve/Form.lean` | `realRooted_curvePoly`, `hyperbolicFamily_curvePoly`, `SplitsIntoLines.hyperbolicFamily` |
| `ms:pencil` | **new** `Curve/Pencil.lean` | `Represents`, `Represents.charpoly_left/_right/.monic/.natDegree`, `hyperbolicFamily_of_represents` |
| `ms:eigvelocity` | `Curve/Pencil.lean`, **new** `ToMathlib/LinearAlgebra/Matrix/Charpoly/{Basic,Coeff}.lean` | `contDiff_coeff_charpoly_add_smul`, `charpoly_eq_rootPoly_of_transpose_mul`, `sortedRoots_charpoly_eq`, `eval_charpoly_add_smul`, `hasDerivAt_sortedRoots_charpoly_add_smul`; `Matrix.charpoly_add_smul_eq_map`, `Polynomial.coeff_one_prod_C_add_X_mul_C`, `Matrix.coeff_one_det_diagonal_add_X_smul` |
| `ms:trace` | `Curve/Pencil.lean`, **new** `ToMathlib/LinearAlgebra/Matrix/Trace.lean`, **new** `ToMathlib/Analysis/Matrix/Spectrum.lean` | `sum_sq_sortedRoots_charpoly`, `trace_mul_self_eq_sum_sq`, `sum_sq_conj_orthogonal`, `offDiagEnergy`, `sum_sq_eq_diag_add_offDiagEnergy`, `offDiagEnergy_nonneg`, `offDiagEnergy_eq_zero_iff`; `Matrix.trace_transpose_mul_self`, `Matrix.trace_transpose_mul_self_conj`, `Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow`, `Matrix.IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone` |
| assumption (Helton–Vinnikov) | **new** `HeltonVinnikov/Statement.lean`, **new** root `HeltonVinnikov.lean`, `lakefile.toml` | `heltonVinnikov` (documented `sorry`) |

Roots: `FiniteFreeCurves.lean` imports the three `Curve/` modules; `ToMathlib.lean` the four
matrix modules; `HeltonVinnikov.lean` the statement. `lakefile.toml`: `[[lean_lib]]
name = "HeltonVinnikov"`, added to `defaultTargets`.

## Design decisions (the prompt's "take care of the design")

Same method as chapter 4: a spec (module map, exact statement shapes, hypotheses, routes,
ownership) was written in the session scratchpad before any proof; the lead wrote the shared
foundational module (`TernaryForm.lean`), the subproject declaration and the Lake wiring and ran
a full build; then two forked workers, each confined to its own new files and building only its
own modules by name, implemented `Form.lean` (worker A) and the four `ToMathlib/` modules plus
`Pencil.lean` (worker B) in parallel, while the lead updated the book; every file was reviewed
by the lead afterwards (one change: the `[1:0:0] ∉ C_w` lemma takes the nonvanishing proof as a
hypothesis instead of carrying a proof term in its statement). No Lake build conflicts, because
no two processes ever built the same module.

- **Three modules, not two.** The book planned `Curve/{Form,Pencil}.lean`. The vocabulary
  shared with the Helton–Vinnikov subproject (`IsMonicTernaryForm`, `HyperbolicFamily`,
  `SplitsIntoLines`) is split off into `Curve/TernaryForm.lean`, which imports
  `Polynomial/RootVector` and Mathlib's `MvPolynomial.Homogeneous` and nothing about the
  convolution; `HeltonVinnikov/Statement.lean` imports exactly that module. This keeps the
  subproject's import of the main library to the foundational layer, as the import-direction
  rule asks.
- **`IsMonicTernaryForm.homogeneous` indexed by the coefficient index, for every `m`.** The
  book's first draft had `∀ k ≤ n, ∃ P, P.IsHomogeneous k ∧ … coeff (n - k) …`. The Lean field
  is `∀ m, ∃ P, P.IsHomogeneous (n - m) ∧ ∀ y t, (h y t).coeff m = eval ![y, t] P`: for `m > n`
  the coefficient is `0`, which is homogeneous of degree `0`, so the field is unconditional; a
  consumer `choose`s a total function with no side condition and no truncated subtraction in
  the coefficient index. Recorded in the book's assumption box (ch. 14 §14.2.1) and the new
  `ms:ternary` box, as the rule for changing the interface requires. The `natDegree` field is
  still needed: homogeneity of degree `0` for `m > n` only says the coefficient is constant.
- **`SplitsIntoLines` moved down** from the planned `Curve/Defect.lean` (chapter 6) to
  `TernaryForm.lean`, with an explicit `n` argument (the book's listing had it implicit through
  `γ z : Fin n → ℝ`, which does not elaborate as a `def`) and defined with
  `rootPoly (y • γ + t • z)` instead of `∏ i, (X - C (y * γ i + t * z i))`: it is a predicate on
  families alone, needed by chapter 6 and by `HeltonVinnikov/Easy.lean`, and "the output roots
  are `yγᵢ + tzᵢ`" is then literally the definition. The chapter-6 box was updated.
- **Matrix lemmas about Mathlib's objects only are in `ToMathlib/`**, four new modules
  mirroring their destinations, per the rule of `records/20260917_053415`; the book's `ms:trace`
  box had planned three of them in `Pencil.lean`. `Pencil.lean` only translates into the
  project's vocabulary (`sortedRoots`, `offDiagEnergy`). One of them is more general than
  needed: `trace (A ^ k) = ∑ μᵢ ^ k` for every `k` (Mathlib has `k = 1`), same proof.
- **Ordered orthogonal diagonalisation** (`Matrix.IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone`):
  the book's leannote said "the existence of some `U` is the spectral theorem; that it can be
  taken ordered is a permutation of columns". It is now a lemma: Mathlib's
  `eigenvectorUnitary` (with `star = ᵀ` over `ℝ`), the eigenvalues sorted with `Tuple.sort`,
  the columns of `U` permuted by `submatrix id σ`; `submatrix_one_equiv` and
  `submatrix_diagonal_equiv` do the rest. Chapter 6 can supply `(U, γ)` for any symmetric `A`
  without touching Mathlib's `eigenvalues₀`. It gives `Monotone γ` only; the `StrictMono γ`
  of `hasDerivAt_sortedRoots_charpoly_add_smul` is the extra fact that the eigenvalues are
  distinct, which chapter 6 gets from the simplicity of the output, not from this lemma.
- **Minimal hypotheses.** `hasDerivAt_sortedRoots_charpoly_add_smul` needs neither `A.IsSymm`
  nor `B.IsSymm` (the book's statement had both): `A = U (diagonal γ) Uᵀ` is symmetric by
  itself and `B` enters only through the linear term of a determinant. `curvePoly_smul` holds
  for every `c` (with `scaleRoots`; the first draft had `dilate n c` and `c ≠ 0`).
  `hyperbolicFamily_of_represents` does need both symmetries (real-rootedness of the fibers).
- **`curve`** is defined on Mathlib's `Projectivization ℝ (Fin 3 → ℝ)` by evaluating on the
  chosen representative `P.rep`; `mem_curve_mk` transfers to any homogeneous coordinates via
  `Projectivization.exists_smul_eq_mk_rep` and `curvePoly_smul` + `scaleRoots_eval_mul`. The
  book had left the shape open until the geometry chapter; the set is not used before then.
- **Homogeneity of the coefficients of `P_{yγ+tz}`** via `Multiset.prod_X_sub_C_coeff` and
  `Finset.esymm_map_val`: the witness is
  `C ((-1)^(n-m)) * ∑ S ∈ powersetCard (n-m) univ, ∏ i ∈ S, (C (γ i) * X 0 + C (z i) * X 1)`,
  homogeneous by `IsHomogeneous.sum/prod/C_mul` and `isHomogeneous_C_mul_X`. For `curvePoly`
  the coefficient formula `coeff_conv` gives a sum over the antidiagonal of products of
  witnesses, homogeneous of degree `i + j = k`. (An induction on `n` through `rootPoly_succ`
  was considered and rejected: the witness for `m = n + 1` would be a polynomial that vanishes
  everywhere without being syntactically `0`.)
- **Eigenvalue velocity route** as the book's Proposition `prop:eigen-velocity`:
  `hasDerivAt_sortedRoots` (k = ω; coefficients analytic in `t` because
  `(A + t • B).charpoly` is the specialisation at `t` of the charpoly of `A + X • B` over
  `ℝ[X]`, `Matrix.charpoly_add_smul_eq_map`, then `Polynomial.contDiff_aeval`); the fiber at
  `t = 0` is `rootPoly γ` (`charpoly_mul_comm`, `charpoly_diagonal`), simple since `γ` is
  strictly monotone; the numerator `∂ₜ det(xI - A - tB)` at `(γᵢ, 0)` is the linear term of
  `det (diagonal (C (γᵢ - γ)) + X • (-(UᵀBU)).map C)`, computed by the Leibniz expansion in
  `ToMathlib/` (`Matrix.coeff_one_det_diagonal_add_X_smul`: non-identity permutations move two
  indices, so their terms are divisible by `X²`; Mathlib's `coeff_det_one_add_X_smul_one` is
  the case `D = I` and cannot be applied when a diagonal entry vanishes); the denominator is
  `eval_derivative_rootPoly`.

## Book

- Chapter 5: new box `ms:ternary` (§5.1.2) with the shape remarks; `ms:curvepoly` (new
  listing, `curve` shape, `curvePoly_smul` without `c ≠ 0`), `ms:hyperbolic`, `ms:pencil`,
  `ms:eigvelocity` (dropped symmetries, where the ToMathlib lemmas enter), `ms:trace` (lemmas
  moved to `ToMathlib/`) all marked done; the leannote of §5.2.2 now names the ordered
  diagonalisation lemma; §5.2.3's closing paragraph corrected (the spectral theorem enters
  through `trace_pow`, not through `charpoly` of a diagonal matrix).
- Chapter 14 §14.2.1: the assumption box shows the Lean `IsMonicTernaryForm` and says where the
  two declarations live; a paragraph records the change of the `homogeneous` field.
- Chapter 6 `ms:defect-split`: `SplitsIntoLines` removed from the listing (now `ms:ternary`,
  with the `n` argument), deps and leannote updated.
- Chapter 1 §1.2.4 and Appendix A.2.1: `HeltonVinnikov/` declared; the assumption is stated in
  Lean; chapter 5 done; `ToMathlib/` fourteen modules, twenty-two lemmas.
- Chapter 2 §2.1.4 (`ms:tomathlib`): the seven new lemmas listed, the merge costs named.
- Appendix A.1.3: `Curve/TernaryForm.lean` row; `Form`, `Pencil`, `HeltonVinnikov/Statement`
  marked done; four `ToMathlib/` rows.
- The dependency figure (Fig. 1.1) has one node for the whole chapter, so no arrow changed.

## Mathlib lemmas found (at v4.33.1)

`Matrix.IsHermitian.splits_charpoly`, `.spectral_theorem` (via `conjStarAlgAut`, in namespace
`Unitary`), `.roots_charpoly_eq_eigenvalues`, `.eigenvectorUnitary`, `Matrix.isHermitian_iff_isSymm`,
`Matrix.UnitaryGroup.star_mul_self`, `Matrix.charpoly_map`, `Matrix.eval_charpoly`
(`M.charpoly.eval t = (scalar _ t - M).det`), `Matrix.charpoly_mul_comm`, `Matrix.charpoly_diagonal`,
`Matrix.charpoly_natDegree_eq_dim`, `Matrix.det_apply'`, `Matrix.mul_eq_one_comm`
(`Mathlib.LinearAlgebra.Matrix.NonsingularInverse`), `Matrix.trace_mul_cycle`,
`Matrix.smul_eq_mul_diagonal`, `Matrix.smul_one_eq_diagonal`, `Matrix.diagonal_sub`,
`Matrix.submatrix_mul`, `Matrix.submatrix_one_equiv`, `Matrix.submatrix_diagonal_equiv`,
`Matrix.transpose_submatrix`, `Matrix.conjTranspose_eq_transpose_of_trivial`,
`RCLike.ofReal_real_eq_id`, `Tuple.sort`, `Tuple.monotone_sort`, `Polynomial.contDiff_aeval`,
`Polynomial.coe_aeval_eq_eval`, `Polynomial.deriv`, `Polynomial.X_pow_dvd_iff`,
`Polynomial.coeff_zero_eq_eval_zero`, `Polynomial.coeff_derivative`, `RingHom.map_det`,
`RingHom.mapMatrix_apply`, `hasDerivAt_pi` (`Mathlib.Analysis.Calculus.Deriv.Prod`),
`Equiv.Perm.two_le_card_support_of_ne_one`, `Multiset.prod_X_sub_C_coeff`
(`Mathlib.RingTheory.Polynomial.Vieta`), `Finset.esymm_map_val`, `MvPolynomial.IsHomogeneous.sum/.prod/.C_mul/.add`,
`MvPolynomial.isHomogeneous_C_mul_X`, `MvPolynomial.isHomogeneous_zero`,
`Projectivization.exists_smul_eq_mk_rep`, `Polynomial.scaleRoots_eval_mul`,
`Finset.add_sum_erase`, `Finset.sum_eq_zero_iff_of_nonneg`, `Finset.sum_eq_multiset_sum`.

**Missing** (now in `ToMathlib/`): Jacobi's formula / the derivative of `det` at a non-invertible
point; `trace (Mᵀ * M) = ∑ Mᵢⱼ²` and its orthogonal invariance; `trace (A ^ k) = ∑ μᵢ ^ k` for
`k ≠ 1`; an ordered orthogonal diagonalisation; the charpoly of a pencil as a polynomial in the
parameter; the linear coefficient of a product of `C a + X * C b`. Also missing:
`Pi.single_ne_zero` for plain `Pi` (only `DFinsupp`/`Finsupp`/`PiLp`).

## Dead ends and pitfalls

- A first draft of the `rootPoly` homogeneity handled `n ≤ m` uniformly with `P = 0`, which is
  false at `m = n` (coefficient `1`); the split is `n < m` (zero) vs `m ≤ n` (esymm, which
  covers `m = n` as `esymm 0 = 1`).
- `Set.mem_setOf_eq` is deprecated at this Mathlib; `change` instead.
- A `(by simp)` for `Pi.single 0 1 ≠ 0` inside a statement gets stuck on metavariables; the
  lemma now takes the proof as a hypothesis.
- `ℙ` notation is scoped to `LinearAlgebra.Projectivization`; the modules write
  `Projectivization ℝ (Fin 3 → ℝ)`.
- `submatrix_mul_equiv` with `Equiv.refl` does not match `id` syntactically; use
  `submatrix_mul … Function.bijective_id`. Rewriting `A ↦ A.submatrix id id` needs `conv_lhs`
  because `hH.eigenvalues` depends on `A`.
- Unqualified `add_apply`/`smul_apply`/`neg_apply` are ambiguous with `Matrix.*` under
  `open Matrix`.
- `simp` with `mul_comm` plus `diagonal_apply` hit max recursion in the entrywise comparison of
  `eval_charpoly_add_smul`; the two `split_ifs` branches are closed by explicit `rw`.
- `X_pow_dvd_iff.1 … (by lia)` leaves the exponent a metavariable (`one_lt_two` instead).
- `← Multiset.map_map` needs the composite written as `(· ^ 2) ∘ f` (two `rfl` `have`s).
- `derivative_prod` was planned for the linear coefficient of a product; a direct `Finset`
  induction was shorter.

## Open `sorry`

`HeltonVinnikov/Statement.lean`: `heltonVinnikov` (the subproject; documented stub). No other.

## Invariants checked

No module of `FiniteFreeCurves/`, `Walsh/`, `Fujie/` or `ToMathlib/` imports
`HeltonVinnikov.Statement` (only the docstring of `Curve/TernaryForm.lean` names the
directory). `grep heltonVinnikov` outside `HeltonVinnikov/` returns nothing but the book and
records. `omega`/`grind` count 0.

## Next

Chapter 6 (`Curve/Defect.lean`): `exists_symm_pencil` (the consumer of `heltonVinnikov`,
supplying `isMonicTernaryForm_curvePoly` and `realRooted_curvePoly`), `defect`,
`defect_eq_offDiagEnergy` with `(U, γ)` from
`Matrix.IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone`, the splitting criterion,
then `Curve/Stam.lean`. The `jacobian` of `Score/RootMap.lean` and the velocity theorem of
`Pencil.lean` meet through `curvePoly_one_zero`/`Represents.charpoly_left` and the chain rule
along `t ↦ (α + t u, β + t v)`.

---

## Follow-up prompt: `/code-review xhigh --fix`

An adversarial review of the whole working tree, run as a forked agent at effort `xhigh` with
fixes applied, then a second pass by the lead over what the review had deliberately left alone.
The Lean was found mathematically sound; every finding was about a claim that was false, a name
that had drifted, or a declaration in the wrong file.

### Fixed by the review agent

| # | Finding | Fix |
|---|---|---|
| 1, 9 | `Pencil.lean`'s docstring claimed `hU`, `hdiag`, `hγ` can all be supplied for any symmetric `A`; `IsSymm.exists_transpose_mul_eq_one_and_diagonal_monotone` gives only `Monotone γ` | corrected in `Curve/Pencil.lean`, `ToMathlib/Analysis/Matrix/Spectrum.lean`, the leannote of book §5.2.2 and this record: `StrictMono γ` is the extra assumption that the eigenvalues are distinct, which Theorem 1.1 gets from simplicity of the output |
| 2 | the book planned `offDiagEnergy_eq_zero_iff` for `Curve/Defect.lean`, a name `Curve/Pencil.lean` had just taken with a different statement; `Defect.lean` must import `Pencil.lean`, so the declaration would have failed | the *planned* chapter-6 name is now `offDiagEnergy_eq_zero_iff_splitsIntoLines`; the written name is left alone |
| 4 | book still named `coeff_curvePoly_isHomogeneous`, renamed this session to `isMonicTernaryForm_curvePoly` | updated |
| 5 | three listings still applied `SplitsIntoLines` with one argument after it gained an explicit `n` (ch. 7 twice, ch. 14 once) | updated |
| 6 | the rewritten `ms:curvepoly` listing used the scoped `ℙ ℝ (Fin 3 → ℝ)`, which does not elaborate without `open scoped LinearAlgebra.Projectivization` — the very pitfall this session recorded | back to `Projectivization ℝ (Fin 3 → ℝ)`, as the Lean file has it |
| 10 | `ms:hv-easy`'s `\deps` still routed `SplitsIntoLines` through `ms:defect-split` | now `ms:ternary` |
| 11 | `SplitsIntoLines.hyperbolicFamily` proved monicity through the heavy `isMonicTernaryForm` | both halves now directly from `hγz` |
| 12, 13 | the `lia` census said "2 new"; there are 4 (two on each of two lines), and `CLAUDE.md` still said 162 | corrected to 4 new, 166 total, in both places |
| 14 | `IsMonicTernaryForm.natDegree_eq`'s docstring described a different statement | reworded |

### Fixed afterwards by the lead (the review reported these and left them)

The review judged them correct but deferred them as "a placement pass the project owner should
make deliberately". They are unambiguous consequences of the rules in `CLAUDE.md`, and the ripple
is mechanical, so they were done in the same session rather than left as known debt.

- **#8, the second copy of the subproject statement.** `heltonVinnikov`'s conclusion was
  `∀ y t, (y • A + t • B).charpoly = h y t`, a verbatim unfolding of `Represents A B h`, which
  lived in `Curve/Pencil.lean` — one layer above what the subproject may import. `Represents` and
  the four lemmas that only unfold it (`charpoly_left`, `charpoly_right`, `monic`, `natDegree`)
  moved down to `Curve/TernaryForm.lean`; `heltonVinnikov` now concludes
  `∃ A B, A.IsSymm ∧ B.IsSymm ∧ Represents A B h`. `hyperbolicFamily_of_represents`, which needs
  the spectral theorem, stayed in `Pencil.lean`. This is an interface change to a subproject
  statement, so it is recorded here and mirrored in the book's assumption box in the same
  session, as the rule requires. `TernaryForm.lean` gains one import,
  `Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff`; it still knows nothing about the convolution.
- **#3, project-free lemmas in a project file.** `trace_mul_self_eq_sum_sq` and
  `sum_sq_conj_orthogonal` (both unused so far, written for chapter 6) and
  `contDiff_coeff_charpoly_add_smul` name nothing of this project. They are now
  `Matrix.IsSymm.trace_mul_self` and `Matrix.sum_sq_apply_conj` in
  `ToMathlib/LinearAlgebra/Matrix/Trace.lean` (over a `Semiring` and a `CommRing`, index type
  arbitrary) and `Matrix.contDiff_coeff_charpoly_add_smul` in a new
  `ToMathlib/Analysis/Matrix/Charpoly.lean` (over any `NontriviallyNormedField`, any `WithTop ℕ∞`
  smoothness). Mathlib has no `Analysis/Matrix/Charpoly.lean`; the module docstring says that a
  new file is the right destination, because merging the lemma into
  `Analysis/Calculus/ContDiff/Polynomial.lean` would force a matrix import into a file about
  polynomials.
- **#7, a path that named the wrong destination.** `Polynomial.coeff_one_prod_C_add_X_mul_C` has
  no matrix in it but sat in `ToMathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean`; it moved to
  `ToMathlib/Algebra/Polynomial/Coeff.lean`. Its merge cost is now stated separately: the proof
  identifies the constant term of a product through `coeff_zero_eq_eval_zero` and `eval_prod`,
  which live in `Algebra/Polynomial/Eval/`, downstream of `Coeff.lean`.

Two more were found while doing this, which the review had not reported: the appendix A.1.3 row
for the spectrum module still said "increasing eigenvalues" (the review's #9 fix had reached only
the Lean docstring, the chapter-5 leannote and this record, not the appendix or the `ms:tomathlib`
status paragraph), and the opening paragraph of Appendix A.2.1 was still the chapter-4 text —
"as of `records/20260917_064020`", three chapters, eight `ToMathlib/` modules, "no `sorry`". Both
corrected.

### Left to the author

- **#15, the dependency figure.** `HeltonVinnikov/Statement.lean` now imports
  `Curve/TernaryForm.lean`, so Figure 1.1 arguably wants a `curve → hv` arrow; under the
  transitive reduction the figure claims to be, adding it means dropping `curve → defect`. A
  hand-drawn TikZ graph is the author's call.

### State after the follow-up

`lake build`: 3247 jobs, clean, the one documented `sorry` in `HeltonVinnikov/Statement.lean`.
Book: 142 pages, both guards passing, zero undefined references. `lia` 166 / `omega` 0 /
`grind` 0 (unchanged: no proof changed, only where declarations live). `ToMathlib/` is now
fifteen modules and twenty-six lemmas. No module of `FiniteFreeCurves/`, `Walsh/`, `Fujie/` or
`ToMathlib/` imports `HeltonVinnikov.Statement`. Nothing committed.

---

## Follow-up prompt: the `curve` to `hv` arrow in Figure 1.1

The one item the review pass had left to the author. Done in
`papers/chapter-1/section-3/subsection-1.tex`:

- **The arrow.** `\draw[arr] (curve) -- (hv);` added. It is correct under the figure's own
  convention ("an arrow points from a result to a result that uses it"): the subproject's
  statement is written in the curve chapter's vocabulary — `IsMonicTernaryForm` is its hypothesis
  and `Represents` its conclusion, both from `Curve/TernaryForm.lean` — so `HeltonVinnikov/`
  cannot be stated before Milestone `ms:ternary` is done. `ms:hv-easy`'s `\deps` line records the
  same edge.
- **`curve → defect` kept, not dropped.** The chain `curve → hv → defect` now implies it, so a
  strict transitive reduction would delete it. It stays: Theorem 1.1 uses chapter 5 directly and
  substantially (`curvePoly`, the eigenvalue velocity lemma, `offDiagEnergy`), whereas the arrow
  into the subproject records only that its statement borrows two predicates. Drawing the
  dependence of Theorem 1.1 on chapter 5 only through the assumption would read as though
  discharging the assumption removed it. This is the same kind of deliberate exception the figure
  already made for `walsh → conv`, which `walsh → fujie → conv` implies and which is kept because
  the two interfaces are the point of that node — but neither exception was stated anywhere. Both
  are now named, in the opening paragraph, in the conventions paragraph (now three conventions,
  not two) and in the caption.
- **A cycle avoided.** `ms:hv-easy`'s `\deps` still listed `ms:defect-split`, a *chapter 6*
  milestone, left over from when `SplitsIntoLines` was planned there; the review's fix had added
  `ms:ternary` beside it instead of replacing it. With the new `curve → hv` arrow that stale entry
  would have made the graph cyclic (`defect → hv → defect`). Dropped: the easy cases need
  `ms:ternary` and `ms:pencil` and nothing from chapter 6 — the splitting criterion is a
  *consumer* of the theorem, not an input to it.
- **Consistency.** The two `ms:hv-easy` listings stated their conclusion as the unfolded
  `∀ y t, (y • A + t • B).charpoly = h y t`; they now say `Represents A B h`, like the assumption
  box.

Book rebuilt: 142 pages, both guards passing, zero undefined references; the figure page was
rendered and checked by eye. No Lean file touched, so `lake build` is unchanged.

The chapter-5 work of this record was committed by the user as `f1e32c3 "Worked on Chapter 5."`
before this prompt; the figure change is uncommitted in the working tree.
