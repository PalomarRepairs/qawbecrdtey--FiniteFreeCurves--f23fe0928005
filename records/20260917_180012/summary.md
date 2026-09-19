# Session 20260917_180012 — Helton–Vinnikov: Milestone `ms:hv-irreducible`

## Prompt

"Let's work on `ms:hv-irreducible` now." (after a `/clear`)

## What was done

The first link of the Hanselka chain, the reduction of Hanselka's theorem to irreducible `f`
(his step (a)), is proved in a new module `HeltonVinnikov/Irreducible.lean`. It carries no
`sorry`: the reduction takes the irreducible case as an explicit hypothesis, and
`ms:hv-main` is to close `hanselka` by supplying that case. `hanselka` itself is unchanged and
is still the package's only `sorry`.

The milestone was small enough to be done by the lead alone; no workers were forked.

## The module `HeltonVinnikov/Irreducible.lean` (two declarations, namespace `HeltonVinnikov`)

- `hanselka_of_irreducible (H : ∀ {n} {f : ℝ[X][X]}, f.Monic → f.natDegree = n →
  RealRootedFamily f → Irreducible f → ∃ M, M.IsSymm ∧ M.charpoly = f) … : ∃ M, M.IsSymm ∧
  M.charpoly = f`. `Nat.strong_induction_on` generalising `f`; the cases `f = 1` (then `n = 0`,
  the empty matrix), `Irreducible f` (apply `H`), and reducible: Mathlib's
  `Polynomial.Monic.irreducible_iff_natDegree` (`Irreducible p ↔ p ≠ 1 ∧ ∀ f g, f.Monic →
  g.Monic → f * g = p → f.natDegree = 0 ∨ g.natDegree = 0`) negated and `push Not`-ed gives
  two monic factors of positive degree; `Monic.natDegree_mul`, `subst`, the block-sum lemma,
  with the real-rootedness of the factors from `RealRootedFamily.of_mul_left/right` of
  `Bivariate.lean`; both `lia` side goals are `a < a + b` with `b ≠ 0`.
- `hanselka_of_irreducible_ratFunc`: the same with the hypothesis
  `Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ)))`, which is the form Hanselka's proof
  needs (`L = ℝ(x)[t]/(f)` a field). One line from Gauss's lemma,
  `Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℝ)`.

## Added to `ToMathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean` (namespace `Matrix`)

- `exists_isSymm_charpoly_eq_mul {R} [CommRing R] {a b} {p q : R[X]}`: symmetric
  representations of sizes `a`, `b` give one of size `a + b` for `p * q`. The matrix is
  `reindex finSumFinEquiv finSumFinEquiv (fromBlocks M₁ 0 0 M₂)`; symmetry by
  `IsSymm.fromBlocks` + `IsSymm.submatrix` (reindex is a submatrix); charpoly by
  `charpoly_reindex` + `charpoly_fromBlocks_zero₁₂`.
- `exists_isSymm_charpoly_eq_one`: the empty matrix represents `1` (`det_isEmpty`).

`ToMathlib/` is now twenty modules, thirty-six lemmas.

## Design decisions

- **The irreducible case as a hypothesis, not a stub.** The alternative — a `sorry`-stubbed
  `hanselka_irreducible` in a planned `Main.lean` with `hanselka` derived from it — would move
  the package's `sorry` rather than reduce it and would create a second stubbed statement.
  Stating the reduction as `hanselka_of_irreducible H` keeps `hanselka` the unique assumption
  and lets `ms:hv-main` close it in one `exact`.
- **Gauss's lemma is not part of the reduction.** The book's box had said the milestone "needs
  Gauss's lemma for `ℝ[x][t]`"; it does not — the induction produces `Irreducible f` in
  `ℝ[X][X]` directly. Gauss's lemma is only what converts that to irreducibility over `ℝ(x)`,
  and that conversion is provided as the separate corollary `hanselka_of_irreducible_ratFunc`.
  The box was rewritten to say so.

## Code review (`/code-review high HeltonVinnikov/Irreducible.lean`), all findings applied

No correctness findings. Five reuse/placement findings, each a consequence of `CLAUDE.md`:

1. The first draft had a 25-line helper `Monic.exists_monic_mul_monic_of_not_irreducible`
   (via `irreducible_or_factor`, `leadingCoeff_mul`, `monic_C_mul_of_mul_leadingCoeff_eq_one`,
   `natDegree_C_mul_eq_of_mul_eq_one`, `eq_C_of_natDegree_eq_zero`, `IsUnit.of_mul_eq_one`,
   `isUnit_C`) that restated Mathlib's `Polynomial.Monic.irreducible_iff_natDegree` under
   *stronger* hypotheses. Deleted; the reducible branch now uses the Mathlib iff.
2. The block-sum lemma and the empty-matrix lemma were facts about Mathlib's objects living in
   the subproject. Moved to `ToMathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`, namespace
   `Matrix`, renamed `exists_isSymm_charpoly_eq_mul` / `_eq_one`.
3. Declaring `theorem Monic.…` inside `namespace HeltonVinnikov` had created a spurious
   `HeltonVinnikov.Monic` namespace (dot notation on `hf : f.Monic` would not resolve). Moot
   after (1).
4. `Mathlib.RingTheory.DedekindDomain.Basic` had been imported only to synthesise
   `IsIntegrallyClosed ℝ[X]`; replaced by the lighter `Mathlib.Algebra.GCDMonoid.IntegrallyClosed`
   (`GCDMonoid.toIsIntegrallyClosed`), which suffices on its own (checked in a scratch file).
5. `CLAUDE.md` still listed `ms:hv-irreducible` among the planned milestones; fixed.

## Mathlib names confirmed (pinned `v4.33.1`)

`Polynomial.Monic.irreducible_iff_natDegree` (`Mathlib/Algebra/Polynomial/Monic.lean`, over
`[CommSemiring R] [NoZeroDivisors R]`; the lemma the first draft had rebuilt),
(used in the deleted draft only:) `irreducible_or_factor` (`Mathlib/Algebra/Group/Irreducible/Defs.lean`: `¬IsUnit p →
Irreducible p ∨ ∃ a b, ¬IsUnit a ∧ ¬IsUnit b ∧ p = a * b`), `Polynomial.leadingCoeff_mul`
(unconditional, `Degree/Operations.lean`, needs `NoZeroDivisors`),
`Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (hp : b * p.leadingCoeff = 1)`,
`Polynomial.natDegree_C_mul_eq_of_mul_eq_one (au : ai * a = 1)`, `Polynomial.Monic.isUnit_iff`,
`Polynomial.Monic.natDegree_mul`, `Polynomial.eq_C_of_natDegree_eq_zero`,
`Polynomial.coeff_natDegree`, `Polynomial.isUnit_C`, `IsUnit.of_mul_eq_one (b) (h : a * b = 1)`
(takes `[IsDedekindFiniteMonoid M]`, satisfied by commutative monoids),
`Matrix.charpoly_fromBlocks_zero₁₂` (a `simp` lemma with implicit blocks),
`Matrix.charpoly_reindex (e) (M)`, `Matrix.IsSymm.fromBlocks (hA) (hBC : Bᵀ = C) (hD)`,
`Matrix.IsSymm.submatrix`, `Matrix.isSymm_zero`, `Matrix.det_isEmpty`, `finSumFinEquiv`,
`Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map [IsIntegrallyClosed R]`
(`Mathlib/RingTheory/Polynomial/GaussLemma.lean`), `RatFunc.instIsFractionRing` (the notation
`K⟮X⟯` in `Mathlib/FieldTheory/RatFunc/Basic.lean` is `RatFunc K`).

## Mathlib names that do not exist / pitfalls

- `isUnit_of_mul_eq_one` does not exist; the lemma is `IsUnit.of_mul_eq_one`.
- `Polynomial.Monic.natDegree_eq_zero_iff_eq_one` does not exist; `Monic.natDegree_eq_zero :
  p.natDegree = 0 ↔ p = 1` does (the proof avoided it, using `Monic.isUnit_iff` for the `f = 1`
  split and `eq_C_of_natDegree_eq_zero` for the factors).
- `IsIntegrallyClosed ℝ[X]` is **not** found through `GaussLemma.lean`'s own imports; it needs
  `Mathlib.Algebra.GCDMonoid.IntegrallyClosed` (`GCDMonoid.toIsIntegrallyClosed`; the file
  imports this) or `Mathlib.RingTheory.DedekindDomain.Basic` (PID ⟹ Dedekind ⟹ integrally
  closed).
- Scratch-file check of the instance failed with `failed to synthesize Semiring ℝ` until
  `Mathlib.Data.Real.Basic` was imported — the scratch file, unlike the module, does not see `ℝ`
  through `FiniteFreeCurves.Polynomial.RealRooted`.

## Build

- `lake build`: success, 3274 jobs, the single warning being the documented `sorry` in
  `HeltonVinnikov/Hanselka.lean:57`. `HeltonVinnikov/Irreducible.lean` compiles with no
  warnings (one long-line linter hit in the module docstring, fixed).
- `HeltonVinnikov.lean` now imports six modules; `ToMathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean`
  grew by two lemmas (no new `ToMathlib` module).
- Book: see below.

## Book

- `chapter-14/section-3/subsection-4.tex`: the `ms:hv-irreducible` box rewritten with the Lean
  statement of `hanselka_of_irreducible`, the proof route, the correction about Gauss's lemma,
  and `\statusdone{…}{records/20260917_180012}`.
- `chapter-14/section-2/subsection-3.tex`: "the next milestone is `ms:hv-irreducible`" →
  done; the three `\deps{--}` milestones (`ms:hv-sylvester`, `ms:hv-codifferent`,
  `ms:hv-harder`) are what remain before the deep input.
- `chapter-14/section-3/subsection-2.tex`: pointer to the milestone where the proof sketch
  assumes `f` irreducible.
- `chapter-A/section-1/subsection-3.tex` (file table): `Irreducible.lean` marked done.
- `chapter-A/section-2/subsection-1.tex` (status table): `HeltonVinnikov/` has six modules;
  `ToMathlib/` thirty-six lemmas.
- Pitfall: `\lean{}` is `\path`, so underscores inside it must be written bare
  (`\lean{hanselka_of_irreducible}`); `\_` prints a literal backslash. Caught by rendering the
  page (`gs -sDEVICE=png16m -r110 -dFirstPage=134 -dLastPage=134`; the PDF page index is the
  printed page number plus 8).
- `make` in `papers/`: builds, both guards pass (`check-listings`, `check-glyphs`).

## Open `sorry`s

One, unchanged: `HeltonVinnikov.hanselka` (`HeltonVinnikov/Hanselka.lean`).

## Next

The remaining chain has three milestones with no dependencies — `ms:hv-sylvester` (signature
of the trace form; the piece most likely wanted upstream), `ms:hv-codifferent` (Bender's
lemma; best Mathlib support), `ms:hv-harder` (Harder–Djoković) — followed by
`ms:hv-unramified` (needs Newton–Puiseux) and `ms:hv-classgroup` (needs Jacobians), then
`ms:hv-main`. Any of the first three can be next.

## Follow-up prompt: `ms:hv-sylvester`

Prompt (same session, after `/compact`): "Let's work on `ms:hv-sylvester` now."

### What was done

Hanselka's Lemma 1.1 (Sylvester's theorem on the signature of the trace form) and his
Corollary 3.1 (real rooted at a point of the real spectrum iff the trace form is positive
semidefinite there), formalized over `ℝ` and at the real points of `ℝ[x]`, which is all the
subproject needs. Hanselka's paper was fetched again (arXiv:1610.06634, HTML) to pin down the
exact statements and the one place the main proof uses positivity: §5, "These must be positive
as follows easily from Sylvester's Lemma 1.1 since `c` is a sum of squares". The paper gives no
proof of Lemma 1.1 ("well-known classical") and states only the signature, not the rank.

Design: the theorem is about Mathlib's objects (`Algebra.traceForm ℝ (AdjoinRoot f)`,
`QuadraticForm.sigPos`/`sigNeg`), so it lives in `ToMathlib/`; `HeltonVinnikov/Sylvester.lean`
states only Corollary 3.1 in the subproject's vocabulary. Method: spec first (all statements
typechecked with `sorry` in a scratch file), then two forked workers on the ToMathlib
ingredients while the main session proved Sylvester against the sorried statements in a scratch
file, then assembled.

### New modules

`ToMathlib/RingTheory/AdjoinRoot.lean` (namespace `AdjoinRoot`):
* `equivProdOfIsCoprime (h : IsCoprime p q) : AdjoinRoot (p * q) ≃ₐ[R] AdjoinRoot p × AdjoinRoot q`
  and `equivProdOfIsCoprime_mk` (`= (mk p g, mk q g)`); `Ideal.quotEquivOfEq` along
  `span {p*q} = span {p} ⊓ span {q}` composed with `Ideal.quotientInfEquivQuotientProd`, made an
  `AlgEquiv` by `AlgEquiv.ofRingEquiv`; both `commutes'` and `_mk` are `rfl`.

`ToMathlib/RingTheory/Trace/Basic.lean` (namespace `AdjoinRoot`, `[CommRing R]` unless said):
* `trace_mk_eq_sum_coeff (hf : f.Monic) (g) : trace R (AdjoinRoot f) (mk f g) = ∑ j ∈ range f.natDegree, ((g * X ^ j) %ₘ f).coeff j`
  (the multiplication matrix in the power basis: `Algebra.trace_eq_matrix_trace`,
  `leftMulMatrix_eq_repr_mul`, `powerBasisAux'_repr_apply_to_fun`, `modByMonicHom_mk`).
* `map_trace_mk (φ : R →+* S) (hf) (g) : φ (trace R (AdjoinRoot f) (mk f g)) = trace S (AdjoinRoot (f.map φ)) (mk _ (g.map φ))`
  (base change; both sides by the formula above and `Polynomial.map_modByMonic`).
* `trace_mk_X_sub_C_pow [IsReduced R] (a) (m) (g) : trace R (AdjoinRoot ((X - C a) ^ m)) (mk _ g) = m • g.eval a`
  (`nontriviality R`; `g = C (g.eval a) + (X - C a) * h`; `mk (X - C a)` nilpotent;
  `Algebra.isNilpotent_trace_of_isNilpotent`; `Algebra.trace_algebraMap` with `finrank = m`).
* `trace_mk_eq_sum_roots [Field K] (hf : f.Monic) (hs : f.Splits) (g) : trace K (AdjoinRoot f) (mk f g) = (f.roots.map fun z ↦ g.eval z).sum`
  (strong induction on the degree; split off `(X - C z) ^ rootMultiplicity z f` with
  `exists_eq_pow_rootMultiplicity_mul_and_not_dvd`, coprime by `Irreducible.coprime_iff_not_dvd`
  + `IsCoprime.pow_left`, transport along `equivProdOfIsCoprime` with `Algebra.trace_eq_of_algEquiv`,
  `Algebra.trace_prod_apply`).
* `algebraMap_trace_mk_eq_sum_aroots [Field K] [Field F] [Algebra K F] (hf) (hs : (f.map _).Splits) (g) : algebraMap K F (trace K (AdjoinRoot f) (mk f g)) = ((f.aroots F).map fun z ↦ aeval z g).sum`
  — the generalisation of `PowerBasis.trace_gen_eq_sum_roots` from `g = X` to every `g`.

`ToMathlib/Analysis/Complex/Polynomial/Basic.lean` (namespace `Polynomial`, `f : ℝ[X]`):
* `conj_mem_aroots (hz : z ∈ f.aroots ℂ) : conj z ∈ f.aroots ℂ` (`aeval_conj`), and
  `conj_mem_toFinset_aroots` for the finset of distinct roots.
* `splits_iff_forall_aroots_im_eq_zero : f.Splits ↔ ∀ z ∈ f.aroots ℂ, z.im = 0`, no hypothesis
  (→ `roots_map_of_injective_of_card_eq_natDegree`; ← `splits_iff_exists_multiset` with the
  multiset `(f.aroots ℂ).map re`, `Splits.eq_prod_roots` over `ℂ`,
  `leadingCoeff_map_of_injective`, `Polynomial.map_injective`).
* `exists_aeval_eq_of_conj_mem (hS : ∀ z ∈ S, conj z ∈ S) (hr : ∀ z ∈ S, r (conj z) = conj (r z)) : ∃ p : ℝ[X], ∀ z ∈ S, aeval z p = r z`
  (real Lagrange interpolation: the complex interpolant `Lagrange.interpolate S id r` is fixed
  by `conj` by uniqueness, `Lagrange.eq_interpolate_of_eval_eq`, so its coefficients are real,
  `Complex.conj_eq_iff_real` + `Polynomial.mem_map_range`).

`ToMathlib/LinearAlgebra/QuadraticForm/Signature.lean` (namespace `QuadraticForm`, ordered field,
finite-dimensional):
* `sigNeg_eq_zero_iff : sigNeg Q = 0 ↔ ∀ x, 0 ≤ Q x`; `sigPos_eq_finrank_iff : sigPos Q = finrank 𝕜 M ↔ Q.PosDef`.
* `sigPos_le_card_of_ker_nonpos (φ : M →ₗ[𝕜] ι → 𝕜) (h : ∀ x ∈ ker φ, Q x ≤ 0) : sigPos Q ≤ card ι`
  and `card_le_sigPos_of_pos (e : ι → M) (h : ∀ a ≠ 0, 0 < Q (∑ i, a i • e i)) : card ι ≤ sigPos Q`
  — the two shapes in which the Sylvester proof bounds the inertia (added by the code review,
  which found the four bound proofs to be copies of these two skeletons).
* A first draft had `sigNeg_eq_sigPos_neg : sigNeg Q = sigPos (-Q)`, restating Mathlib's
  definition because `sigNeg` is not `@[expose]`d (from a `module` file neither `unfold sigNeg`
  nor `change` works, though both do in a non-`module` scratch file importing `Mathlib`). The
  code review found that Mathlib exports exactly this equation, `QuadraticForm.sigPos_neg`
  (its source comment: "`by` needed since def not exposed"); the duplicate was removed.

`ToMathlib/RingTheory/Trace/Signature.lean` (namespace `AdjoinRoot`, `f : ℝ[X]`, `hf : f.Monic`):
* `evalRoot (z : (f.aroots ℂ).toFinset) : AdjoinRoot f →ₐ[ℝ] ℂ` (`liftAlgHom`), `evalRoot_mk`
  (`rfl`), `evalRoot_conj`.
* `traceForm_apply_self : traceForm ℝ (AdjoinRoot f) x x = ∑ z : S, count z • ((evalRoot z x).re ^ 2 - (evalRoot z x).im ^ 2)`
  (real part of the trace formula; `Finset.sum_multiset_map_count`, `Complex.re_sum`).
* the four bounds `sigPos_traceForm_le`, `le_sigPos_traceForm`, `sigNeg_traceForm_le`,
  `le_sigNeg_traceForm`: upper bounds by `sigPos_le_card_of_ker_nonpos` applied to
  `LinearMap.pi` of `Complex.reLm ∘ₗ evalRoot z` (resp. `imLm`); lower bounds by
  `card_le_sigPos_of_pos` applied to the interpolants (`1` at `z` and `conj z`, resp. `I` at `z`
  and `-I` at `conj z`, `0` elsewhere); the negative-index versions through
  `QuadraticForm.sigPos_neg`.
* `sigPos_traceForm : sigPos Q = #{z ∈ S | 0 ≤ z.im}`, `sigNeg_traceForm : sigNeg Q = #{z ∈ S | 0 < z.im}`,
  `card_filter_aroots_im_eq_zero` (real complex roots ↔ real roots, `Finset.card_image_of_injective`; no hypothesis),
  `card_filter_aroots_im_neg` (conjugation, `Finset.card_nbij'`),
  `sigPos_traceForm_eq_sigNeg_add_card : sigPos Q = sigNeg Q + f.roots.toFinset.card` (**Lemma 1.1**),
  `sigPos_add_sigNeg_traceForm : sigPos Q + sigNeg Q = (f.aroots ℂ).toFinset.card` (rank),
  `traceForm_nonneg_iff_splits : (∀ x, 0 ≤ traceForm ℝ (AdjoinRoot f) x x) ↔ f.Splits` (**Corollary 3.1**),
  `traceForm_posDef_iff : Q.PosDef ↔ f.Splits ∧ f.roots.Nodup`.

`HeltonVinnikov/Sylvester.lean` (namespace `HeltonVinnikov`):
* `realRooted_iff_traceForm_nonneg (hf : f.Monic) : RealRooted f ↔ ∀ x, 0 ≤ Algebra.traceForm ℝ (AdjoinRoot f) x x`.
* `realRootedFamily_iff_eval_trace_nonneg {f : ℝ[X][X]} (hf : f.Monic) : RealRootedFamily f ↔ ∀ (a : ℝ) (g : ℝ[X][X]), 0 ≤ (Algebra.trace ℝ[X] (AdjoinRoot f) (mk f g * mk f g)).eval a`
  — `map_trace_mk (evalRingHom a)` identifies the trace form at `a` with that of the fiber
  `ℝ[t]/(f(a,t))`; the converse lifts `g' : ℝ[X]` to `g'.map C`.

Wired into `ToMathlib.lean` (imports kept alphabetical) and `HeltonVinnikov.lean`.

### Design decisions

* Only `ℝ` and the real points of `ℝ[x]`. Hanselka's Lemma 1.1 is over an arbitrary ordered
  field with values in the real closure and Corollary 3.1 is at a point of the real spectrum;
  Mathlib has neither real closures nor `Sper`. The book's box says so.
* `sigPos`/`sigNeg` are computed by bounding subspaces, not by an orthogonal basis; Mathlib's
  `Signature.lean` (`sigPos_add_finrank_le_of_nonpos`, `le_sigPos_of_posDef`) is designed for
  exactly that and it avoids `QuadraticMap.Equivalent`.
* The trace formula is proved by CRT + nilpotents rather than by triangularisation or
  spectral mapping for `charpoly`, neither of which Mathlib has with multiplicities.
* `traceForm_posDef_iff` was added though nothing downstream needs it: it is the book's
  "constant-coefficient model" of Hanselka's theorem.

### Code review (`/code-review high` on the six files), all findings applied

1. `sigNeg_eq_sigPos_neg` duplicated Mathlib's `QuadraticForm.sigPos_neg` — removed, callers
   use `← sigPos_neg`.
2. The book's `ms:hv-sylvester` box was still `\statusplanned` when the review ran (the book
   edits landed after it was launched) — done in this session, see "Book".
3. The five new `ToMathlib/` modules were missing from the file table in Appendix A.1.3 — added.
4. `splits_iff_forall_aroots_im_eq_zero` had a needless `Monic` hypothesis — removed
   (`Splits.eq_prod_roots` and `leadingCoeff_map_of_injective` instead of the monic version).
5. `card_filter_aroots_im_eq_zero` had a needless `Monic` hypothesis — removed (`mem_roots'`,
   `mem_aroots` both carry `≠ 0`).
6. `trace_mk_X_sub_C_pow` assumed `[Nontrivial R]` only for `PowerBasis.finrank` — removed,
   `nontriviality R` discharges the trivial ring.
7. The four bound proofs were copies of two skeletons — factored into
   `QuadraticForm.sigPos_le_card_of_ker_nonpos` and `card_le_sigPos_of_pos` (general, in the
   QuadraticForm module); each bound is now the value computation only.
8. `conj z ∈ (f.aroots ℂ).toFinset` was re-derived eight times — `Polynomial.conj_mem_toFinset_aroots`.
9. `card_filter_aroots_im_neg` had byte-identical bullets — one `hmem` for both `MapsTo` goals.
10. No session record mentioned the Sylvester work — this section (written after the review
    was launched).

### Mathlib names confirmed (pinned `v4.33.1`)

`Polynomial.aeval_conj` (`Mathlib/Analysis/RCLike/Lemmas.lean`), `Polynomial.mem_aroots`,
`Polynomial.aroots_def`, `AdjoinRoot.liftAlgHom` (+ `coe_liftAlgHom`, `lift_mk`),
`AdjoinRoot.induction_on`, `Finset.sum_multiset_map_count` (the `to_additive` of
`prod_multiset_map_count`), `Finset.sum_coe_sort`, `Complex.re_sum`, `Complex.coe_algebraMap`,
`Complex.reLm_coe`/`imLm_coe`, `Complex.mul_I_re`/`mul_I_im`, `Complex.conj_eq_iff_im`,
`Complex.conj_eq_iff_real`, `QuadraticForm.sigPos_add_finrank_le_of_nonpos`, `le_sigPos_of_posDef`,
`le_sigNeg_of_negDef`, `sigPos_isGreatest`, `sigNeg_isGreatest`,
`exists_finrank_eq_sigPos_and_posDef`, `sigPos_le_finrank`, `QuadraticMap.restrict_apply`,
`LinearMap.BilinMap.toQuadraticMap_apply`, `Algebra.traceForm_apply`,
`LinearMap.finrank_range_add_finrank_ker`, `Module.finrank_fintype_fun_eq_card`,
`Submodule.finrank_le`, `finrank_span_eq_card`, `Fintype.linearIndependent_iff`,
`Submodule.mem_span_range_iff_exists_fun` (takes `R` explicitly), `Finset.card_nbij'`,
`Finset.card_filter_add_card_filter_not`, `Finset.card_filter_eq_iff`, `Finset.filter_eq_empty_iff`,
`Finset.filter_true_of_mem`, `Multiset.toFinset_card_le`, `Multiset.toFinset_card_of_nodup`,
`Multiset.toFinset_card_eq_card_iff_nodup`, `Multiset.Nodup.of_map`, `Multiset.Nodup.map`,
`Multiset.count_pos`, `Polynomial.splits_iff_card_roots`, `Polynomial.splits_iff_exists_multiset`,
`Polynomial.Splits.eq_prod_roots_of_monic`, `Polynomial.Splits.of_dvd`,
`Polynomial.roots_map_of_injective_of_card_eq_natDegree`, `Polynomial.map_multiset_prod`,
`Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval`, `Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd`,
`Polynomial.X_sub_C_dvd_sub_C_eval`, `Irreducible.coprime_iff_not_dvd`, `IsCoprime.pow_left`,
`Polynomial.map_modByMonic`, `Polynomial.Monic.natDegree_map`, `Monic.natDegree_pow`,
`Monic.natDegree_eq_zero`, `Monic.of_mul_monic_left`, `Monic.free_adjoinRoot`/`finite_adjoinRoot`,
`PowerBasis.finrank`, `AdjoinRoot.powerBasis'_dim`/`powerBasis'_gen`, `powerBasisAux'_repr_apply_to_fun`,
`Algebra.trace_eq_matrix_trace`, `Algebra.leftMulMatrix_eq_repr_mul`, `Algebra.trace_algebraMap`,
`Algebra.trace_eq_of_algEquiv`, `Algebra.trace_prod_apply`, `Algebra.isNilpotent_trace_of_isNilpotent`,
`Commute.isNilpotent_mul_right`, `IsNilpotent.eq_zero`, `Ideal.quotEquivOfEq`,
`Ideal.quotientInfEquivQuotientProd`, `Ideal.mul_eq_inf_of_isCoprime`, `Ideal.isCoprime_span_singleton_iff`,
`Ideal.span_singleton_mul_span_singleton`, `AlgEquiv.ofRingEquiv`, `Lagrange.interpolate`,
`Lagrange.eval_interpolate_at_node`, `Lagrange.degree_interpolate_lt`, `Lagrange.eq_interpolate_of_eval_eq`
(value function explicit in all three), `Polynomial.eval₂_at_apply`, `Polynomial.mem_map_range`,
`IsAlgClosed.splits`, `sq_pos_iff`, `QuadraticForm.sigPos_neg` (found by the review),
`Polynomial.leadingCoeff_map_of_injective`, `Polynomial.Splits.eq_prod_roots`, `Polynomial.mem_roots'`.

### Searched for and missing / pitfalls

* Mathlib has **no** trace formula for `AdjoinRoot f` beyond `PowerBasis.trace_gen_eq_sum_roots`
  (generator only, fields only), no CRT for `AdjoinRoot`, no signature of a trace form, no
  "PSD ↔ sigNeg = 0", no real interpolation; all written here.
* `AdjoinRoot.liftHom` does not exist at this version; the algebra-hom lift is
  `AdjoinRoot.liftAlgHom f (Algebra.ofId R S) x (h : f.eval₂ _ x = 0)`; its evaluation on
  `mk f g` is `rfl` with `aeval`.
* **Module system:** a Mathlib `def` in a `public section` without `@[expose]` (`sigNeg`) cannot
  be unfolded from a `module` file (`unfold`, `change`, `rfl` all fail), although it can from
  a plain `import Mathlib` scratch file; scratch files are not a faithful test for this.
  Mathlib exports the defining equation as a lemma (`sigPos_neg`) precisely for this reason:
  look for it before restating anything.
* `Polynomial.mem_aroots` is stated with `aeval`; `AdjoinRoot.liftAlgHom` wants `eval₂` of the
  coerced `Algebra.ofId`: a `by rwa [aeval_def] at this` proof term leaves the *stated* type
  syntactically different, and then `rw [coe_liftAlgHom]` fails with "motive is not
  type-correct" — pass the proof term directly (it is accepted up to defeq) and prove the
  evaluation lemma by `rfl`.
* `Complex.reLm_apply`/`imLm_apply` do not exist; the simp lemmas are `reLm_coe`/`imLm_coe`.
* `Complex.conj_eq_iff_eq` does not exist; `conj w = z ↔ w = conj z` is two `rw [Complex.conj_conj]`.
* `push_cast` does not move `((↑) : ℝ → ℂ)` through an `if`; rewrite with `Complex.ofReal_sum`,
  `Complex.ofReal_mul` and `split_ifs` instead.
* `Finset.sum_ite_eq` vs `sum_ite_eq'`: the primed one is `if x = a`, the unprimed `if a = x`.
* `positivity` cannot use a hypothesis `a ≠ 0` for `0 < a ^ 2`: `sq_pos_iff.2`.
* `AdjoinRoot.powerBasis'_basis` is not generated by `@[simps]`; go through
  `PowerBasis.basis_eq_pow` and `powerBasisAux'_repr_apply_to_fun`.
* `Ideal.inf_eq_mul_of_isCoprime` is deprecated (flipped) for `Ideal.mul_eq_inf_of_isCoprime`;
  `Monic.natDegree_eq_zero_iff_eq_one` does not exist (it is `Monic.natDegree_eq_zero`);
  `QuadraticMap.neg_apply` is deprecated, the root `neg_apply` works.
* `roots_one` produces `∅`, not `0`, so `Multiset.map_zero` does not fire; `rfl` closes it.
* After `rw [RingEquiv.trans_apply]` on `AdjoinRoot`/`R[X] ⧸ span` equivalences the goal is
  "not type-correct under implicit transparency"; `rfl` proves the `commutes'` field and the
  `_mk` lemma directly.
* `generalize f.rootMultiplicity z = m at h₁ h₂` before `subst` is what lets `f` be substituted
  with the multiplicity a plain variable.
* The `haveI` linter fires on `haveI : FiniteDimensional ℝ _ := …` (a Prop): use `have`.
* `omit [IsStrictOrderedRing 𝕜] in` for the two lemmas of the QuadraticForm module that do not
  use the order.

### Build

`lake build`: success, 3290 jobs, the only warning the documented `sorry` of
`HeltonVinnikov/Hanselka.lean`. `make` in `papers/`: builds, both guards pass; pages 134–135 of
the PDF (printed 126–127) rendered and checked.

### Book

* §14.3.4, `ms:hv-sylvester` box: rewritten with the two `lstlisting`s (Sylvester's `sigPos`/
  `sigNeg` in `ToMathlib/`, Corollary 3.1 in `HeltonVinnikov/Sylvester.lean`), the proof route,
  what is in `ToMathlib/`, the note that Hanselka's general ordered-field/real-spectrum
  statement is not formalized, `\statusdone{…}{records/20260917_180012}`.
* §14.2.3: Sylvester done; the two independent developments left are `ms:hv-codifferent`,
  `ms:hv-harder`. §14.3.2: pointer to the milestone where Sylvester enters the proof.
* §2.1.4 `ms:tomathlib` narrative: the two lemmas of the first part of this session and the
  twenty-seven declarations of this part, with the merge costs.
* A.1.3 file tables: `Sylvester.lean` done; the five new `ToMathlib/` modules. A.2:
  `HeltonVinnikov/` seven modules; `ToMathlib/` twenty-five modules, sixty-five lemmas and two
  definitions.

### Open `sorry`s

One, unchanged: `HeltonVinnikov.hanselka`.

### Next

`ms:hv-codifferent` (Bender's lemma; Mathlib has `differentIdeal`, `FractionalIdeal.dual`) or
`ms:hv-harder` (Harder–Djoković, no Mathlib support). `ms:hv-unramified` depends on
`ms:hv-sylvester`, now done, but needs Newton–Puiseux; `ms:hv-classgroup` needs Jacobians.

## Follow-up prompt: `ms:hv-codifferent`

Prompt: "Let's work on `ms:hv-codifferent` now." Same session, third prompt, after a second
`/compact`.

### What was done

Hanselka's §2 (arXiv:1610.06634; the TeX source was fetched from arXiv and §2, §4, §5 read
verbatim — the earlier record had only the pypdf text) for the rings his proof of Theorem 1
works with. His Lemma 2.1 (Bender's lemma): for `c ∈ L^×` and an `A`-submodule `I` of `L`
spanning `L`, the scaled trace form `β(a, b) = Tr_{L|K}(abc)` restricted to `I` is unimodular
(`a ↦ β(a, ·)` is an isomorphism `I → Hom_A(I, A)`) iff `c I = I'` (complementary module); if
`B I ⊆ I` then `I' = (Δ : I)`; for `B` Dedekind and `I` a fractional ideal, iff `c I² = Δ(B|A)`.
His Lemma 2.3: an unramified prime (with separable residue extension) does not divide the
codifferent.

**Survey first.** Mathlib (`Mathlib/RingTheory/DedekindDomain/Different.lean`) already has
`Submodule.traceDual` (= `I'`), `FractionalIdeal.dual`, `dual_eq_mul_inv : dual I = dual 1 * I⁻¹`
(= Lemma 2.1(b)+(c)), `differentIdeal`, `coeIdeal_differentIdeal : ↑(differentIdeal A B) =
(dual A K 1)⁻¹`, and `not_dvd_differentIdeal_iff : ¬ P ∣ differentIdeal A B ↔
Algebra.IsUnramifiedAt A P` — which *is* Lemma 2.3, with Hanselka's "unramified and separable
residue field" being exactly `IsUnramifiedAt`. So Lemma 2.3 is not restated. What Mathlib lacks
is Lemma 2.1(a), and it says so: `Mathlib/LinearAlgebra/BilinearForm/DualLattice.lean` defines
the pairing `dualSubmoduleToDual : B.dualSubmodule N →ₗ[R] Dual R N` with the comment
`-- TODO: Show that this is perfect when N is a lattice and B is nondegenerate`, and proves only
injectivity.

**Design.** "Unimodular" is formalized as Hanselka defines it — bijectivity of the `R`-valued
restriction of the form, `N → Dual R N` — and Bender (a) becomes "bijective iff
`B.dualSubmodule N = N`", from the perfectness of the pairing (the TODO). Surjectivity of the
pairing: an `R`-linear functional on a lattice `N` (an `R`-submodule spanning `M` over
`S = Frac R`) extends to an `S`-linear one because `M` is the localization of `N` at `R⁰`
(`IsLocalizedModule R⁰ N.subtype`, proved by clearing denominators with
`IsLocalization.exist_integer_multiples`), then `IsLocalizedModule.lift` and
`LinearMap.extendScalarsOfIsLocalization`, and nondegeneracy (`BilinForm.toDual`) represents it
by an element, which lies in the dual lattice. The scaled form is `(traceForm K L).compLeft
(LinearMap.mulLeft K c)`; its dual lattice is the trace dual of `c • N`; for a fractional ideal
`I ≠ 0`, `c ≠ 0`, `dual (c I) = I ↔ dual I = c I ↔ c I² = dual 1` by `dual_eq_mul_inv` in the
`CommGroupWithZero` of fractional ideals. A nonzero fractional ideal spans `L` over `K` since
`L` is the localization of `B` at `A⁰` (`IsIntegralClosure.isLocalization`). The same lattice
lemma gives `finrank A I = finrank K L` (`IsLocalizedModule.finrank_eq`, `IsLocalization.rank_eq`),
and `Module.free_of_finite_type_torsion_free'` gives freeness over a PID — Hanselka's "since `A`
is a PID and `I` is finitely generated torsion free, it is free", which §5 uses right after
Bender's lemma; included here so that the deliverable is a unimodular symmetric form on a *free*
`ℝ[x]`-module of rank `n`, the input of Harder–Djoković.

Method as before: spec first (every statement typechecked with `sorry` in a scratch file,
including the instance bundle for Hanselka's `L` and `B`, which was the risky part), two forked
workers (A: lattice-localization lemma and the dual-lattice pairing; B: the trace-form and
fractional-ideal side, finiteness and freeness), the project file written by the main session
against the stubs meanwhile, then assembly, `lake build`, `/code-review high`, book, record.

### New modules

`ToMathlib/RingTheory/Localization/Module.lean` (namespace `Submodule`; `{R S M} [CommRing R]
[Field S] [AddCommGroup M] [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M]`) and
`ToMathlib/LinearAlgebra/Dimension/Localization.lean` (same variables; a separate module because
`Mathlib/LinearAlgebra/Dimension/Localization.lean` imports `RingTheory/Localization/Module.lean`
through `BaseChange.lean`, found by the review):
```lean
theorem isLocalizedModule_subtype [IsDomain R] [IsFractionRing R S] {N : Submodule R M}
    (hN : span S (N : Set M) = ⊤) : IsLocalizedModule R⁰ N.subtype
theorem finrank_eq_finrank_of_span_eq_top [IsDomain R] [IsFractionRing R S] {N : Submodule R M}
    (hN : span S (N : Set M) = ⊤) : finrank R N = finrank S M
```
`ToMathlib/LinearAlgebra/BilinearForm/DualLattice.lean` (namespace `LinearMap.BilinForm`, same
variables, `(B : BilinForm S M)`, under `[IsDomain R] [IsFractionRing R S]
[FiniteDimensional S M]`):
```lean
theorem dualSubmoduleToDual_surjective (hB : B.Nondegenerate) (N : Submodule R M)
    (hN : Submodule.span S (N : Set M) = ⊤) : Function.Surjective (B.dualSubmoduleToDual N)
theorem dualSubmoduleToDual_bijective (hB) (N) (hN) : Function.Bijective (B.dualSubmoduleToDual N)
theorem bijective_dualSubmoduleToDual_comp_inclusion_iff (hB : B.Nondegenerate)
    {N : Submodule R M} (hN : Submodule.span S (N : Set M) = ⊤) (hN' : N ≤ B.dualSubmodule N) :
    Function.Bijective ((B.dualSubmoduleToDual N).comp (Submodule.inclusion hN')) ↔
      B.dualSubmodule N = N
```
`ToMathlib/LinearAlgebra/BilinearForm/Properties.lean` (`[CommSemiring R] [AddCommMonoid M]`):
```lean
theorem Nondegenerate.compLeft (hB : B.Nondegenerate) (e : M ≃ₗ[R] M) : (B.compLeft e).Nondegenerate
theorem Nondegenerate.compRight (hB : B.Nondegenerate) (e : M ≃ₗ[R] M) : (B.compRight e).Nondegenerate
```
`ToMathlib/RingTheory/Trace/Basic.lean` gained (root namespace, `[Field K] [Field L]
[FiniteDimensional K L] [Algebra.IsSeparable K L]`):
```lean
theorem Algebra.traceForm_compLeft_mulLeft_nondegenerate (K L) {c : L} (hc : c ≠ 0) :
    ((Algebra.traceForm K L).compLeft (LinearMap.mulLeft K c)).Nondegenerate
```
`ToMathlib/RingTheory/DedekindDomain/Different.lean` (variables as in Mathlib's file; each
theorem after only the variables it needs):
```lean
theorem Submodule.dualSubmodule_traceForm_compLeft_mulLeft (c : L) (N : Submodule B L) :
    ((traceForm K L).compLeft (LinearMap.mulLeft K c)).dualSubmodule (N.restrictScalars A) =
      (traceDual A K (c • N)).restrictScalars A
theorem FractionalIdeal.module_finite [IsDomain B] [IsTorsionFree B L] [IsNoetherianRing B]
    [Module.Finite A B] (I : FractionalIdeal B⁰ L) : Module.Finite A ((I : Submodule B L).restrictScalars A)
theorem FractionalIdeal.module_free [IsDomain A] [IsPrincipalIdealRing A] [IsDomain B]
    [IsTorsionFree B L] [IsNoetherianRing B] [Module.Finite A B] [IsTorsionFree A L] (I) :
    Module.Free A ((I : Submodule B L).restrictScalars A)
-- [IsDomain A] [IsFractionRing A K]
theorem Submodule.span_eq_top_of_ne_bot [IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L]
    {N : Submodule B L} (hN : N ≠ ⊥) : Submodule.span K (N : Set L) = ⊤
theorem FractionalIdeal.span_eq_top [Algebra.IsAlgebraic K L] [IsIntegralClosure B A L]
    {I : FractionalIdeal B⁰ L} (hI : I ≠ 0) : Submodule.span K ((I : Submodule B L) : Set L) = ⊤
theorem FractionalIdeal.finrank_eq [Algebra.IsAlgebraic K L] [IsIntegralClosure B A L] (hI : I ≠ 0) :
    finrank A ((I : Submodule B L).restrictScalars A) = finrank K L
-- [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L] [IsFractionRing B L]
--   [IsIntegrallyClosed A] [IsDedekindDomain B]
theorem FractionalIdeal.dual_eq_spanSingleton_mul_iff (hI : I ≠ 0) (c : L) :
    dual A K I = spanSingleton B⁰ c * I ↔ spanSingleton B⁰ c * I ^ 2 = dual A K 1
theorem FractionalIdeal.dualSubmodule_eq_self_iff (hI : I ≠ 0) {c : L} (hc : c ≠ 0) :
    ((traceForm K L).compLeft (LinearMap.mulLeft K c)).dualSubmodule
        ((I : Submodule B L).restrictScalars A) = (I : Submodule B L).restrictScalars A ↔
      spanSingleton B⁰ c * I ^ 2 = dual A K 1
theorem FractionalIdeal.ne_zero_of_spanSingleton_mul_sq_eq_dual_one
    (h : spanSingleton B⁰ c * I ^ 2 = dual A K 1) : I ≠ 0 ∧ c ≠ 0
theorem FractionalIdeal.dualSubmodule_eq_self_of_spanSingleton_mul_sq_eq
    (h : spanSingleton B⁰ c * I ^ 2 = dual A K 1) : (… as above …).dualSubmodule (…) = (…)
```
`HeltonVinnikov/Codifferent.lean` (namespace `HeltonVinnikov`; `(f : ℝ[X][X])
[Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]`):
```lean
noncomputable abbrev CurveField : Type := AdjoinRoot (f.map (algebraMap ℝ[X] (RatFunc ℝ)))  -- L
noncomputable abbrev Normalization : Subalgebra ℝ[X] (CurveField f) := integralClosure ℝ[X] (CurveField f)  -- B
-- instances: FiniteDimensional K L, IsTorsionFree ℝ[X] L and B, IsDedekindDomain B, IsFractionRing B L,
--   Module.Finite ℝ[X] B, IsLocalization (algebraMapSubmonoid B ℝ[X]⁰) L
theorem finrank_curveField : finrank (RatFunc ℝ) (CurveField f) = f.natDegree
noncomputable abbrev codifferent : FractionalIdeal (Normalization f)⁰ (CurveField f) := dual ℝ[X] (RatFunc ℝ) 1
theorem codifferent_eq_inv_differentIdeal : codifferent f = (↑(differentIdeal ℝ[X] (Normalization f)))⁻¹
-- instances: Module.Finite / Module.Free ℝ[X] on (I : Submodule B L).restrictScalars ℝ[X]
theorem finrank_fractionalIdeal (hI : I ≠ 0) : finrank ℝ[X] (… I …) = f.natDegree
noncomputable def scaledTraceForm (h : spanSingleton _ c * I ^ 2 = codifferent f) :
    (… I …) →ₗ[ℝ[X]] (… I …) →ₗ[ℝ[X]] ℝ[X]
theorem algebraMap_scaledTraceForm_apply (h) (x y) :
    algebraMap ℝ[X] (RatFunc ℝ) (scaledTraceForm h x y) = Algebra.trace (RatFunc ℝ) (CurveField f) (c * x * y)
theorem scaledTraceForm_comm (h) (x y) : scaledTraceForm h x y = scaledTraceForm h y x
theorem scaledTraceForm_smul_left (h) (b : Normalization f) (x y) :
    scaledTraceForm h (b • x) y = scaledTraceForm h x (b • y)
theorem bijective_scaledTraceForm (h) : Function.Bijective (scaledTraceForm h)   -- Bender
```
`ToMathlib.lean`: five new imports. `HeltonVinnikov.lean`: `Codifferent` added after `Bivariate`
(and the list re-sorted).

### Design decisions

* **Lemma 2.3 is Mathlib's** `not_dvd_differentIdeal_iff` and is not restated; the box says so.
  Its consumer (`ms:hv-main`, after `ms:hv-unramified`) can apply it directly.
* **Unimodular = bijective `N → Dual R N`**, Hanselka's definition, rather than "Gram
  determinant is a unit": no basis is chosen, and the statement is the one Mathlib's TODO asks
  for. The translation to a Gram matrix is left to `ms:hv-harder`, which will fix the shape it
  wants.
* **The codifferent is `dual A K 1`**, not `(differentIdeal)⁻¹`: Hanselka's `Δ` is the dual of
  `B`, and `dual_eq_mul_inv` is stated with `dual 1`. `codifferent_eq_inv_differentIdeal`
  connects the two.
* **`L` and `B` are `abbrev`s** so that the `Field` instance of `AdjoinRoot` (which needs
  `Fact (Irreducible _)`) and the `Subalgebra` instances of `integralClosure` flow through;
  the irreducibility hypothesis is the `Fact` form of `hanselka_of_irreducible_ratFunc`'s.
  The names avoid Mathlib's `FunctionField` (a `Prop`).
* **`scaledTraceForm` takes `h : c I² = Δ` as an argument**: the `ℝ[x]`-valued form on `I`
  needs `I ≤ dual I`, which `h` provides; `I ≠ 0` and `c ≠ 0` are derived from `h`
  (`ne_zero_of_spanSingleton_mul_sq_eq_dual_one`), not assumed.
* **Freeness and rank of `I`** are included although Hanselka's box did not list them: they are
  needed to hand the form to Harder–Djoković, they are pure Mathlib facts, and they fall out of
  the same lattice lemma.
* Three lemmas first written in the project file (`ne_zero_of…`, the one-directional Bender
  lemma, nondegeneracy of the scaled form) were moved to `ToMathlib/` before the review, by the
  placement rule.

### Code review (`/code-review high` on the six files), all eight findings applied

1. `finrank_curveField` and `finrank_fractionalIdeal` demanded `f.Monic` although the only use
   was `Monic.natDegree_map`; `natDegree_map_eq_of_injective (IsFractionRing.injective …)` gives
   the equation unconditionally. Hypothesis dropped.
2. The docstring of `ToMathlib/RingTheory/Localization/Module.lean` claimed the rank lemma could
   be merged there at the cost of importing `Mathlib.LinearAlgebra.Dimension.Localization` — an
   import cycle (that file imports `RingTheory/Localization/BaseChange.lean`, which imports
   `Localization/Module.lean`). The rank lemma moved to a new
   `ToMathlib/LinearAlgebra/Dimension/Localization.lean`; the `Different` module imports that.
3. `IsTorsionFree ℝ[X] (CurveField f)` was proved by hand; Mathlib has
   `Module.IsTorsionFree.trans_faithfulSMul ℝ[X] (RatFunc ℝ) (CurveField f)` (the pattern of
   `IsTorsionFree (𝓞 K) L` in `NumberField/Basic.lean`). Replaced.
4. `dualSubmodule_compLeft` was used nowhere (worker B's trace-dual lemma unfolds `compLeft` by
   `ext; simp` itself). Dropped.
5. `bijective_scaledTraceForm` elaborated `ne_zero_of_spanSingleton_mul_sq_eq_dual_one … h`
   twice; now one `obtain ⟨hI, hc⟩`.
6. `algebraMap_scaledTraceForm_apply` had no docstring. Added.
7. `Mathlib.Data.Real.Basic` and `Mathlib.RingTheory.AdjoinRoot` were redundant imports of the
   project file (transitively provided). Removed.
8. `HeltonVinnikov.lean` had `Sylvester` before `Reduction`. Sorted.
No mathematical or proof-level finding.

### Mathlib names confirmed (pinned `v4.33.1`)

`Submodule.traceDual`, `Submodule.mem_traceDual`, `FractionalIdeal.dual`, `coe_dual`, `mem_dual`,
`dual_ne_zero`, `dual_eq_mul_inv`, `dual_dual`, `dual_mul_self`, `coe_dual_one`,
`differentIdeal`, `coeIdeal_differentIdeal`, `differentIdeal_ne_bot`, `not_dvd_differentIdeal_iff`,
`dvd_differentIdeal_iff`, `Algebra.IsUnramifiedAt`, `Algebra.isUnramifiedAt_iff_map_eq`;
`LinearMap.BilinForm.dualSubmodule`, `mem_dualSubmodule`, `dualSubmoduleParing`,
`dualSubmoduleParing_spec`, `dualSubmoduleToDual` (`@[simps]`: `dualSubmoduleToDual_apply_apply`),
`dualSubmoduleToDual_injective`, `dualSubmodule_span_of_basis`, `LinearMap.BilinForm.compLeft`,
`compLeft_apply`, `compRight`, `LinearMap.BilinForm.toDual`, `toDual_def`,
`LinearMap.BilinForm.Nondegenerate` (an `abbrev` for `LinearMap.Nondegenerate`, a pair
`SeparatingLeft ∧ SeparatingRight`, so `⟨fun x hx ↦ …, fun y hy ↦ …⟩` builds it),
`traceForm_nondegenerate` (root namespace, after `end Algebra`), `Algebra.traceForm_apply`;
`IsLocalizedModule` (`map_units`, `surj`, `exists_of_eq`), `isLocalizedModule_id`,
`IsLocalizedModule.lift`, `lift_apply`, `LinearMap.extendScalarsOfIsLocalization`,
`IsLocalizedModule.finrank_eq`, `IsLocalization.rank_eq`, `Basis.ofIsLocalizedModule`,
`IsLocalization.exist_integer_multiples`, `IsLocalization.mk'_surjective`, `mk'_spec`,
`Submodule.mem_span_set'`, `IsIntegralClosure.isLocalization`, `IsIntegralClosure.finite`,
`IsIntegralClosure.isTorsionFree`, `integralClosure.isDedekindDomain`,
`integralClosure.isFractionRing_of_finite_extension`, `IsIntegralClosure.module_free`/`rank`
(for `B`, not needed), `FractionalIdeal.fg_of_isNoetherianRing`, `Submodule.FG.restrictScalars`,
`Module.Finite.iff_fg`, `Module.free_of_finite_type_torsion_free'`,
`FractionalIdeal.spanSingleton`, `coe_spanSingleton`, `spanSingleton_ne_zero_iff`,
`spanSingleton_zero`, `coeToSubmodule_inj`, `coeToSubmodule_ne_bot`, `Submodule.span_singleton_mul`
(`span R {x} * p = x • p`), `Submodule.mem_smul_pointwise_iff_exists`, `eq_mul_inv_iff_mul_eq₀`
(fractional ideals of a Dedekind domain are a `CommGroupWithZero`), `AdjoinRoot.powerBasis`,
`powerBasis_dim`, `PowerBasis.finrank`, `PowerBasis.finite`, `Monic.natDegree_map`,
`Algebra.IsSeparable.of_integral` (instance: characteristic zero + integral ⟹ separable),
`Module.IsTorsionFree.of_smul_eq_zero`, `Subalgebra.instIsTorsionFree'`, `LinearEquiv.ofLinearMap`
(`ofLinear` is deprecated).

### Searched for and missing / pitfalls

* Mathlib has no "unimodular" predicate for a bilinear form on a lattice; `IsPerfPair` exists
  (`LinearAlgebra/PerfectPairing/Basic.lean`) but for `R`-valued pairings on `R`-modules, not
  for the restriction of an `S`-valued form to a lattice. The perfectness of
  `dualSubmoduleToDual` for a lattice is a `TODO` in Mathlib, now `ToMathlib`.
* No `Nondegenerate.compLeft`/`compRight`; no lemma that a submodule spanning over the fraction
  field is a localized module (the converse, `span_eq_top_of_isLocalizedModule`, exists); no
  `finrank` of a fractional ideal in general (only `IsIntegralClosure.rank` for `B` itself);
  no `LinearEquiv` for multiplication by a nonzero field element as a `K`-linear map
  (`LinearEquiv.smulOfNeZero` is for scalars from `K`; built with `LinearEquiv.ofLinearMap`).
* `FunctionField` is a Mathlib name (a `Prop` on a field extension); the abbreviations are
  `CurveField`/`Normalization`.
* `IsTorsionFree ℝ[X] (AdjoinRoot g)` for `g` over `RatFunc ℝ` is not found by instance search
  (timeout at 20000 heartbeats); proved by hand from `IsScalarTower.algebraMap_smul` and
  `IsFractionRing.injective`; then `IsIntegralClosure.isTorsionFree` for `B`. In the abstract
  AKLB setting `IsTorsionFree B L` is *not* provided by `IsFractionRing B L` either (worker B),
  which is why `module_finite`/`module_free` carry it as a hypothesis.
* `IsTorsionFree R S` from `IsFractionRing R S` + `IsDomain R` *is* found (worker A).
* `IsDedekindDomain (integralClosure A L)` is not an instance unless `K = FractionRing A`
  (`integralClosure.isDedekindDomain_fractionRing`); with `K = RatFunc ℝ` use
  `integralClosure.isDedekindDomain A K L` explicitly. Same for `IsFractionRing`,
  `Module.Finite`, `IsLocalization`.
* A theorem whose statement does not mention an explicit `variable` does not get it: worker B's
  `module_finite` has `A` explicit but no `K`, so it is `module_finite ℝ[X] I`.
* Unification trap at assembly: passing `FractionalIdeal.span_eq_top ℝ[X] (RatFunc ℝ) hI`
  (about `((I : Submodule B L) : Set L)`) where a `span S (N : Set M) = ⊤` with `N : Submodule R M`
  is expected unifies `R := B` (the coercion of `restrictScalars` is not syntactically visible),
  and then asks for `Algebra B (RatFunc ℝ)`. Fix: name `N := (…).restrictScalars ℝ[X]` explicitly;
  the two sets are then defeq (`Submodule.coe_restrictScalars` is `rfl`).
* `rw [inv_inv]` on fractional ideals fails to find `?a⁻¹⁻¹` (the `Inv` instance of
  `coeIdeal_differentIdeal` is `FractionalIdeal.instInv`, `inv_inv`'s is through
  `DivisionMonoid`); `exact (inv_inv (…)).symm` with the argument spelled out works.
* `map_eq_zero` picks the `GroupWithZero` lemma and then fails on `ℝ[X]`; use
  `map_eq_zero_iff _ (IsFractionRing.injective …)`.
* `Submodule.coe_smul_of_tower` does not fire on `↑(b • x)` for `x : ↥(p.restrictScalars A)` with
  `b : B`; `change` with the coercions written out is `rfl`.
* `Function.Injective.moduleIsTorsionFree` takes a bare function, not a ring hom.
* Worker A: `smul_smul` does not fire across the two scalar types `R`/`S`, `← smul_assoc` does;
  `Submonoid.smul_def` before `Finset.smul_sum`; `▸` cannot compute the motive on `↑n = ↑⟨x, hx⟩`
  or on `h : dualSubmodule N = N` (use a named `have` and `h.le x.2`). Worker B:
  `Module.Finite.trans B ↥I` fails to find `IsScalarTower A B ↥I` (use `Submodule.FG.restrictScalars`);
  `fg_of_isNoetherianRing` silently needs `[IsDomain R] [IsTorsionFree R P]`; after
  `obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.mk'_surjective …` do `dsimp only at hb`; an element of
  `algebraMapSubmonoid B A⁰` is destructured as `⟨a, ha, hs⟩` from `s.2`, not built with an
  anonymous constructor; `rw [mul_assoc]` on an `∃ … ↔ ∃ …` goal hits whichever side matches
  first (`rw [show … by ring]`); `rw [← h]` with `h : dual (c • I) = I` rewrites the `I` inside
  `c • I` too (`conv_lhs`).
* The count of `ToMathlib/` theorems by `grep "^theorem\|^lemma"` is 84 after this part
  (18 new after the review dropped one; thirty modules), so the previous "sixty-five" was a
  miscount by one (66); the book now says eighty-four.

### Build

`lake build`: success, 3723 jobs, the only warning the documented `sorry` of
`HeltonVinnikov/Hanselka.lean`. `make` in `papers/`: builds, both guards pass; pages 135–136 of
the PDF (printed 127–128, the milestone box) rendered and checked.

### Book

* §14.3.4, `ms:hv-codifferent` box: rewritten (Hanselka's §2, what Mathlib has, the TODO, the
  three `lstlisting`s — the abstract Bender lemma, its fractional-ideal form, and the project's
  `scaledTraceForm`/`bijective_scaledTraceForm` —, freeness and rank, the `ToMathlib/` files,
  `\statusdone{…}{records/20260917_180012}`); the "word on size" paragraph notes three of the
  five ordinary milestones are done.
* §14.2.3: codifferent done; the one independent development left is `ms:hv-harder`. §14.3.2:
  pointer to the milestone at Bender's observation.
* §2.1.4 `ms:tomathlib` narrative: the eighteen lemmas of this part with the merge costs.
* A.1.3 file tables: `Codifferent.lean` done; five new `ToMathlib/` rows and the addition to
  `Trace/Basic.lean`. A.2: `HeltonVinnikov/` eight modules; `ToMathlib/` thirty modules,
  eighty-four lemmas and two definitions.

### Open `sorry`s

One, unchanged: `HeltonVinnikov.hanselka`.

### Next

`ms:hv-harder` (Harder–Djoković: a unimodular symmetric bilinear form on a free `k[x]`-module
of finite rank, `char k ≠ 2`, has an orthogonal basis, and the diagonal entries of every
orthogonal basis are units; no Mathlib support) is the last milestone with no dependencies.
Its natural input is now available: `scaledTraceForm h`, a bijective symmetric
`I →ₗ[ℝ[X]] I →ₗ[ℝ[X]] ℝ[X]` on a free `ℝ[X]`-module of rank `n`. `ms:hv-unramified` needs
Newton–Puiseux; `ms:hv-classgroup` needs Jacobians.

## Follow-up prompt: `ms:hv-harder`

Prompt (same session, after a third `/compact`): "Let's work on `ms:hv-harder` now. Please take
care of code quality as the codebase is getting large."

### What was done

Milestone `ms:hv-harder` (Harder–Djoković: a unimodular symmetric bilinear form on a free
`k[x]`-module of finite rank, `char k ≠ 2`, has an orthogonal basis, and the diagonal entries of
any orthogonal basis are units) is implemented and verified. Hanselka states it as his Theorem 1.2
and cites Djoković (1976) and Scharlau (Theorem 6.3.3) without proof, so the first task was to
find a proof that can be formalized.

* **Finding the proof.** A web-fetch agent could not read Djoković's paper (ScienceDirect
  returns 403 to the tool; the PDF is open-access but the direct download with a browser
  user-agent also got 403), nor Scharlau. It saved Hanselka's PhD thesis (Konstanz 2015), whose
  §1.5.4 states the theorem (Theorem 1.24) but again only cites Scharlau and "[Djo76,
  Propositions 4 and 5]". The proof was finally read from the scan of Knus, *Quadratic and
  Hermitian Forms over Rings* (Ranicki's site, `webhomes.maths.ed.ac.uk/~v1ranick/papers/knus.pdf`,
  28 MB, no text layer; pages rendered with `gs` and read as images; PDF page = book page + 8):
  Chapter VII §2, "Polynomial Rings", "largely inspired by Djoković [1976]": (2.1.3) dominant
  diagonal ⟹ injective with the degree formula, (2.1.4) reduction modulo a dominant-diagonal
  block, (2.2.1) anisotropic ε-hermitian ⟹ congruent to dominant diagonal (the descent over a
  poset of pairs `(β, k)`), (2.2.3) anisotropic invertible ⟹ diagonal with constant entries,
  (2.3.1) every hermitian space over `D[t]` (char ≠ 2) is extended from `D` (anisotropic case
  from (2.2.3), hyperbolic case from (1.4.4), general case by Witt decomposition since 2 is
  invertible). Djoković's own paper was thus never read; the record of what the agent did find
  (bibliographic data, Djoković–Szechtman 2003, Bureau–Morales on reduced bases) is in its
  report.
* **Reorganizing the proof for Lean.** Knus's descent is over pairs `(β, k)` with a partial
  order and "permute rows and columns so that the degrees are nondecreasing"; permutations of
  `Fin n` would have been painful. The formalized descent keeps a *prefix* `v : Fin k → M` of a
  basis `b : Basis (Fin k ⊕ J) K[X] M` that is dominant with nondecreasing diagonal degrees;
  one step reduces `b (inr j₀)` modulo the prefix to `w`, stops if `B w w = 0` (this basis then
  contains an isotropic vector), and otherwise inserts `w` at position `r :=` the number of
  prefix degrees `≤ deg B w w` (`Nat.find`), returning the prefix vectors of larger degree to the
  complement `{i : Fin k // r ≤ i} ⊕ {j // j ≠ j₀}` through an explicit `Equiv`
  (`Equiv.finSumInsert`). No sorting, no minimality of the chosen `w`, no anisotropy hypothesis: the
  measure `paddedDegrees` (the prefix degrees padded with `⊤` to `Fin (finrank) → ℕ∞`, in
  `Lex`) decreases at position `r` in both cases, and `Pi.Lex.wellFoundedLT` gives the
  well-founded induction. Unimodularity is used only afterwards: a dominant basis of a
  unimodular form has all diagonal degrees `0` (the dual basis vector `u_i = ∑ x_j v_j` has
  `deg B (v_r) u_i = deg B (v_r) (v_r) + deg x_r` for some `r`, and `B (v_r) u_i ∈ {0, 1}`), so
  it is orthogonal with unit diagonal, *without* the determinant computation of Knus (2.1.3);
  and an isotropic *basis* vector `v` of a unimodular form is paired to `1` by the dual basis
  (no primitive-vector / gcd argument), whence `y + ⅟2 (1 - B y y) v` has value `1`, its
  orthogonal complement is free (`Submodule.basisOfPid`) of one rank less and again unimodular,
  and `Basis.mkFinCons` concatenates the bases. Induction on the rank closes.
* **Method.** Spec first: the twelve statements were typechecked with `sorry` in a scratch
  file, then placed in four stubbed `module` files and built (which caught `Basis` = 
  `Module.Basis` needing `open Module`, and three `[Fintype ι]` that the `unusedFintypeInType`
  linter wanted as `[Finite ι]`). Three forked workers proved `Orthogonal.lean` (4 lemmas),
  `DominantDiagonal.lean` (6 lemmas + 1 helper) and `Reduction.lean` (the descent, 10
  declarations) in parallel, while the main session wrote the rank induction in `Harder.lean`
  and `HeltonVinnikov/Harder.lean`. All three workers finished with clean builds and no `sorry`.
* **Placement pass (code quality).** Three general lemmas the workers had put in the bilinear-form
  files were moved to their Mathlib-mirrored homes before the review: `Fin.monotone_snoc` →
  `ToMathlib/Order/Fin/Tuple.lean`, `Module.Basis.exists_apply_eq_sub_sum` →
  `ToMathlib/LinearAlgebra/Basis/Defs.lean`, `Nat.WithBot.lt_add_of_lt_add_succ_of_ne` →
  `ToMathlib/Data/Nat/WithBot.lean`. Worker A found the symmetry hypothesis of
  `isCompl_span_singleton_orthogonal_of_isUnit` unused; it was dropped from the statement.

### New modules

`ToMathlib/LinearAlgebra/BilinearForm/Orthogonal.lean` (`CommRing R`, `B : BilinForm R M`):

```lean
theorem isCompl_span_singleton_orthogonal_of_isUnit {x : M} (hx : IsUnit (B x x)) :
    IsCompl (R ∙ x) (B.orthogonal (R ∙ x))
theorem bijective_restrict_orthogonal_span_singleton (hB : B.IsSymm) (hu : Function.Bijective B)
    {x : M} (hx : IsUnit (B x x)) : Function.Bijective (B.restrict (B.orthogonal (R ∙ x)))
theorem exists_apply_self_eq_one_of_apply_eq_one [Invertible (2 : R)] (hB : B.IsSymm) {x y : M}
    (hx : B x x = 0) (hxy : B x y = 1) : ∃ z, B z z = 1
theorem exists_apply_eq_one_of_bijective (hu : Function.Bijective B) (b : Basis ι R M) (i : ι) :
    ∃ y, B y (b i) = 1
```

`ToMathlib/LinearAlgebra/BilinearForm/DominantDiagonal.lean` (`Field K`, `B : BilinForm K[X] M`):

```lean
structure IsDominant (B : BilinForm K[X] M) (v : ι → M) : Prop where
  ne_zero : ∀ i, B (v i) (v i) ≠ 0
  degree_lt : ∀ i j, i ≠ j → (B (v i) (v j)).degree < (B (v i) (v i)).degree
theorem IsDominant.comp (hv : B.IsDominant v) (f : ι' → ι) (hf : Function.Injective f) :
    B.IsDominant (v ∘ f)
theorem IsDominant.exists_degree_apply_sum_eq [Fintype ι] (hv : B.IsDominant v) {x : ι → K[X]}
    (hx : x ≠ 0) : ∃ i, x i ≠ 0 ∧
      (B (v i) (∑ j, x j • v j)).degree = (B (v i) (v i)).degree + (x i).degree
theorem IsDominant.linearIndependent [Finite ι] (hv : B.IsDominant v) : LinearIndependent K[X] v
theorem IsDominant.exists_forall_degree_apply_sub_lt [Fintype ι] (hv : B.IsDominant v) (u : M) :
    ∃ x : ι → K[X], ∀ i, (B (v i) (u - ∑ j, x j • v j)).degree < (B (v i) (v i)).degree
theorem IsDominant.degree_eq_zero_of_bijective [Finite ι] (hB : B.IsSymm)
    (hu : Function.Bijective B) {b : Basis ι K[X] M} (hb : B.IsDominant b) (i : ι) :
    (B (b i) (b i)).degree = 0
theorem IsDominant.iIsOrtho_of_bijective [Finite ι] (hB : B.IsSymm) (hu : Function.Bijective B)
    {b : Basis ι K[X] M} (hb : B.IsDominant b) : B.iIsOrtho b
```

`ToMathlib/LinearAlgebra/BilinearForm/Reduction.lean`: `IsDominant.snoc`, `paddedDegrees B v n : Fin n → ℕ∞` with `paddedDegrees_of_lt/of_le/lt`, the
descent `exists_basis_isDominant_or_apply_self_eq_zero_aux` (well-founded induction on
`Lex (Fin (finrank K[X] M) → ℕ∞)`), and

```lean
theorem exists_basis_isDominant_or_apply_self_eq_zero (hB : B.IsSymm) :
    ∃ (n : ℕ) (b : Basis (Fin n) K[X] M), B.IsDominant b ∨ ∃ i, B (b i) (b i) = 0
```

`ToMathlib/LinearAlgebra/BilinearForm/Harder.lean` (`[NeZero (2 : K)]`): `invertibleTwoPolynomial :
Invertible (2 : K[X])`, the private rank induction, and

```lean
theorem exists_basis_iIsOrtho_isUnit (hB : B.IsSymm) (hu : Function.Bijective B) :
    ∃ b : Basis (Fin (finrank K[X] M)) K[X] M, B.iIsOrtho b ∧ ∀ i, IsUnit (B (b i) (b i))
```

`ToMathlib/LinearAlgebra/Basis/Defs.lean`: `Module.Basis.exists_apply_eq_sub_sum (b : Basis ι R M)
(j₀) (c : ι → R) (hc : c j₀ = 0) : ∃ b' : Basis ι R M, b' j₀ = b j₀ - ∑ i, c i • b i ∧ ∀ i, i ≠ j₀ →
b' i = b i` (the unipotent automorphism `id - g`, `g ∘ g = 0`, via `LinearEquiv.ofLinearMap`).
`ToMathlib/Order/Fin/Tuple.lean`: `Fin.monotone_snoc`. `ToMathlib/Logic/Equiv/Fin/Basic.lean`:
`Equiv.finSumInsert r hr j₀ : Fin (r + 1) ⊕ ({i : Fin k // r ≤ i.val} ⊕ {j : J // j ≠ j₀}) ≃
Fin k ⊕ J` with two `simp` lemmas (moved there by the review). `ToMathlib/Data/Nat/WithBot.lean`:
`Nat.WithBot.lt_add_of_lt_add_succ_of_ne` (`WithBot ℕ` has no `SuccAddOrder` instance).

`HeltonVinnikov/Harder.lean` (imports `Codifferent`, `ToMathlib/…/Harder`, `Mathlib.Analysis.Real.Sqrt`):

```lean
theorem exists_basis_scaledTraceForm_eq_ite_C (h : spanSingleton _ c * I ^ 2 = codifferent f) :
    ∃ (b : Basis (Fin f.natDegree) ℝ[X]
        ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]))
      (d : Fin f.natDegree → ℝ), (∀ i, d i ≠ 0) ∧
        ∀ i j, scaledTraceForm h (b i) (b j) = if i = j then C (d i) else 0
theorem exists_basis_scaledTraceForm_eq_ite_one (h : spanSingleton _ c * I ^ 2 = codifferent f)
    {a : ℝ} (hpos : ∀ x, 0 ≤ (scaledTraceForm h x x).eval a) :
    ∃ b : Basis (Fin f.natDegree) ℝ[X]
        ((I : Submodule (Normalization f) (CurveField f)).restrictScalars ℝ[X]),
      ∀ i j, scaledTraceForm h (b i) (b j) = if i = j then 1 else 0
```

The second is Hanselka's orthonormal basis `𝓑` (§5) with positivity as a hypothesis: `ms:hv-main`
is to derive `hpos` from `realRootedFamily_iff_eval_trace_nonneg` and `c` a sum of squares. The
constants come from `Polynomial.isUnit_iff`; positivity from `hpos` (at one real point, the
form the review asked for, since the diagonal values are constants); the rescaling is
`Basis.unitsSMul` by `C (√d)⁻¹` as units of `ℝ[X]` (`Units.map`, `Units.mk0`).

### Design decisions

* "Unimodular" is `Function.Bijective B` (the form as `M → Dual`), matching
  `bijective_scaledTraceForm`; no Gram determinant anywhere.
* `IsDominant` uses `Polynomial.degree` (`WithBot ℕ`) so zero off-diagonal entries need no
  special case; the measure uses `natDegree` of the (nonzero) diagonal entries cast to `ℕ∞`.
  `ℕ∞` rather than `WithTop ℕ` because only `ℕ∞` has a `WellFoundedLT` instance by name.
* The descent state has an abstract complement type `J : Type` (universe 0, so the induction
  statement can quantify over it); the start uses `Module.finBasis` so `J = Fin (finrank)`.
* Char ≠ 2 is `[NeZero (2 : K)]` on the field; `Invertible (2 : K[X])` is built once
  (`invertibleTwoPolynomial`, `@[instance_reducible]` as the linter asks) for the `⅟2` of the
  isotropic step. Everything else needs no characteristic assumption.
* `HeltonVinnikov/Harder.lean` carries the milestone's consumer-facing statements; the theorem
  itself is in `ToMathlib/` by the placement rule (it mentions no project vocabulary).
  `\deps` of the box changed from `--` to `ms:hv-codifferent`, since the file imports
  `Codifferent.lean`; the HV milestones are not nodes of Figure 1.1, so no arrow changed.

### Code review (`/code-review high`, on the whole uncommitted tree), all findings applied

Nine findings, none mathematical. One was stale (it asked for the record, CLAUDE.md and the
book status of this part, which were written while the review ran). The others:

* `exists_basis_scaledTraceForm_eq_ite_one` assumed nonnegativity at *every* real point but
  used it at one; weakened to `{a : ℝ} (hpos : ∀ x, 0 ≤ (scaledTraceForm h x x).eval a)`
  (book listing, CLAUDE.md and this record updated).
* `insertEquiv` is a pure `Fin`/`Sum` bijection and was in namespace `LinearMap.BilinForm`
  inside the bilinear-form files; moved to `ToMathlib/Logic/Equiv/Fin/Basic.lean` as
  `Equiv.finSumInsert`, with docstrings on its two `simp` lemmas.
* Docstrings missing on `AdjoinRoot.evalRoot_mk` and `evalRoot_conj` (`Trace/Signature.lean`,
  second part); added.
* Two conjugation facts proved inline twice in `Trace/Signature.lean` (`le_sigPos_traceForm`,
  `le_sigNeg_traceForm`); replaced by Mathlib's `star_eq_iff_star_eq.trans eq_comm` and
  `star_inj` (the `conj`/`star` defeq goes through `exact`).
* Three merge-cost docstrings of earlier parts under-reported imports:
  `Algebra/MvPolynomial/Degrees.lean` (needs `Algebra/Polynomial/AlgebraMap.lean` for the
  univariate `aeval`), `LinearAlgebra/Matrix/Charpoly/Coeff.lean` (needs
  `RingTheory/Polynomial/ScaleRoots.lean`, which imports only `Polynomial/Splits.lean`, so no
  cycle), and `Algebra/Polynomial/Degree/Lemmas.lean`, whose proofs use
  `natDegree_sum_le_of_forall_le` from `Algebra/Polynomial/BigOperators.lean`, a file *above*
  the target — so the module was renamed to `ToMathlib/Algebra/Polynomial/BigOperators.lean`
  (consumer `HeltonVinnikov/Degree.lean`, `ToMathlib.lean`, the book's file table and the
  `ms:tomathlib` comment updated; the module count is unchanged).
* The docstring of `HeltonVinnikov/Reduction.lean` (first part) had `A` and `B` swapped in
  "specialising `x ↦ y` gives `(y • A + B).charpoly`"; it is `(y • B + A).charpoly`, which is
  why `Statement.lean` returns `Represents B A h`. The Lean statements were right.

`ToMathlib/` after the review: thirty-eight modules, one hundred and seven lemmas and six
definitions (the four new definitions are `IsDominant`, `Equiv.finSumInsert`, `paddedDegrees`
and `invertibleTwoPolynomial`).

### Mathlib names confirmed (pinned `v4.33.1`)

`LinearMap.BilinForm.orthogonal`, `mem_orthogonal_iff`, `restrict`, `restrict_apply` (rewrites
to `domRestrict₁₂`, then `LinearMap.domRestrict_apply`), `IsSymm` (structure, field `eq`),
`IsSymm.restrict`, `iIsOrtho`, `iIsOrtho_def`; `Submodule.projectionOnto p q h` (the projection
onto `p` with kernel `q`; `linearProjOfIsCompl` is deprecated since 2026-05-04),
`Submodule.mem_span_singleton`, `mem_span_singleton_self`, `Submodule.disjoint_def`,
`Submodule.eq_top_iff'`, `Submodule.mem_sup`, `codisjoint_iff`; `IsUnit.val_inv_mul`,
`mul_invOf_self`; `Basis.coord_apply`, `Basis.repr_self`, `Basis.sum_repr`,
`Finsupp.single_eq_same`, `Finsupp.single_apply`; `Polynomial.degree_mul` (unconditional over
a field), `degree_add_eq_left_of_degree_lt`, `degree_sum_le`, `degree_sub_le`,
`degree_sub_lt_left`, `degree_C_mul_X_pow`, `degree_C_mul_X_pow_le`, `degree_mul_le_of_le`,
`leadingCoeff_mul`, `leadingCoeff_C_mul_X_pow`, `degree_eq_bot`, `degree_le_natDegree`,
`zero_le_degree_iff`, `isUnit_iff_degree_eq_zero` (`FieldDivision.lean`), `Polynomial.isUnit_iff`,
`C_ofNat`; `Nat.WithBot.add_eq_zero_iff`, `Nat.WithBot.lt_zero_iff`, `Nat.cast_withBot`,
`WithBot.add_ne_bot`, `WithBot.add_lt_add_left`, `WithBot.add_lt_add_of_le_of_lt`,
`WithBot.ne_bot_iff_exists`, `WithBot.coe_lt_top`; `Finset.exists_max_image`,
`Finset.sup_lt_iff`, `Finset.add_sum_erase`, `Finset.single_le_sum`;
`Fintype.linearIndependent_iff`, `nonempty_fintype`; `Pi.Lex` (exposed; its `<` on
`Lex (∀ i, α i)` is proved by the anonymous constructor `⟨i, fun j hj ↦ _, _⟩`),
`Pi.Lex.wellFoundedLT` (`Mathlib/Data/DFinsupp/WellFounded.lean`), `WellFoundedLT.induction`;
`Basis.constr`, `constr_basis`, `Basis.map`, `Basis.reindex_apply`, `Basis.ext`,
`Module.finBasis`, `finrank_eq_card_basis`, `Fintype.card_sum`, `Fintype.sum_sum_type`,
`Equiv.sumEmpty`, `Equiv.emptySum`, `LinearEquiv.ofLinearMap`; `Fin.lastCases`
(`lastCases_last`, `lastCases_castSucc`), `Fin.snoc_last`, `Fin.snoc_castSucc`, `Fin.comp_snoc`,
`Fin.last_le_iff`, `Fin.castSucc_le_castSucc_iff`, `Fin.le_def`; `Nat.find_spec`,
`Nat.find_min`; `Basis.mkFinCons`, `coe_mkFinCons` (`Mathlib/LinearAlgebra/Basis/Fin.lean`),
`Submodule.basisOfPid`, `Module.Free.of_basis`, `Module.Finite.of_basis`; `Basis.unitsSMul`,
`unitsSMul_apply`, `Units.smul_def`, `LinearMap.map_smul₂`, `Units.map`, `Units.mk0`,
`Real.sqrt` (`Mathlib.Analysis.Real.Sqrt`), `Real.sq_sqrt`, `Real.sqrt_pos`, `finCongr`.

### Searched for and missing / pitfalls

* Mathlib has orthogonal bases only over fields (`exists_orthogonal_basis`), and
  `isCompl_span_singleton_orthogonal` only over a field (its proof uses `mul_eq_zero`); no
  Harder theorem, no dominant-diagonal / reduced-basis theory for `K[X]`-lattices, no
  `Fin.monotone_snoc`, no `Fin.castLE_injective`, no `SuccAddOrder (WithBot ℕ)` (so
  `Order.lt_add_one_iff` fails there), no `WellFoundedLT (WithTop ℕ)` by that name (use `ℕ∞`).
* `Basis` is `Module.Basis`: a `ToMathlib` file needs `open Module` (or the full name) — the
  stubs failed with "unknown identifier `Basis`" and a misleading auto-implicit note.
* `Real.sqrt` and `√` are not in the import closure of the Dedekind-domain files; import
  `Mathlib.Analysis.Real.Sqrt`. `√` is notation for `Real.sqrt`, fine once imported.
* `linear_combination` is not in the import closure of the bilinear-form files; `ring` cannot use
  `⅟2 * 2 = 1`; write the identity by hand.
* `LinearMap.map_smul₂` is what rewrites `B (c • x) y`; after it the goal is already applied,
  so a following `LinearMap.smul_apply` finds nothing.
* `(Units.map C.toMonoidHom (Units.mk0 r h) : ℝ[X]) = C r` is `rfl`; `simp` leaves
  `↑C r` (the monoid-hom coercion) that no simp lemma of the closure removes.
* `letI` on a `Prop` goal is flagged by `linter.style.haveILetI`; use `let`/`have`.
* A class-valued `def` must be `@[instance_reducible]` or the `warn.classDefReducibility`
  linter fires.
* Worker pitfalls: `?_` inside `obtain … := ih _ (fun i ↦ ?_)` is silently absorbed, not a goal
  (state the `∀ i` fact as a `have` first); after `set f := fun i ↦ if … with hf`,
  `rw [hf, if_pos h]` fails on the beta-redex, `simp only [hf, if_pos h]` works; `exact_mod_cast`
  does not identify `WithBot.some` with `Nat.cast` on `WithBot ℕ` (rewrite with `Nat.cast_withBot`
  and `← WithBot.coe_add` first); a measure defined as `toLex fun i ↦ …` blocks `rw [dif_pos]`
  under the `toLex` application (define the plain function, apply `toLex` only in the `<`);
  `simp` rewrites `Fin.castSucc ⟨i, h⟩` to `⟨i, _⟩` before `Fin.lastCases_castSucc` can fire
  (`simp only [dif_pos h, Fin.lastCases_castSucc]` then `rfl`); `unusedDecidableInType` and
  `unusedFintypeInType` warnings show only in `lake build`, not `lake env lean` (use
  `classical` in the proof and `[Finite J]` + `cases nonempty_fintype J`); `LinearEquiv.ofLinear`
  is deprecated for `ofLinearMap`; `ENat.coe_lt_top` is deprecated for `natCast_lt_top`
  (`WithTop.coe_lt_top` works).

### Build

`lake build`: `Build completed successfully` (3731 jobs before the placement pass, 3735 after
the review); the only `sorry` warning is `HeltonVinnikov/Hanselka.lean:57`. The first
full build also caught a missing `end HeltonVinnikov` in the new file (`linter.style.missingEnd`).

### Book

* §14.3.4, box `ms:hv-harder` rewritten: the theorem, why the proof had to be found (Hanselka
  cites, Knus VII §2 has it), Djoković's reduction in prose with Knus's numbering, the Lean
  encoding (prefix + complement + `Lex (Fin n → ℕ∞)`), the two listings
  (`exists_basis_iIsOrtho_isUnit`, `exists_basis_scaledTraceForm_eq_ite_one`), the seven
  `ToMathlib/` files, `\deps{ms:hv-codifferent}`, `\statusdone`. The `ms:hv-main` box notes that
  the orthonormalization is already done given positivity. "A word on size": "(all but the last
  are done)".
* §14.2.3: Harder done; every step Mathlib can support is formalized; what is left is the two
  blocked milestones and the assembly. §14.3.2: pointer to the milestone at Harder–Djoković.
* §2.1.4 `ms:tomathlib` narrative: the fourth part with its merge costs. A.1.3: `Harder.lean`
  done, eight new `ToMathlib/` rows. A.2: nine HV modules; `ToMathlib/` thirty-eight modules,
  one hundred and seven lemmas and six definitions. `refs.bib`: `Knu91` (Knus, Grundlehren 294).

### Open `sorry`s

One, unchanged: `HeltonVinnikov.hanselka`.

### Next

No milestone without a missing foundation is left: `ms:hv-unramified` needs Newton–Puiseux,
`ms:hv-classgroup` needs Jacobians, and `ms:hv-main` needs both. What could still be done
unconditionally is the last step of Hanselka's §5 as a lemma for `ms:hv-main`: given an
orthonormal basis of `I` for the scaled trace form, the matrix of multiplication by `t̄` is
symmetric (`scaledTraceForm_smul_left`) with characteristic polynomial `f` (the charpoly of the
generator of `L = K[t]/(f)` on any `ℝ[x]`-basis of `I`, which is a `K`-basis of `L`). Outside
the subproject, chapter 6 (`Curve/Defect.lean`, the consumer of `heltonVinnikov`) is the next
chapter of the main library.

## Follow-up prompt: Newton–Puiseux

> Now let's work on the proof of Newton–Puiseux Theorem. Please take care of code quality as the
> codebase is getting large. Also if the procedure is too tough to do at one turn, please split
> the work and do it step by step.

Newton–Puiseux is what `ms:hv-unramified` was blocked on. The work was split into two
milestones, both done here: `ms:hv-hensel` (Hensel's factorization lemma) and `ms:hv-puiseux`
(the theorem itself). The transfer to Laurent series and Hanselka's own Lemmas 3.3/3.4 are left
to `ms:hv-unramified`.

### What was done

A survey of Mathlib for Puiseux material (subagent) found the decisive facts:

* **`Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean` exists** and is substantial
  (`PowerSeries.exists_isWeierstrassFactorization`, `IsWeierstrassDivision.unique`,
  `Polynomial.IsDistinguishedAt.algEquivQuotient`). This removes the hardest planned piece: the
  Hensel factorization lemma, which `Mathlib/RingTheory/Henselian.lean` explicitly says it does
  not have (it lifts roots, not factorizations), is Weierstrass preparation in the only case
  Newton–Puiseux needs.
* **`Mathlib/RingTheory/PowerSeries/Expand.lean` exists**: `PowerSeries.expand p hp :
  R⟦X⟧ →ₐ[R] R⟦X⟧` is the substitution `X ↦ X ^ p`, with `order_expand`, `expand_mul`,
  `expand_X`, `expand_C`, `coeff_expand_mul`. So the ramified substitution needed no new
  definition, and the theorem could be stated without building a field of Puiseux series.
* Nothing named Puiseux exists; no Newton polygon; no statement that any Hahn/Laurent series
  field is algebraically closed; `HahnSeries Γ R` is a `Field` and has `embDomainRingHom`, but
  no `Valued`/`NormedField` instance. `IsAdicComplete (Ideal.span {X}) (PowerSeries R)` is an
  instance and `PowerSeries.maximalIdeal_eq_span_X` is a theorem, but Mathlib never puts the two
  together, so Weierstrass preparation does not apply to `k⟦X⟧` out of the box.

The statement chosen is about power series and a ramified substitution, not about a Puiseux
field:

```lean
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

theorem Polynomial.Monic.exists_isRoot_map_expand {f : K⟦X⟧[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    ∃ (e : ℕ) (he : e ≠ 0) (y : K⟦X⟧),
      (f.map (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)).IsRoot y

theorem Polynomial.Monic.exists_map_expand_eq_prod {n : ℕ} {f : K⟦X⟧[X]} (hf : f.Monic)
    (hfn : f.natDegree = n) :
    ∃ (e : ℕ) (he : e ≠ 0) (y : Fin n → K⟦X⟧),
      f.map (PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧) = ∏ i, (X - C (y i))
```

### The proof, and what is *not* in it

Induction on the degree `n`, with three moves per step.

1. **Tschirnhaus.** `taylor c f` with `c = -f.coeff (n-1) / n` (characteristic zero), so that the
   second coefficient vanishes. The computation "by how much does a Taylor shift move the second
   coefficient" is `Polynomial.coeff_taylor_natDegree_sub_one`, proved from
   `Polynomial.hasseDeriv_coeff` by a three-case `match` on the index; it is a general fact and
   went to `ToMathlib/Algebra/Polynomial/Taylor.lean`, next to Mathlib's
   `coeff_taylor_natDegree`. It is stated with `leadingCoeff`, not `Monic`, and holds
   unconditionally (the degree-zero case is `taylor_coeff_zero`).
2. **Newton polygon.** If the constant coefficient is zero, `0` is a root and the step is over.
   Otherwise choose `j₀ < n` with `f.coeff j₀ ≠ 0` minimising `order (f.coeff j) / (n - j)` and
   put `q = n - j₀`, `p = order (f.coeff j₀)`. `Polynomial.newtonShift f hq p` is the
   substitution `x ↦ x^q`, `Y ↦ x^p Y` divided by `x^(n p)`; `Polynomial.map_expand_comp` is the
   polynomial identity it satisfies, under the hypothesis that all the divisions are exact,
   which is exactly minimality of the slope.
3. **Hensel.** The reduction modulo `x` is monic of degree `n`, nonzero at `j₀ ≤ n - 2` and zero
   at `n - 1`, hence not `(Y - a)^n` (the Tschirnhaus computation again, now over `K`: it would
   give `n a = 0`, so `a = 0`, so the polynomial is `Y^n`, which has no `Y^{j₀}`). A root of the
   reduction therefore has multiplicity `m` with `1 ≤ m < n`; shifting it to the origin and
   applying `ms:hv-hensel` splits off a monic factor of degree exactly `m`, and the induction
   hypothesis applies.

Design decisions worth recording:

* **`p` and `q` are not put in lowest terms.** Taking `q := n - j₀` and `p := order (f.coeff j₀)`
  from one vertex is enough: what the substitution needs is `(n-j) p ≤ q · order (f.coeff j)` for
  all `j`, with equality at `j₀`, and both hold without `gcd p q = 1`. No `Nat.gcd`, no rational
  normal form.
* **The minimisation is done in `ℚ`**, with `Finset.exists_min_image` and the objective
  `fun j ↦ (order (f.coeff j)).toNat / (n - j)`, and turned back into `ℕ` by `div_le_div_iff₀`.
  Comparing the slopes directly in `ℕ` would need a custom total preorder.
* **No field of Puiseux series, no valuation, no Newton polygon as an object.** The ingredients
  are `PowerSeries.order`, division by a power of `X`, and Hensel.
* `newtonShift` and its lemmas are *not* private: they are the general Newton substitution and
  are the natural Mathlib API. The two genuinely internal declarations
  (`exists_isRoot_map_expand_step`, `exists_isRoot_map_expand_aux`) are `private`.

### New modules

* `ToMathlib/RingTheory/PowerSeries/Order.lean` — `PowerSeries.divXPow φ k` ("`φ / Xᵏ`", junk
  unless `k ≤ φ.order`), with `coeff_divXPow`, `divXPow_zero`, `zero_divXPow`,
  `constantCoeff_divXPow`, `divXPowOrder_eq_divXPow` and `X_pow_mul_divXPow`. It generalises
  Mathlib's `PowerSeries.divXPowOrder`, which is the case `k = φ.order` and is not enough: the
  Newton substitution divides by powers read off the polygon, not by the orders of the
  coefficients.
* `ToMathlib/RingTheory/PowerSeries/Inverse.lean` — `PowerSeries.mem_maximalIdeal_iff`: over a
  field, lying in the maximal ideal of `k⟦X⟧` is the vanishing of the constant coefficient.
* `ToMathlib/RingTheory/AdicCompletion/Completeness.lean` — the instance
  `IsAdicComplete (IsLocalRing.maximalIdeal k⟦X⟧) k⟦X⟧`, by rewriting with
  `PowerSeries.maximalIdeal_eq_span_X`. Without it Weierstrass preparation does not apply to
  `k⟦X⟧`.
* `ToMathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean` —
  `Polynomial.Monic.exists_monic_mul_of_notMem_maximalIdeal`, Hensel's factorization lemma over
  a complete local ring, in the Weierstrass case. Written by a subagent from a plan; the route
  that worked was `PowerSeries.exists_isWeierstrassFactorization`, then
  `IsWeierstrassFactorization.natDegree_eq_toNat_order_map` for the degree, then
  `IsWeierstrassFactorizationAt.algEquivQuotient` (injectivity) to get divisibility in `A[X]`
  rather than in `A⟦X⟧`, then `Monic.of_mul_monic_left`. The fallback route through
  `modByMonic` and `IsWeierstrassDivisorAt.eq_zero_of_mul_eq` was not needed.
* `ToMathlib/RingTheory/PowerSeries/NewtonPuiseux.lean` — the theorem, with
  `Polynomial.newtonShift` and its seven lemmas, `Polynomial.map_expand_comp`,
  `Polynomial.expandRingHom_comp_expandRingHom`, and the two root transfers
  `isRoot_map_expand_of_taylor` and `isRoot_map_expand_of_newtonShift`.

### Mathlib names confirmed (pinned `v4.33.1`)

`PowerSeries.expand`, `expand_mul`, `expand_X`, `expand_C`, `coeff_expand_mul`, `order_expand`
(stated as `p • φ.order`); `PowerSeries.order_eq_nat`, `nat_le_order`, `order_le`, `coeff_order`,
`coeff_of_lt_order`, `coe_toNat_order`, `order_eq_top`, `divXPowOrder`,
`coeff_zero_eq_constantCoeff_apply`, `X_dvd_iff`, `maximalIdeal_eq_span_X`,
`constantCoeff_C`; `IsAdicComplete (Ideal.span {X}) (PowerSeries R)` (in
`RingTheory/AdicCompletion/Completeness.lean`); `PowerSeries.exists_isWeierstrassFactorization`,
`IsWeierstrassFactorization.natDegree_eq_toNat_order_map`,
`IsWeierstrassFactorizationAt.algEquivQuotient`, `Polynomial.IsDistinguishedAt` (in
`RingTheory/Polynomial/Eisenstein/Distinguished.lean`); `Polynomial.taylor_apply`, `taylor_eval`,
`taylor_mul`, `natDegree_taylor`, `coeff_taylor_natDegree`, `map_taylor`, `hasseDeriv_coeff`;
`Polynomial.sum_over_range'`, `comp_eq_sum_left`, `pow_comp`, `coeff_mul_X_pow'`,
`C_mul_monomial`, `C_mul_X_pow_eq_monomial`, `monic_of_natDegree_le_of_coeff_eq_one`,
`natDegree_eq_of_le_of_coeff_ne_zero`, `Monic.of_mul_monic_left`, `Monic.comp_X_add_C`,
`Monic.natDegree_map`, `Monic.natDegree_eq_zero`, `pow_mul_divByMonic_rootMultiplicity_eq`,
`eval_divByMonic_pow_rootMultiplicity_ne_zero`, `rootMultiplicity_pos`, `dvd_iff_isRoot`,
`coeff_zero_eq_eval_zero`; `IsAlgClosed.exists_root`; `Finset.exists_min_image`;
`div_le_div_iff₀`; `ENat.mul_top`, `ENat.natCast_ne_top`.

### Searched for and missing / pitfalls

* **Missing from Mathlib:** anything Puiseux; Newton polygons; `HenselianLocalRing k⟦X⟧` (or
  "complete DVR ⇒ henselian") in any form; lifting coprime factorizations along a henselian ring
  (an explicit `TODO` in `RingTheory/Henselian.lean`); a `Valued`/`NormedField` instance on
  `HahnSeries`; the algebraic closure of `k((t))`.
* `div_le_div_iff` **does not exist** at this version; it is `div_le_div_iff₀`.
* `WithTop.mul_top` does not rewrite in `ℕ∞`; use `ENat.mul_top`.
* `lia` cannot do `(n - j) * p + p * j = n * p` — it is nonlinear. Use
  `rw [mul_comm p j, ← Nat.add_mul, Nat.sub_add_cancel hjn]`.
* **`AlgHom.toRingHom` is not the simp-normal form** (`AlgHom.toRingHom_eq_coe` is `@[simp]`, with
  the comment "make the coercion the simp-normal form"), so a statement written with
  `(expand e he).toRingHom` stops matching after any `simp`. But the ascription
  `(PowerSeries.expand e he : K⟦X⟧ →+* K⟦X⟧)` **does not elaborate**, because the implicit ring
  of `expand` is still a metavariable when the coercion is inserted. The spelling that works and
  is simp-stable is `(PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)`. Inside proofs,
  `RingHom.coe_coe` is what re-identifies `↑φ x` with `φ x`.
* **Inside `namespace PowerSeries`, `C` and `X` are the power-series ones**, and elaboration of a
  `Finset.sum` of polynomials whose coefficients are power series then fails with "typeclass
  instance problem is stuck". The file that mixes the two must live in `namespace Polynomial`
  (with `open scoped PowerSeries` for the `⟦X⟧` notation) and qualify `PowerSeries.X`,
  `PowerSeries.coeff`, `PowerSeries.expand`. At the root namespace with `open Polynomial` it
  fails as well.
* `PowerSeries.divXPowOrder` is a plain `def` in Mathlib but the same definition needs
  `noncomputable` here (`PowerSeries.coeff` is noncomputable outside Mathlib's own section).
* `k⟦X⟧` needs `open scoped PowerSeries`; a `ToMathlib` file that only states an instance still
  needs it.
* `taylor_apply` takes `r` then `f`, so `taylor_apply ((X - C a) ^ m)` silently fills `r`.
* `rw [← hb]` inside a goal where the rewritten term reappears under the rewrite target produces
  a nest; `conv_lhs => rw [← hb]` is what is wanted.
* `lake env lean` on a file whose `ToMathlib` dependency has never been built fails with "object
  file ... does not exist"; build the dependency once first.

### Build

`lake build`: 3797 jobs (was 3735), clean; the only `sorry` in the package is still
`HeltonVinnikov/Hanselka.lean:57`. `ToMathlib/` is now 44 modules, 128 lemmas, 8 definitions.

### Book

Two new milestone boxes in `papers/chapter-14/section-3/subsection-4.tex`, `ms:hv-hensel` and
`ms:hv-puiseux`, both `\statusdone`, inserted before `ms:hv-unramified`; the latter rewritten to
say what Newton–Puiseux now supplies and what the three remaining steps are (Laurent series,
the classification of the finite extensions of `ℝ((x))`, and Hanselka's Lemmas 3.3/3.4 — with
his own preordering proof of 3.4 described, since it avoids Newton–Puiseux entirely). Also: the
"word on size" paragraph, the chain summary in `chapter-14/section-2/subsection-3.tex`, five new
rows and one extended row in the file table of `chapter-A/section-1/subsection-3.tex`, the
counts in `chapter-A/section-2/subsection-1.tex` (forty-three modules, one hundred and
twenty-eight lemmas, eight definitions), and a fifth part of the `ms:tomathlib` narrative in
`chapter-2/section-1/subsection-4.tex`.

`make` green, 158 pages, both guards pass, no undefined references. The milestone header of a
box whose file is deep in `ToMathlib/` overflows the title line, so both new boxes name the
directory `ToMathlib/RingTheory/PowerSeries/` in the header (as `ms:tomathlib` already does) and
the files in the body.

### Open `sorry`s

`HeltonVinnikov.hanselka` only.

### Code review (subagent, read-only, on the six new/changed files), all findings applied

Five "must fix", all real:

1. **`Polynomial.expandRingHom_comp_expandRingHom` was a duplicate.** Mathlib has
   `PowerSeries.expand_mul_eq_comp` (`RingTheory/PowerSeries/Expand.lean`), the same equation for
   algebra homomorphisms. What was actually missing is only its image under `AlgHom.toRingHom`,
   which is what `Polynomial.map_map` needs; that is now the one lemma of the new
   `ToMathlib/RingTheory/PowerSeries/Expand.lean`, proved by `congrArg AlgHom.toRingHom`.
2. **`isRoot_map_expand_of_taylor` was a general lemma in the wrong file**, and far too
   specific: its proof never mentions `expand`. It is now
   `Polynomial.isRoot_map_of_taylor (φ : R →+* S) (hy : ((taylor c f).map φ).IsRoot y) :
   (f.map φ).IsRoot (y + φ c)` over two commutative semirings, in
   `ToMathlib/Algebra/Polynomial/Taylor.lean`.
3. **The Newton-substitution section needed only `CommRing`, not `Field`** (found independently
   at the same time). `PowerSeries.expand` is defined over a commutative ring, and every
   `newtonShift` lemma goes through — except `natDegree_newtonShift`, which needs
   `(1 : K⟦X⟧) ≠ 0` and so takes `[Nontrivial K]`. Only the descent needs
   `Field`/`IsAlgClosed`/`CharZero`.
4. **A merge-cost claim was wrong.** `ToMathlib/RingTheory/AdicCompletion/Completeness.lean`
   claimed the merge costs the import of `Mathlib/RingTheory/PowerSeries/Inverse.lean`; that
   file is already reachable from `AdicCompletion/Completeness.lean` through
   `MvPowerSeries/Equiv.lean` and `PowerSeries/Ideal.lean`, so the merge costs nothing. (This is
   the second review in a row to catch a wrong import-direction claim; check the path, do not
   guess.)
5. **Two dead `have`s** in the descent, `hq2 : 2 ≤ n - j₀` and `hψ`; Lean's `unusedVariables`
   linter does not fire on tactic `have`s. Removing `hq2` made `hn2 : 2 ≤ n` dead as well, and
   removing that too still compiles — the case `n = 1` never reaches the Newton polygon, because
   after the Tschirnhaus shift its constant coefficient *is* its second coefficient and the
   `f.coeff 0 = 0` branch fires. So the descent needs no lower bound on the degree at all.

Optional findings, all applied: `PowerSeries.mem_maximalIdeal_iff` is the elementwise form of
Mathlib's `PowerSeries.ker_coeff_eq_max_ideal` (not of `maximalIdeal_eq_span_X`), and is now
proved from it; `divXPowOrder` is the case `k = φ.order.toNat`, not `k = φ.order`; the
`NewtonPuiseux` module docstring now names its target file and its main results; and the stale
"two proofs" in the `Taylor.lean` docstring is gone. One finding was declined: stating the
Hensel lemma's hypothesis as `order (map (residue A) f) = m` instead of the two coefficient
conditions would be tidier in the abstract but is the wrong shape for the only caller.

Also fixed while applying: the docstring of `ToMathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean`
named `Polynomial.IsDistinguishedAt.algEquivQuotient` where the proof resolves to
`PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient` (a different isomorphism:
`A[X] ⧸ (P) ≃ A⟦X⟧ ⧸ (f)`, not `≃ A⟦X⟧ ⧸ (P)`), that module's redundant import was dropped,
and `ToMathlib.lean` had `Algebra.Polynomial.BigOperators` out of alphabetical order from an
earlier session.

### Next

`ms:hv-unramified` is no longer blocked on a missing theorem. What it needs, in order:

1. The Laurent-series form of Newton–Puiseux. Clear denominators (`Y ↦ x^{-N} Y` makes a monic
   polynomial over `K((x))` one over `K⟦x⟧`), then match the ramified substitution on
   `LaurentSeries = HahnSeries ℤ` — `HahnSeries.embDomainRingHom` along `n ↦ e * n` — with
   `PowerSeries.expand` across the coercion `K⟦x⟧ → K⸨x⸩`. Mathlib has
   `HahnSeries.embDomainRingHom`, `orderTop`, `order`, `leadingCoeff` and
   `LaurentSeries.val_le_one_iff_eq_coe`, so this is bookkeeping, not mathematics. The field of
   Puiseux series itself, if wanted, is then `⨆ n, (puiseuxEmb n).fieldRange` inside
   `HahnSeries ℚ K`, with `Subfield.mem_iSup_of_directed` for "every element lies in some
   `K((x^{1/n}))`".
2. The classification of the finite extensions of `ℝ((x))`.
3. Hanselka's Lemmas 3.3 and 3.4. 3.4 needs a preordering of `ℝ(x)` and the two orderings of
   `ℝ((x))`, neither of which Mathlib has; 3.3 needs the classification and the fact that a real
   closure embeds the roots.

Outside that chain: `ms:hv-classgroup` is still blocked on Jacobians, `ms:hv-main` needs it, and
chapter 6 of the main library (`Curve/Defect.lean`, the consumer of `heltonVinnikov`) is the
next chapter.

## Follow-up prompt: the Laurent-series form of Newton–Puiseux

> Let's continue with the Laurent series step. Please take care of code quality as the codebase
> is getting large.

### What was done

Step 1 of the "Next" list above, `ms:hv-laurent` in the book: Newton–Puiseux over `K((x))`. Two
new modules under `ToMathlib/RingTheory/`, eleven lemmas and one definition, no `sorry`. Nothing
in `HeltonVinnikov/` changed; nothing was committed.

### The statement

```lean
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

theorem LaurentSeries.exists_splits_map_expand {f : K⸨X⸩[X]} (hf : f.Monic) :
    ∃ (e : ℕ) (he : e ≠ 0), (f.map (expand K e he)).Splits

theorem LaurentSeries.exists_isRoot_map_expand {f : K⸨X⸩[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    ∃ (e : ℕ) (he : e ≠ 0) (y : K⸨X⸩), (f.map (expand K e he)).IsRoot y
```

Two differences from the power-series form, both forced by the ring:

* `K⸨X⸩` is a field, so the conclusion is Mathlib's `Polynomial.Splits` (the unary predicate at
  this version, no ring hom argument). That is strictly more usable than the `∏ i : Fin n,
  (X - C (y i))` of the power-series form, and it makes the root form a three-line corollary
  (`Splits.roots_ne_zero`, `Multiset.exists_mem_of_ne_zero`, `isRoot_of_mem_roots`) instead of a
  second induction. **The duplicated induction the power-series file does for its splitting form
  is therefore not repeated here**, which was the main code-quality question of this step.
* The names are in `namespace LaurentSeries`, not `Polynomial.Monic`, because
  `Polynomial.Monic.exists_isRoot_map_expand` is already taken by the power-series form and
  means a different substitution.

### New modules

`ToMathlib/RingTheory/LaurentSeries.lean` (destined for `Mathlib/RingTheory/LaurentSeries.lean`;
the merge costs one import, `RingTheory/PowerSeries/Expand.lean`, checked not to import Laurent
series, so no cycle; `Algebra/Polynomial/Lifts.lean` and `RingTheory/Polynomial/ScaleRoots.lean`
are already reachable from there):

* `mem_range_ofPowerSeries_iff`: `x ∈ Set.range (ofPowerSeries ℤ R) ↔ ∀ n < 0, x.coeff n = 0`.
* `mul_single_mem_range_ofPowerSeries`: `0 ≤ k + x.order → x * single k 1 ∈ range`.
* `exists_scaleRoots_single_mem_lifts`: clearing denominators, packaged as
  `∃ N, f.scaleRoots (single (N : ℤ) 1) ∈ Polynomial.lifts (ofPowerSeries ℤ R)`, over `[Semiring R]`.
* `expand R e he : R⸨X⸩ →+* R⸨X⸩` with `expand_single`, `coeff_expand_mul`,
  `coeff_expand_of_not_dvd`, `expand_C`, and over a `CommRing` the compatibility
  `expand_ofPowerSeries` and its ring-hom form `expand_comp_ofPowerSeries`.

`ToMathlib/RingTheory/LaurentSeries/NewtonPuiseux.lean` (a new Mathlib file; kept separate from
the power-series one because `Mathlib/RingTheory/LaurentSeries.lean` is a far heavier import
than the power-series statement needs — 2435 transitive imports against 1810): the two theorems
above.

### The proof, and why it is short

Clear denominators and quote `Polynomial.Monic.exists_map_expand_eq_prod`. In detail:

1. `exists_scaleRoots_single_mem_lifts`: `(f.scaleRoots (X ^ N)).coeff j = f.coeff j * X ^ ((n - j) * N)`,
   which is a power series once `N ≥ -order (f.coeff j)`, because `n - j ≥ 1` below the degree.
   `N` is `(Finset.range (n + 1)).sup fun j ↦ (f.coeff j).order.natAbs`. At and above the degree
   `n - j = 0` and the order is `0` (`order_one` for `j = n` by monicity, `order_zero` above).
2. `Polynomial.lifts_and_natDegree_eq_and_monic` turns "every coefficient is in the range" into
   an actual monic `F : K⟦X⟧[X]` of the same degree. No hand-rolled preimage.
3. The power-series theorem splits `F` after `X ↦ X ^ e`.
4. Map down with `expand_comp_ofPowerSeries` and `Polynomial.map_map`; `Polynomial.map_scaleRoots`
   moves the scaling outside; `Splits.prod` of `Splits.X_sub_C` gives `Splits` of the scaled
   polynomial.
5. Unscale with `Polynomial.Splits.scaleRoots` — which is in Mathlib — at `single (-(e * N)) 1`,
   using `scaleRoots_mul`, `single_mul_single`, `single_zero_one`, `scaleRoots_one`.

### Design decisions

* **`expand` is a `RingHom`, not an `AlgHom`.** `HahnSeries.embDomainAlgHom` produces
  `@AlgHom R R⸨X⸩ R⸨X⸩ … instAlgebra instAlgebra`, but the instance Lean picks for
  `Algebra R R⸨X⸩` is `HahnSeries.powerSeriesAlgebra ℤ R`, and the two are **not** defeq
  (`instAlgebra`'s `algebraMap` is `HahnSeries.C`, `powerSeriesAlgebra`'s is
  `ofPowerSeries ∘ PowerSeries.C`); the `AlgHom` version is a type mismatch at elaboration. A
  genuine Mathlib diamond, recorded in the module docstring. A `RingHom` is also exactly what
  `Polynomial.map` consumes, which removed all the `AlgHom.toRingHom` coercion friction the
  power-series file has, so the Laurent statements need no type ascription at all.
* **`R` explicit in `expand R e he`**, unlike `PowerSeries.expand`, for the same reason the
  power-series file has to write `(PowerSeries.expand (R := K) e he : K⟦X⟧ →+* K⟦X⟧)`.
* **`exists_scaleRoots_single_mem_lifts` lives in the `LaurentSeries` module**, not in the
  Newton–Puiseux one: it is a fact about Laurent series and polynomials with no algebraic
  closure in sight, and the import check above shows it costs the merge nothing there.
* `expand_C` is not used by anything; it is kept because it is what the docstring's claim that
  the substitution is a `K`-algebra map in substance, not in type, actually says.

### Mathlib names confirmed (pinned `v4.33.1`)

* `HahnSeries.embDomainRingHom (f : Γ →+ Γ') (hfi) (hf) : R⟦Γ⟧ →+* R⟦Γ'⟧`, with
  `embDomainRingHom_apply`, `embDomain_single`, `embDomain_coeff`, `embDomain_of_notMem_range`,
  `embDomainRingHom_C`; `embDomainAlgHom` exists too (see the diamond above).
* `HahnSeries.single_pow`, `single_mul_single`, `single_zero_one`, `single_ne_zero`,
  `coeff_mul_single`, `coeff_single_mul`, `order_one`, `order_zero`, `order_single`,
  `coeff_eq_zero_of_lt_order`, `coeff_eq_zero_of_lt_orderTop`, `orderTop_le_of_coeff_ne_zero`.
* `PowerSeries.coeff_coe (i : ℤ) : (↑f).coeff i = if i < 0 then 0 else coeff i.natAbs f` — the
  bridge every coefficient computation goes through; `LaurentSeries.coeff_coe_powerSeries`,
  `powerSeriesPart`, `single_order_mul_powerSeriesPart`, `X_order_mul_powerSeriesPart`.
* `Polynomial.lifts`, `lifts_iff_coeff_lifts`, `lifts_and_natDegree_eq_and_monic`.
* `Polynomial.scaleRoots`, `coeff_scaleRoots`, `natDegree_scaleRoots`, `monic_scaleRoots_iff`,
  `map_scaleRoots`, `scaleRoots_mul`, `scaleRoots_one`, `X_sub_C_scaleRoots`, `roots_scaleRoots`,
  and — the lemma that made step 5 one line — **`Polynomial.Splits.scaleRoots`**.
* `Polynomial.Splits` is unary at this version (`f ∈ Submonoid.closure ({C a} ∪ {X + C a})`),
  with `Splits.prod`, `Splits.X_sub_C`, `Splits.map`, `Splits.roots_ne_zero`,
  `splits_iff_card_roots`, `splits_iff_exists_multiset'`.
* `mul_le_mul_iff_of_pos_left (h : 0 < a) : a * b ≤ a * c ↔ b ≤ c`.
* `LaurentSeries` already has `IsFractionRing K⟦X⟧ K⸨X⸩`, a `Valued K⸨X⸩ ℤᵐ⁰` instance and the
  comparison with the adic completion of `RatFunc`; none of it was needed.

### Searched for and missing / pitfalls

* Mathlib has no `LaurentSeries.expand`, no `X` for Laurent series (it is `single 1 1`), and no
  characterization of the image of `ofPowerSeries` — hence the first two lemmas.
* `mul_le_mul_left` at this version is not the iff; `mul_le_mul_iff_of_pos_left` is.
  `mul_le_mul_left_iff_of_pos` does not exist.
* `Int.neg_natAbs_le` does not exist; use `neg_abs_le` with `Int.abs_eq_natAbs`.
* `lia` cannot prove `(N : ℤ) ≤ (n - j) * N` (nonlinear); supply it as a `have` with
  `le_mul_of_one_le_left`, after which `lia` closes the rest.
* `positivity` does not prove `¬ (a < 0)`; wrap it as `not_lt.2 (by positivity)`.
* A file that mixes `Polynomial` and `HahnSeries` hits the same `C` clash the power-series file
  hit: `open HahnSeries hiding C` with `open Polynomial` is what works, and the `C` that has to
  be written out is `Polynomial.C`. In the `LaurentSeries` module, where `Polynomial` is only
  needed for the `R[X]` notation, `open scoped Polynomial` suffices — without it `R⸨X⸩[X]`
  elaborates to nonsense with a metavariable and the error is "Invalid field notation".
* `set` on `f.natDegree` and friends inside the main proof caused `(deterministic) timeout at
  whnf`; the proof does no `set` and passes the bound `N` around as an `obtain`ed witness.
  Dividing by the unit `s⁻¹` was likewise replaced by multiplying by `single (-k) 1`, which
  avoids the `Field K⸨X⸩` instance entirely.
* **The book cannot print `K⸨X⸩`.** U+2E28/U+2E29 have no glyph in `latinmodern-math.otf` (nor
  U+2987/U+2988), so `make check-glyphs` would drop them silently from `\lean{}` and
  `\lstuniRanges` does not cover U+2E00–U+2E7F either. The listings spell the type
  `(LaurentSeries K)[X]`, which is valid Lean, and the box says why.

### Build

`lake build`: 3813 jobs, "Build completed successfully", the only warning the pre-existing
`HeltonVinnikov/Hanselka.lean:57: declaration uses 'sorry'`. No linter warning in the new files.
The four displayed listings were checked to elaborate in a scratch file.

`make` in `papers/`: 158 pages, `check-listings` (175 files) and `check-glyphs` both pass, no
undefined reference, overfull hboxes 14 → 12.

### Book

* New Milestone `ms:hv-laurent`, "Newton–Puiseux over Laurent series", header path
  `ToMathlib/RingTheory/`, `\statusdone`, inserted between `ms:hv-puiseux` and
  `ms:hv-unramified` in `papers/chapter-14/section-3/subsection-4.tex`.
* `ms:hv-unramified` rewritten: its first of three steps is gone, two remain, and its `\deps` is
  now `ms:hv-sylvester`, `ms:hv-laurent` (the edge to `ms:hv-puiseux` is now implied).
* `papers/chapter-14/section-2/subsection-3.tex`: the chain summary.
* `papers/chapter-A/section-1/subsection-3.tex`: two new file-table rows.
* `papers/chapter-A/section-2/subsection-1.tex`: forty-six modules, one hundred and forty
  lemmas, nine definitions.
* `papers/chapter-2/section-1/subsection-4.tex`: a sixth part of the `ms:tomathlib` narrative.

### Open `sorry`s

One, unchanged: `HeltonVinnikov.hanselka` in `HeltonVinnikov/Hanselka.lean`.

### Next

`ms:hv-unramified` now needs only:

1. The classification of the finite extensions of `ℝ((x))`: one is `ℂ((x))`, of degree two, the
   rest are `ℝ((x^{1/e}))` and `ℂ((x^{1/e}))`. `ms:hv-laurent` gives the splitting over `ℂ((x))`
   that this rests on; what is missing is the descent from `ℂ` to `ℝ` and the embeddings.
2. Hanselka's Lemmas 3.3 and 3.4, which need a preordering of `ℝ(x)` and the two orderings of
   `ℝ((x))` — neither in Mathlib, and the real remaining work of the milestone.

Outside that chain, unchanged: `ms:hv-classgroup` is blocked on Jacobians, `ms:hv-main` needs
it, and chapter 6 of the main library (`Curve/Defect.lean`) is the next chapter.

## Follow-up prompt: the finite extensions of `K((x))`

> Now let's work on the classification of the finite extensions of `ℝ((x))`. Please take care of
> code quality as the codebase is getting large.

### What was done

The first of the two remaining steps of `ms:hv-unramified`, in its algebraically closed form,
which is the substance of it: **every finite extension of `K⸨X⸩`, for `K` algebraically closed of
characteristic zero, is one of the ramified extensions `K((x)) ⊆ K((x^{1/e}))`**. Over `ℝ` what
this session adds is the embedding half — every finite extension of `ℝ((x))` is *contained* in a
`ℂ((x^{1/e}))`. Identifying which subfield it is (the descent along the conjugation) is not done
and is the next milestone; see "Next".

New book milestone `ms:hv-ramified` (Milestone 14.10), on printed page 131.

### The statements

```lean
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
variable {L : Type*} [Field L] [Algebra K⸨X⸩ L] [FiniteDimensional K⸨X⸩ L]

theorem LaurentSeries.exists_ringEquiv_expand :
    ∃ (e : ℕ) (he : e ≠ 0) (φ : L ≃+* K⸨X⸩),
      ∀ z : K⸨X⸩, φ (algebraMap K⸨X⸩ L z) = expand K e he z

theorem LaurentSeries.exists_ringHom_mapRingHom (f : R →+* C) :
    ∃ (e : ℕ) (he : e ≠ 0) (ψ : M →+* C⸨X⸩), ∀ z : R⸨X⸩,
      ψ (algebraMap R⸨X⸩ M z) = expand C e he (HahnSeries.mapRingHom f z)
```

There is no field of Puiseux series anywhere: `K((x^{1/e}))` is `K⸨X⸩` regarded as an extension
of itself along `LaurentSeries.expand K e`, exactly as in the sixth part, so "is isomorphic to
`K((x^{1/e}))`" is "is isomorphic to `K⸨X⸩` as an algebra over `expand K e`", which is what the
`∀ z, φ (algebraMap z) = expand K e he z` says.

### New modules

* `ToMathlib/RingTheory/HahnSeries/Multiplication.lean` — `HahnSeries.mapRingHom`, the
  coefficientwise map bundled as a ring homomorphism. Mathlib has `HahnSeries.map` and proves it
  multiplicative and unital, but only as separate lemmas.
* `ToMathlib/RingTheory/LaurentSeries/Ramified.lean` — the extension `K((x^e)) ⊆ K((x))`:
  `basisExpand` (the basis `1, X, …, X^(e-1)`), `finrank_fieldRange_expand` (the degree is `e`),
  `rescale_eq_self_iff` (a rescaling by a primitive `e`-th root of unity fixes exactly the series
  in `X^e`) and `rescaleAlgHom` (a rescaling as an algebra homomorphism over that subfield).
* `ToMathlib/RingTheory/LaurentSeries/FiniteExtension.lean` — the two theorems above.
* `ToMathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean` — `exists_ringHom_of_isRoot`: a ring
  homomorphism out of `F` extends to a simple extension `F⟮α⟯ = L` once a root of the image of
  the minimal polynomial is given. Mathlib extends homomorphisms into algebraically closed
  fields and into splitting fields, but not this elementary case, which is `AdjoinRoot.lift`
  transported along `IntermediateField.adjoinRootEquivAdjoin`.
* `ToMathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean` — an algebraically closed field in
  which `n` is invertible has a primitive `n`-th root of unity. Two lines from
  `Polynomial.isRoot_cyclotomic_iff`; Mathlib has the statement only for cyclotomic extensions
  (`IsCyclotomicExtension.exists_prim_root`).

Additions to existing modules: `LaurentSeries.rescale` (the substitution `X ↦ u * X`, the
Laurent analogue of `PowerSeries.rescale`, which cannot be used because the exponents are
negative) with its API, `expand_injective`, `expand_expand`, `expand_congr`,
`mem_range_expand_iff`, `exists_sum_expand_mul_single` and
`eq_zero_of_sum_expand_mul_single_eq_zero` (the basis), `mapRingHom_expand`; and in
`ToMathlib/RingTheory/PowerSeries/Expand.lean`, `mem_range_expand_iff` and
`exists_sum_expand_mul_X_pow`.

### The proof, and why it needs no Galois theory

The classification is usually deduced from the Galois correspondence for the cyclic extension
`K((x^{1/e}))|K((x))`. That is not what is done here. Two concrete facts replace it:

1. *The degree.* Splitting a Laurent series by the residue class of its exponent modulo `e`
   writes it uniquely as `∑_{j<e} c_j(x^e) x^j`, so `1, x, …, x^(e-1)` is a basis of `K⸨X⸩` over
   the subfield of series in `x^e` and the degree is `e`. The decomposition is proved for *power*
   series first (`PowerSeries.exists_sum_expand_mul_X_pow`), where the components are
   `PowerSeries.mk fun t ↦ coeff (p * t + j)` and nothing has to be checked, and transported by
   multiplying by a large enough power of `x` — the same trick as the sixth part's clearing of
   denominators. Doing it directly over `ℤ` would need a partially-well-ordered support for each
   component, which is exactly what this avoids.
2. *The automorphisms.* `LaurentSeries.rescale u`, `∑ aₙ xⁿ ↦ ∑ uⁿ aₙ xⁿ`, is a ring
   automorphism for a unit `u`, and for `u` a primitive `e`-th root of unity its fixed series are
   exactly the series in `x^e`. So there are `e` automorphisms over the base.

Then: a generator `α` of `L` has a minimal polynomial with a root `y ∈ K⸨X⸩` after some
`x ↦ x^e` (`ms:hv-laurent`), which gives an embedding `ψ : L →+* K⸨X⸩` over `expand K e`; take
`e` least. Minimality makes the stabiliser of `y` among the `e` rescalings trivial — a rescaling
by `u ≠ 1` fixing `y` makes `y` a series in `x^d`, `d = orderOf u > 1`, and then `e / d` would
do, which is the induction step. So the `e` rescalings send `y` to `e` *distinct* roots of
`minpoly` of `y` over the base, whence `[base(y) : base] ≥ e = [K⸨X⸩ : base]`, whence
`base(y) = ⊤`, whence `ψ` is onto. The descent is a strong induction on `e`; no `Nat.find`, no
decidability.

The count replaces the Galois correspondence because it only ever needs a *lower* bound on the
degree of one element, which distinct conjugates give, together with the *exact* degree of the
whole extension, which the basis gives.

### Design decisions

* **The image of `expand`, not a type synonym.** The base field is `(expand K e he).fieldRange`,
  a `Subfield K⸨X⸩`, over which `K⸨X⸩` is an algebra by Mathlib's instance for subfields; the
  intermediate fields are `IntermediateField ↥(…) K⸨X⸩`. This keeps `Module.finrank`,
  `IntermediateField.adjoin.finrank` and `IntermediateField.eq_of_le_of_finrank_eq` available
  with no transport. The alternative, a type synonym for `K((x^{1/e}))` with its own algebra
  instance, would have meant carrying an `Algebra K⸨X⸩ K⸨X⸩` instance that is not the identity —
  a diamond with the standard one.
* **`exists_ringHom_of_isRoot` was generalised out of the proof.** It was first written with
  `expand K e he` in place of an arbitrary `g : F →+* M`; generalising it costs nothing, makes it
  a `ToMathlib/FieldTheory/` lemma rather than a private helper, and is what lets the same
  argument serve the `ℝ → ℂ` embedding.
* **Minimal `e` by strong induction, not by `Nat.find`.** The predicate "there is a root after
  `x ↦ x^e`" mentions `e ≠ 0` inside the substitution, so `Nat.find` would have needed a
  decidable predicate with a dependent proof inside it. `Nat.strong_induction_on` over `e` with
  the root as a universally quantified argument says the same thing and is what the descent step
  wants anyway.
* **`HahnSeries.mapRingHom` rather than an ad-hoc `ℝ → ℂ` map**, so that the embedding theorem is
  stated for any `f : R →+* C` into an algebraically closed field of characteristic zero, with
  `ℝ ⊆ ℂ` as the case the subproject needs.

### Mathlib names confirmed

`Finset.antidiagonal` for PWO sets with `Finset.mem_antidiagonal`, `antidiagonal_mono_left`,
`antidiagonal_mono_right`; `HahnSeries.coeff_mul`, `coeff_mul_left'`, `coeff_mul_right'`,
`coeff_mul_order_add_order`, `mem_support`, `coeff_one`, `coeff_single`, `map`, `map_mul`,
`map_one`; `Units.mul_right_eq_zero`, `mul_eq_right₀`; `IsPrimitiveRoot.zpow_eq_one_iff_dvd`,
`pow_inj`, `orderOf`, `coe_units_iff`, `isUnit`; `Polynomial.isRoot_cyclotomic_iff`,
`degree_cyclotomic_pos`; `Polynomial.card_le_degree_of_subset_roots`, `mem_roots`,
`eval₂_at_apply`, `aeval_algHom_apply`, `natDegree_map`, `Monic.natDegree_map`;
`minpoly.natDegree_le`, `natDegree_pos`, `ne_zero`, `aeval`; `Field.exists_primitive_element`,
`IntermediateField.adjoinRootEquivAdjoin`, `adjoinRootEquivAdjoin_apply_root`, `topEquiv`,
`equivOfEq`, `adjoin.finrank`, `finrank_top'`, `adjoin_le_iff`, `eq_of_le_of_finrank_eq`,
`mem_top`; `Subfield.toIntermediateField`; `RingHom.fieldRange`, `mem_fieldRange`,
`mem_fieldRange_self`, `charZero`; `Module.Basis` (not `Basis`), `Basis.mk`,
`Module.finrank_eq_card_basis`, `Module.Finite.of_basis`, `Fintype.linearIndependent_iff`,
`Submodule.mem_span_range_iff_exists_fun`; `algebraRat.charZero`; `Int.eq_zero_of_abs_lt_dvd`;
`PowerSeries.coeff_mul_X_pow'`, `coeff_expand`, `coeff_expand_mul`, `coeff_expand_of_not_dvd`.

### Searched for and missing / pitfalls

* **`lake env lean` does not apply `lakefile.toml`'s `leanOptions`.** A file that typechecks
  under `lake env lean` can fail under `lake build`: `relaxedAutoImplicit = false` and the
  Mathlib linter set are passed only by the latter. Twice in this session a section variable
  that had gone out of scope (`he`) was silently auto-bound under `lake env lean` and rejected by
  `lake build`. Verify with `lake build <module>`, not `lake env lean`.
* Mathlib has **no bundled ring homomorphism for `HahnSeries.map`**, no order or valuation-free
  statement of the degree of `K((x)) | K((x^e))`, and **nothing at all about the finite
  extensions of a Laurent series field**; `Mathlib/RingTheory/Valuation/Extension.lean` and
  `RamificationGroup.lean` do not cover complete discretely valued fields in the form needed, and
  `Mathlib/FieldTheory/IsRealClosed/Basic.lean` is still only the definition plus square roots
  (no Artin–Schreier, so the general real closed base is out of reach).
* `HahnSeries.map_one` needs `[MonoidWithZero R]`, so a bundled `mapRingHom` needs `Semiring`,
  not `NonAssocSemiring`; and the bundled coercions (`f.toMonoidWithZeroHom` etc.) do not unify
  with `f` inside `HahnSeries.map` unless the goal is first fixed with `change`.
* `Finset.mem_val` is an `Eq` of propositions, not an `Iff`, so `.1` does not apply: use
  `Finset.mem_def.2` to pass from `z ∈ s.val` to `z ∈ s`.
* `minpoly.natDegree_le` names its ring arguments `A` and `B`, not `K` and `E`.
* `IntermediateField.finrank_top` is `finrank ↥⊤ E = 1`; the one that says
  `finrank F ↥⊤ = finrank F E` is `finrank_top'`.
* `rw [← finrank_fieldRange_expand he]` fails with "motive is not type correct" because `e`
  occurs in the proof argument of `expand K e he`; rewrite the `finrank` term forward in a
  hypothesis instead.
* `congr 2` on `A * single a 1 = A * single b 1` leaves `single a = single b`, an equation of
  functions, not `a = b`; rewrite the index with a `show … from by push_cast; ring` instead.
* `ring` that closes a goal only through `ring_nf` reports "the `ring` tactic failed" as an
  *info*, and the build still succeeds — easy to miss in `lake build` output.
* `lia` cannot see through `Nat.div`/`Nat.mod` with a variable modulus: supply
  `Nat.div_add_mod m p` as a hypothesis first, then it treats the quotient and remainder as
  atoms.
* An `omit … in` line goes *before* the docstring of the declaration it applies to, not between
  the docstring and the `theorem`.

### Build

`lake build`: 3832 jobs, no errors, no linter warnings; the only `sorry` is the pre-existing
`HeltonVinnikov/Hanselka.lean:57`. `papers/`: `make` green at 160 pages, `check-listings` (175
files) and `check-glyphs` both pass, no undefined references, twelve overfull hboxes (unchanged).
Nothing is committed; everything is in the working tree.

### Book

* New Milestone `ms:hv-ramified`, "The finite extensions of $K((x))$" (Milestone 14.10, printed
  page 131), between `ms:hv-laurent` and `ms:hv-unramified`, in
  `papers/chapter-14/section-3/subsection-4.tex`.
* `ms:hv-unramified` rewritten: its first step is now "finish the classification over `ℝ`", its
  `\deps` gains `ms:hv-ramified`, and — see "Next" — it records that Hanselka's Lemma 3.4 does
  not in fact need the classification. The same edit fixes a misattribution in the old text,
  which called the preordering transfer Lemma 3.4; it is Lemma 3.3.
* `papers/chapter-14/section-2/subsection-3.tex`: the chain summary, now a seventh part.
* `papers/chapter-A/section-1/subsection-3.tex`: five new file-table rows, two rows extended.
* `papers/chapter-A/section-2/subsection-1.tex`: fifty-one modules, one hundred and sixty-four
  lemmas, twelve definitions.
* `papers/chapter-2/section-1/subsection-4.tex`: a seventh part of the `ms:tomathlib` narrative.

### Open `sorry`s

One, unchanged: `HeltonVinnikov.hanselka` in `HeltonVinnikov/Hanselka.lean`.

### Next

Two things, and the second may make the first unnecessary.

1. **The descent from `ℂ((x))` to `ℝ((x))`.** What is missing is the identification of the image
   of the embedding `ψ : L →+* ℂ⸨X⸩`: it is either all of `ℂ((x^{1/e}))` or the fixed field of
   an involution `conj ∘ rescale ζ`, which after rescaling by a square root of `ζ` is
   `ℝ((x^{1/e}))` up to the sign of `x`. The plan worked out this session: apply the same orbit
   count to the group of `2e` maps `rescale ζ` and `conj ∘ rescale ζ`; the reflection case is
   cheap, because rescaling by `ω` with `ω² = ζ` turns the fixed root into a *real* one and the
   argument runs over `ℝ⸨X⸩` with the degree `e` already proved; the rotation-only case needs
   `finrank ((expand ℂ e).comp mapC).fieldRange ℂ⸨X⸩ = 2 * e`, which follows from the tower
   `F ⊆ F(C i) = (expand ℂ e).fieldRange ⊆ ℂ⸨X⸩` and `minpoly F (C i) = X² + 1`. Estimated at
   another module's worth of work.
2. **Hanselka's Lemma 3.4 without the classification.** Working out the above turned up a
   shorter route to what the classification was *for*. Say that `f : ℝ⸨X⸩[Y]` is real rooted
   when `f.map (expand ℝ e he)` splits over `ℝ⸨X⸩` for some `e` — which is exactly "all roots lie
   in the real closure", since the real closure of `ℝ((x))` is the union of the `ℝ((x^{1/e}))`.
   Let `y` be a root of `f.map (expand e)`. The rescalings `rescale ζ`, `ζ^e = 1`, fix the
   coefficients of `f.map (expand e)`, so they permute its roots; every root is real by
   hypothesis, so `ζ^n * y_n ∈ ℝ` for every `n` and every `ζ`, and taking `ζ` primitive forces
   `y_n = 0` unless `e ∣ 2n`. So `f` splits over `ℝ((x^{1/2}))`. The second ordering of `ℝ((x))`
   is the substitution `x ↦ -x`, that is `rescale (-1)`, and applying the hypothesis to the
   twisted polynomial kills the remaining square root. This needs only `rescale` and
   `mem_range_expand_iff`, both proved, and no classification of extensions at all. It is
   written up in the `ms:hv-unramified` box.

   What it does *not* remove is Hanselka's Lemma 3.3, the transfer from "real rooted at every
   real point near `a`" to "real rooted over `ℝ((x))`", which is still the preordering argument
   and still needs a preordering of `ℝ(x)` and the two orderings of `ℝ((x))` — neither in
   Mathlib. That remains the real work of `ms:hv-unramified`.

Outside that chain, unchanged: `ms:hv-classgroup` is blocked on Jacobians, `ms:hv-main` needs
it, and chapter 6 of the main library (`Curve/Defect.lean`) is the next chapter.

## Follow-up prompt: is the descent to `ℝ((x))` needed? (Hanselka's Lemma 3.4)

> Then first figure out if the descent from `ℂ((x))` to `ℝ((x))` is really needed in our
> formalization. If it is required, please work on it. If it is not, then we may move onto the
> next step.

### The answer: it is not needed, and the evidence is a proof of what it was for

Hanselka uses the classification of the finite extensions of `ℝ((x))` in exactly one place, the
proof of his Lemma 3.4 ("over `ℝ((x))` every real rooted polynomial splits into linear
factors"): *any finite field extension of `ℝ((x))` either contains `ℂ` or is of the form
`ℝ((x^{1/e}))`, and both have non-real embeddings unless `e = 1`*. Lemma 3.3 (the transfer from
a neighbourhood of a real point) and Corollary 3.5 (from the splitting to the absence of real
ramification) do not mention it. So the question reduces to whether Lemma 3.4 can be had without
it — and it can: the rescalings of `ms:hv-ramified` prove it directly. That is now formalized,
so the descent is not on the critical path of any milestone and was deliberately left undone.

### What was proved

`ToMathlib/RingTheory/LaurentSeries/Real.lean` (new, 137 lines):

```lean
theorem LaurentSeries.splits_of_splits_map_expand_rescale_neg_one {f : ℝ⸨X⸩[X]}
    {e : ℕ} (he : e ≠ 0) (hsplit : (f.map (expand ℝ e he)).Splits)
    {d : ℕ} (hd : d ≠ 0)
    (hsplit' : ((f.map (rescale (-1))).map (expand ℝ d hd)).Splits) :
    f.Splits
```

with the halfway statement `LaurentSeries.splits_map_expand_two` (one ordering already forces a
splitting over `ℝ((x^{1/2}))`) and the two auxiliary complexification lemmas
`im_zpow_eq_zero_of_rescale_mem_range` and `rescale_mem_range_of_isRoot`.

This is Hanselka's Lemma 3.4 with the real closure replaced by the concrete family
`ℝ((x^{1/e}))`, exactly as `ms:hv-puiseux` replaces the field of Puiseux series by `expand`:
the real closure of `ℝ((x))` for either ordering *is* the union of the `ℝ((x^{1/e}))`, but that
identification is nowhere formalized and nowhere used — it is only the reason the hypothesis
deserves the name "real rooted". Both hypotheses are necessary: `t² - x` splits over
`ℝ((x^{1/2}))` and not over `ℝ((x))`, and it is the second hypothesis that fails for it.

### The proof

Two ingredients, both from `ms:hv-ramified`:

1. *The orbit argument over `ℂ`.* Complexify (`HahnSeries.mapRingHom Complex.ofRealHom`). A
   rescaling `rescale ζ` with `ζ^e = 1` fixes every coefficient of `f.map (expand ℝ e he)`
   (`rescale_expand`, `mapRingHom_expand`), so it permutes the roots of the complexification;
   all of those roots are complexifications of real ones, because the polynomial splits over
   `ℝ⸨X⸩` (`Splits.roots_map_of_injective`). Comparing coefficients, `ζ^n * y_n` is real for
   every root `y` and every `n`, and a root of unity that is real is `±1`, so `y_n = 0` unless
   `e ∣ 2n` (`IsPrimitiveRoot.dvd_two_mul_of_im_zpow_eq_zero`). Doubling `e` first makes this
   say `y ∈ Set.range (expand ℝ e he)`, whence a splitting over `ℝ((x^{1/2}))`.
2. *The second ordering.* Over `ℂ`, `expand 2 ∘ rescale (-1) = rescale I ∘ expand 2` — the
   passage from one square root of `x` to the other — so the roots of the twisted polynomial are
   the `rescale I` of the roots of the first. Running the same coefficient comparison with `I`,
   a primitive fourth root of unity, gives `4 ∣ 2n`, i.e. `y_n = 0` for odd `n`.

Both descents are one lemma, `LaurentSeries.splits_of_splits_map_expand` (new, in
`Ramified.lean`): a polynomial splits once it splits after `X ↦ X ^ e` and every root there is a
series in `X ^ e`. Its proof is `Polynomial.splits_iff_exists_multiset` with the multiset
`(f.map (expand K e he)).roots.map (Function.invFun (expand K e he))`, mapped back along the
injective `expand` (`Polynomial.map_injective`).

### New and changed modules

* `ToMathlib/RingTheory/LaurentSeries/Real.lean` — new; the three statements above plus the two
  complexification lemmas.
* `ToMathlib/RingTheory/RootsOfUnity/Complex.lean` — new, one lemma:
  `IsPrimitiveRoot.dvd_two_mul_of_im_zpow_eq_zero`. It is about roots of unity in `ℂ` and not
  about Laurent series at all, so by the placement rule it goes to its own mirrored file
  (`Mathlib/RingTheory/RootsOfUnity/Complex.lean`, which already has
  `Complex.isPrimitiveRoot_I`), not to the file that needs it.
* `ToMathlib/RingTheory/LaurentSeries/Ramified.lean` — `splits_of_splits_map_expand`.
* `ToMathlib/RingTheory/LaurentSeries.lean` — `expand_comp_expand` and `expand_eq_expand` (the
  ring-homomorphism forms of `expand_expand` and `expand_congr`, which is what
  `Polynomial.map_map` consumes), `expand_rescale` (`expand e ∘ rescale (u ^ e) = rescale u ∘
  expand e`) and `mapRingHom_rescale`.

Eleven lemmas, no new definitions. In particular no `SplitsPuiseux` predicate was introduced:
packaging the hypothesis as "splits after some `expand`" would add API to `ToMathlib/` that only
the Helton–Vinnikov subproject wants, and the subproject can define it in its own vocabulary
when `HeltonVinnikov/Unramified.lean` is written.

### Mathlib names confirmed (pinned `v4.33.1`)

* `Polynomial.splits_iff_exists_multiset`, `Polynomial.Splits.eq_prod_roots`,
  `Polynomial.Splits.roots_map_of_injective`, `Polynomial.Splits.map`,
  `Polynomial.splits_iff_card_roots`, `Polynomial.map_injective`, `Polynomial.map_ne_zero`,
  `Polynomial.leadingCoeff_map`, `Polynomial.map_multiset_prod`, `Polynomial.eval₂_at_apply`
  (`p.eval₂ f (f r) = f (p.eval r)`, the bridge for "a ring homomorphism carries roots to
  roots").
* `Complex.isPrimitiveRoot_I : IsPrimitiveRoot I 4` (`Mathlib/RingTheory/RootsOfUnity/Complex`),
  `IsPrimitiveRoot.zpow_eq_one_iff_dvd` (stated over a `DivisionCommMonoid`, so it applies to
  both `ℂ` and `ℂˣ`), `IsPrimitiveRoot.coe_units_iff`, `pow_eq_one_iff_of_ne_zero`
  (`Mathlib/Algebra/Order/Ring/Abs.lean`: `a ^ n = 1 ↔ a = 1 ∨ a = -1 ∧ Even n`), `Units.coe_map`,
  `map_zpow`.
* For the write-up of what `ms:hv-unramified` still costs: `LaurentSeries.ratfuncAdicComplRingEquiv`
  (`RatFuncAdicCompl K ≃+* K⸨X⸩` — `ℝ((x))` *is* the completion of `ℝ(x)` at `(x)` in Mathlib),
  `not_dvd_differentIdeal_iff` (`¬ P ∣ differentIdeal A B ↔ Algebra.IsUnramifiedAt A P`),
  `QuadraticForm.sigPos` (defined over any `[CommRing R] [LinearOrder R]`, not just `ℝ`), and the
  lexicographic order on Hahn series (`Mathlib/RingTheory/HahnSeries/Lex.lean`, with
  `IsStrictOrderedRing (Lex R⟦Γ⟧)`), which makes `ℝ((x))` a linearly ordered field.

### Searched for and missing

* **The decomposition `L ⊗_K K_v ≅ ∏_w L_w`** of a finite extension over a completion, in any
  form. This is the middle of Hanselka's Corollary 3.5 and the one genuinely missing piece of
  infrastructure there; Mathlib has both ends (the completion of `ℝ(x)` and Dedekind's different
  theorem) and nothing in between.
* **Sylvester's law over an ordered field other than `ℝ`.** `ms:hv-sylvester` proves it for `ℝ`
  with its complex roots; the bridge Lemma 3.3 needs is the same statement for `ℝ((x))` inside
  `ℂ((x))`. The signature machinery Mathlib supplies is general enough; our proof is not.
* No Artin–Schreier, no real closure, no preordering, no real spectrum (`IsRealClosed` is still
  only a definition) — unchanged from the previous parts.

### Pitfalls

* With `open Polynomial` in scope, a bare `mapRingHom` resolves to `Polynomial.mapRingHom`, and
  the ambiguity is resolved *silently in the wrong direction* — the error surfaces later as
  "argument has type `ℝ⸨X⸩[X]` but is expected to have type `ℝ[X][X]`". Qualify
  `HahnSeries.mapRingHom` in any file that opens both.
* `ext x` on a goal `φ = ψ` between ring homomorphisms of Laurent series descends two levels (it
  also applies `HahnSeries.ext`), leaving a coefficient goal that the pointwise lemma no longer
  matches. Use `refine RingHom.ext fun x ↦ ?_`.
* `lia` does not prove `(e * 2 : ℤ) ∣ 2 * n → (e : ℤ) ∣ n`: the divisor is not a literal, so the
  witness equation is nonlinear. Destructure the divisibility and cancel the `2` by hand
  (`mul_left_cancel₀`).
* Chaining two lemmas that share an implicit unit — `dvd_two_mul_of_im_zpow_eq_zero` applied to
  the output of `im_zpow_eq_zero_of_rescale_mem_range` — leaves both unification variables open
  and fails with "don't know how to synthesize implicit argument". Name the intermediate step as
  a `have`, or pin the argument with `(z := (u : ℂ))`.

### Build

`lake build`: 3833 jobs, green; the only `sorry` remains `HeltonVinnikov.hanselka`
(`HeltonVinnikov/Hanselka.lean:57`). No `HeltonVinnikov/` module changed this part.

### Book

* `papers/chapter-14/section-3/subsection-4.tex`: new Milestone `ms:hv-realsplit` (14.11,
  printed page 132), "Splitting over `ℝ((x))`", with the statement, the proof and the note that
  it uses no classification; the closing paragraph of `ms:hv-ramified` now says that the descent
  is deliberately not carried out and why; and `ms:hv-unramified` (now 14.12) is rewritten
  around the two steps that actually remain — Lemma 3.3, whose real cost is Sylvester's law over
  `ℝ((x))`, and Corollary 3.5, whose real cost is the missing tensor decomposition. It also
  records the simplification for the case the main theorem needs: for an `f` real rooted at
  *every* real point the diagonal entries are nonnegative on a cofinite subset of `ℝ`, hence
  sums of squares in `ℝ(x)`, so Hanselka's preordering is not needed at all.
* `papers/chapter-14/section-2/subsection-3.tex`: the chain summary now names the eighth part
  and says the descent is not needed.
* `papers/chapter-2/section-1/subsection-4.tex`: an eighth part of the `ms:tomathlib` narrative.
* `papers/chapter-A/section-1/subsection-3.tex`: two new file rows, two rows extended.
* `papers/chapter-A/section-2/subsection-1.tex`: fifty-three modules, one hundred and
  seventy-five lemmas, twelve definitions.
* `make`: green, 161 pages, `check-listings` and `check-glyphs` both pass, no undefined
  references, 12 overfull hboxes (unchanged). Milestone 14.11 and 14.12 rendered with `gs` and
  read.

### Open `sorry`s

`HeltonVinnikov.hanselka` only, unchanged.

### Next

`ms:hv-unramified` now has exactly two steps left, in this order:

1. **Lemma 3.3.** The Hermite matrix is positive semidefinite at every real point
   (`ms:hv-sylvester`); diagonalize it over `ℝ(x)`, note that for a globally real rooted `f` the
   diagonal entries are nonnegative off a finite set, hence sums of squares, hence squares in
   `ℝ((x))` (a sum of squares there has even order and positive leading coefficient), so the
   trace form becomes the identity form over `ℝ((x))`. The missing step is the converse
   direction of Sylvester's law over `ℝ((x))`: a positive definite trace form forces the
   polynomial to split in the real closure, which here means the hypothesis of
   `ms:hv-realsplit`. That is a generalization of `ToMathlib/RingTheory/Trace/Signature.lean`
   from `(ℝ, ℂ)` to a pair `(R, R[i])` in which the polynomial splits — the one place where the
   classification of the extensions of `ℝ((x))`, i.e. the descent, would be an *alternative*
   route (classify the factor fields and compute their trace forms directly); neither route is
   cheap, and the descent is not needed for the other.
2. **Corollary 3.5.** Blocked on `L ⊗_K K_v ≅ ∏_w L_w`, which Mathlib does not have.

Outside that chain, unchanged: `ms:hv-classgroup` is blocked on Jacobians, `ms:hv-main` needs
it, and chapter 6 of the main library (`Curve/Defect.lean`) is the next chapter.

---

## Follow-up prompt: Hanselka's Lemma 3.3

> Now let's work on Lemma 3.3 as you mentioned above. Please take care of code quality as the
> codebase is getting large.

### What it is, and the route taken

Hanselka's Lemma 3.3 is the transfer of real rootedness from a neighbourhood of a real point to
the Laurent series field: for `f ∈ ℝ[x][t]` monic whose fibers `f(a, t)` are all real rooted,
`f` is real rooted over `ℝ((x))`, i.e. its roots lie in the real closure. With Lemma 3.4
(`ms:hv-realsplit`, the previous part) that gives the splitting over `ℝ((x))` itself, which is
the input of Corollary 3.5. This part proves both, as the book's new Milestone
`ms:hv-laurentsplit`:

```lean
theorem HeltonVinnikov.RealRootedFamily.exists_splits_map_expand
    (hf : f.Monic) (hr : RealRootedFamily f) :
    ∃ (e : ℕ) (he : e ≠ 0),
      ((f.map (algebraMap ℝ[X] ℝ⸨X⸩)).map (LaurentSeries.expand ℝ e he)).Splits   -- Lemma 3.3

theorem HeltonVinnikov.RealRootedFamily.splits_map (hf : f.Monic) (hr : RealRootedFamily f) :
    (f.map (algebraMap ℝ[X] ℝ⸨X⸩)).Splits                                    -- Lemmas 3.3 + 3.4

theorem HeltonVinnikov.RealRootedFamily.splits_map_comp_X_add_C
    (hf : f.Monic) (hr : RealRootedFamily f) (a : ℝ) :
    ((f.map (Polynomial.compRingHom (X + C a))).map (algebraMap ℝ[X] ℝ⸨X⸩)).Splits
```

"Real rooted over `ℝ((x))`" is again said with `expand`, never with a real closure, exactly as
`ms:hv-puiseux` says Newton–Puiseux without a field of Puiseux series.

**Hanselka's own proof is not the one formalized.** He diagonalizes the Hermite matrix over
`ℝ(x)`, observes that the diagonal entries are nonnegative on `(-ε, ε)` and hence lie in the
preordering generated by `ε ± x`, which both orderings of `ℝ((x))` make positive. The route here
is the trace form throughout, in two halves, with no preordering and no diagonalization:

1. **Positivity transfers from the real points to `ℝ((x))`** (`AdjoinRoot.nonneg_toLex_trace_mul_self`).
   `ms:hv-sylvester` gives that `Tr(g²) ∈ ℝ[x]` is nonnegative at every real point. Order `ℝ((x))`
   lexicographically (Mathlib's `HahnSeries/Lex.lean`: positive = lowest nonzero coefficient
   positive, so `x` is a positive infinitesimal). Then: multiply the argument by `x ^ N`, a
   square, so that its coefficients are power series; reduce modulo `x ^ M`, which the trace
   commutes with (`AdjoinRoot.map_trace_mk`); every polynomial over `ℝ⟦x⟧ ⧸ (x ^ M)` lifts to one
   over `ℝ[x]`, where the hypothesis applies; and a real polynomial nonnegative at every real
   point has a nonnegative lowest coefficient. So the value agrees to order `M` with a
   nonnegative polynomial for every `M`, hence is nonnegative.
2. **A polynomial that does not split makes the trace form negative**
   (`AdjoinRoot.exists_trace_mk_mul_self_eq_neg`): the half of Sylvester's theorem that counts
   nothing, over a pair `R ⊆ R[i]` instead of `ℝ ⊆ ℂ`, and *order-free* — it produces the value
   `-(m * c ^ 2)` with `0 < m` and `c ≠ 0`, and the caller supplies the order. A monic
   irreducible factor of degree `> 1` is the minimal polynomial of a root `z = α + β i` with
   `β ≠ 0`, hence the quadratic `(t - α)² + β²`; the element that is `t - α` at that factor and
   `0` at the others — a Bézout combination `(t - α) * v * b` from `u pⁿ + v b = 1`, not an
   interpolation — has trace `-2 m β ²` by the trace formula `trace_mk_eq_sum_roots` over `C`.

Newton–Puiseux (`ms:hv-laurent`) splits `f` over `ℂ((x^(1/e)))`, which is `ℝ((x^(1/e)))[i]`
coefficientwise, and `f(xᵉ, t)` is again a real rooted family, so the two halves run over
`ℝ((x^(1/e)))` and give Lemma 3.3. Lemma 3.4 then descends to `ℝ((x))` once the same is known
for `f(-x, t)`, which is the second ordering.

Why this instead of the preordering: the preordering route needs orthogonal bases over `ℝ(x)`,
`RatFunc` denominators, and the fact that a rational function nonnegative off a finite set is a
sum of squares; the route above needs only the trace formula that `ms:hv-sylvester` already
built, plus an approximation argument that stays inside the series rings. **The general Sylvester
theorem over `ℝ((x))` is *not* needed** — only its negative half, which is elementary. That
answers the open question left at the end of the previous part, which had expected a
generalization of `ToMathlib/RingTheory/Trace/Signature.lean` from `(ℝ, ℂ)` to `(R, R[i])`: the
signature is never computed.

### New modules

In `ToMathlib/` (six new, each destined for the Mathlib file its path names):

* `Algebra/Polynomial/Splits.lean` — `Polynomial.splits_of_splits_map`: a polynomial splits as
  soon as its image under an injective ring homomorphism splits and every root of the image is in
  the image. This is the eighth part's `LaurentSeries.splits_of_splits_map_expand` in its natural
  generality; **that lemma is deleted** and its two call sites in `LaurentSeries/Real.lean` now
  use the general one.
* `Analysis/Polynomial/Order.lean` — `Polynomial.coeff_nonneg_of_forall_eval_nonneg`: for `p : ℝ[X]`
  nonnegative at every real point with `p.coeff j = 0` for `j < k`, `0 ≤ p.coeff k`. Proof: write
  `p = X ^ k * q`, and `q.eval` is continuous at `0`, so `q.eval 0 < 0` would make `p` negative
  at a small positive point. Mathlib's `Analysis/Polynomial/Order.lean` ("eventual sign of
  polynomials") is the natural home.
* `RingTheory/HahnSeries/Lex.lean` — `HahnSeries.zero_lt_toLex_iff`, the case `a = 0` of
  Mathlib's `HahnSeries.lt_iff`, in coefficient form.
* `RingTheory/LaurentSeries/Positivity.lean` — `LaurentSeries.nonneg_toLex_ofPowerSeries`: a
  power series approximated to every order by real polynomials nonnegative at every real point is
  nonnegative in `ℝ⸨X⸩`.
* `RingTheory/Trace/Splits.lean` — the negative half of Sylvester above. Destined for
  `Mathlib/RingTheory/Trace/Signature.lean` but kept separate here, because it needs none of that
  file's analytic imports.
* `RingTheory/Trace/LaurentSeries.lean` — the positivity transfer above.

Added to existing `ToMathlib/` files: `PowerSeries/Expand.lean` gains `expand_coe_polynomial`
(the substitution extends `Polynomial.expand`; this costs the merge one import,
`Mathlib/Algebra/Polynomial/Expand.lean`, which `Mathlib/RingTheory/PowerSeries/Expand.lean` does
*not* already have); `LaurentSeries.lean` gains `coeff_algebraMap`, `expand_algebraMap` and
`rescale_algebraMap`; `LaurentSeries/Real.lean` gains `exists_eq_add_mul_I` (`ℂ⸨X⸩` is
`ℝ⸨X⸩[i]`, coefficientwise).

In `HeltonVinnikov/`: the new `Unramified.lean` (the three theorems above), and `Bivariate.lean`
gains `RealRootedFamily.comp`, the closure of the predicate under a substitution `x ↦ q(x)`,
which is used three times (`x ↦ xᵉ`, `x ↦ -x`, `x ↦ x + a`).

Net: eleven lemmas added, one deleted. `ToMathlib/` is now fifty-nine modules, **one hundred and
eighty-seven** theorems and twelve definitions. (That theorem count is mechanical — `^theorem`
outside comments — and is two higher than the book's previous figure of one hundred and
seventy-five plus the ten added here; the count had drifted, and the mechanical one is what the
book now carries.)

### Mathlib names confirmed

* `Lex α` carries the algebraic instances (`Mathlib/Algebra/Order/Ring/Synonym.lean`,
  `Field (Lex K)` in `Mathlib/Algebra/Field/Basic.lean`), so `Lex ℝ⸨X⸩` *is* a linearly ordered
  field, with `IsStrictOrderedRing` from `Mathlib/RingTheory/HahnSeries/Lex.lean`. `toLex`
  commutes with the ring operations by `rfl` (`toLex_mul`, `toLex_pow`, `toLex_add`, …), so a
  positivity statement about `x : ℝ⸨X⸩` can be written `0 ≤ toLex x` without moving to the
  synonym; `HahnSeries.lt_iff` and `leadingCoeff_pos_iff` are the two criteria.
* `WfDvdMonoid.max_power_factor : a₀ ≠ 0 → Irreducible x → ∃ n a, ¬ x ∣ a ∧ a₀ = x ^ n * a`.
* `Irreducible.coprime_iff_not_dvd` (needs `[IsBezout R]`), `IsCoprime.pow_left`.
* `minpoly.dvd`, `minpoly.irreducible`, `minpoly.monic`, `Monic.eq_X_add_C`,
  `Monic.natDegree_eq_zero`, `Monic.of_mul_monic_left`, `Monic.add_of_left`,
  `natDegree_eq_of_degree_eq_some`, `degree_add_eq_left_of_degree_lt`.
* `PowerSeries.trunc` is a `→ₗ[R]`, and `PowerSeries.coeff_coe_trunc_of_lt` is the bridge
  "truncation ≡ series below the order"; `PowerSeries.X_pow_dvd_iff`, `Polynomial.X_pow_dvd_iff`.
* `Polynomial.lifts_iff_coeff_lifts` turns surjectivity on coefficients into a lift of a whole
  polynomial — used twice, once to clear denominators and once to lift modulo `x ^ M`.
* `Polynomial.compRingHom q` is the substitution `p ↦ p.comp q` as a ring homomorphism, and
  `Polynomial.expand_eq_comp_X_pow` says `expand R e = compRingHom (X ^ e)` by `rfl`.
* `Polynomial.comp_C_mul_X_coeff : (p.comp (C r * X)).coeff n = p.coeff n * r ^ n`.
* `algebraMap ℝ[X] ℝ⸨X⸩` exists and is *definitionally* `(ofPowerSeries ℤ ℝ).comp
  coeToPowerSeries.ringHom`, and `algebraMap ℝ[X] ℝ⟦X⟧ p = ↑p` by `rfl`; both were checked.
* `mul_nonneg_iff_of_pos_left`, `sq_pos_iff`, `neg_lt_zero`, `Ideal.Quotient.eq`,
  `Ideal.mem_span_singleton`, `Ideal.Quotient.mk_surjective`.

### Searched for and missing

* Nothing about the trace form over a Laurent series field, or over any non-archimedean ordered
  field; nothing about approximating a positivity statement by truncation. All of it is new.
* `Mathlib/RingTheory/PowerSeries/Expand.lean` does not import
  `Mathlib/Algebra/Polynomial/Expand.lean`, so `Polynomial.expand` is not even in scope there.
* No change to the two gaps recorded before: no `L ⊗_K K_v ≅ ∏_w L_w`, no Jacobians.

### Pitfalls

* `Polynomial.continuousAt` applied to a neighbourhood membership returns a `(𝓝 0).1 …`, not an
  `∀ᶠ`, so `.filter_mono` fails on it; bind it to a `have h : ∀ᶠ a in 𝓝 0, …` first.
* A `?_` inside `obtain ⟨…⟩ := lemma a b ?_ c` did **not** open a second goal — the following
  bullet reported "no goals to be solved". Prove the side condition as a `have` before the
  `obtain` instead.
* `rw [Multiset.sum_eq_zero …]` rewrote the *first* sum in the goal, not the intended one; state
  the vanishing as a `have` about the explicit multiset.
* Naming a section variable `C` (for a quadratic extension) shadows `Polynomial.C` and breaks
  every `C a` in the file; the extension is called `E`.
* `linear_combination` is the tool for the `i * i = -1` computations, in the field
  (`linear_combination (ψ β) ^ 2 * hi`) and in the polynomial ring over it
  (`linear_combination (C (ψ β)) ^ 2 * hCi` with `hCi : C i * C i = -1`).
* `push_cast` does not push a ring homomorphism through `Nat.cast`; `simp only [map_neg, map_mul,
  map_pow, map_natCast]` first, then `push_cast; ring`.
* `rw [← halg]` (where `halg : algebraMap R E = ψ` is `rfl`) is needed before a lemma stated with
  `algebraMap` will rewrite in a goal displayed with `ψ`, and again afterwards so that `ring`
  sees one atom and not two.
* `letI` for an instance in a proof of a `Prop` is linted; use `let _ : Algebra R E := …`.
* `(q : ℝ⟦X⟧)` (the `Polynomial.coeToPowerSeries` coercion) and `algebraMap ℝ[X] ℝ⟦X⟧ q` are
  definitionally equal but not syntactically, so a `rw` across the two needs a
  `have hcoe : ∀ q, (q : ℝ⟦X⟧) = algebraMap ℝ[X] ℝ⟦X⟧ q := fun _ ↦ rfl`.

### The book, and a silent failure it had

* `papers/chapter-14/section-3/subsection-4.tex`: new Milestone `ms:hv-laurentsplit` (14.12,
  printed page 134), "From the real points to $\R((x))$", with the statements, both proofs and
  the comparison with Hanselka's preordering argument; `ms:hv-unramified` (now 14.13) is rewritten
  to be Corollary 3.5 alone, with its one blocking gap; and `ms:hv-realsplit` now names
  `Polynomial.splits_of_splits_map`.
* `papers/chapter-14/section-2/subsection-3.tex`, `papers/chapter-2/section-1/subsection-4.tex`
  (a ninth part of the `ms:tomathlib` narrative), `papers/chapter-A/section-1/subsection-3.tex`
  (six new file rows, four extended) and `papers/chapter-A/section-2/subsection-1.tex` (the
  counts) follow.
* **The file tables of Appendix A.1.3 had been running off the bottom of the page**, silently:
  they were `tabular`, which cannot break, and the ToMathlib table had outgrown a page some
  sessions ago, so its last rows were simply absent from the PDF (LuaTeX reports this only as
  `Overfull \vbox … while \output is active`). All three tables are now `longtable` (the package
  was already loaded) with `\endhead`, and `make` has a **third guard**, `check-overflow`, which
  fails the build on any overfull `\vbox`, in the same spirit as `check-listings` and
  `check-glyphs`. Tested by planting a fake line in `main.log`.
* `make`: green, 163 pages, all three guards pass, no undefined reference, 12 overfull hboxes
  (unchanged) and now **0** overfull vboxes. Milestones 14.12 and 14.13 and the table pages were
  rendered with `gs` and read.

### Build

`lake build`: green, 3845 jobs, one `sorry` (`HeltonVinnikov.hanselka`, unchanged), no linter
warning.

### Open `sorry`s

`HeltonVinnikov.hanselka` only, unchanged.

### Next

`ms:hv-unramified` now has exactly one step left, Hanselka's Corollary 3.5, and it is blocked on
the decomposition `L ⊗_K K_v ≅ ∏_w L_w` of a finite extension over a completion, which Mathlib
does not have in any form. Writing that is a Mathlib development in its own right; the two ends
of the argument (`LaurentSeries.ratfuncAdicComplRingEquiv`, `not_dvd_differentIdeal_iff`) are
there.

Unchanged: `ms:hv-classgroup` is blocked on Jacobians, `ms:hv-main` needs it, and chapter 6 of
the main library (`Curve/Defect.lean`) is the next chapter.

## Follow-up prompt: Hanselka's Corollary 3.5

> Now let's work on Corollary 3.5 as you mentioned above. Please take care of code quality as
> the codebase is getting large.

### The prompt, and the answer to the previous part's "Next"

The previous part closed by calling `ms:hv-unramified` blocked on the decomposition
`L ⊗_K K_v ≅ ∏_w L_w`, which Mathlib has in no form. **That was wrong, and this part proves it
wrong.** Hanselka's argument for Corollary 3.5 is local — the completion `L_w` is a factor of
`L ⊗_K K_v`, which is `K_v[t]/(f)`, a product of copies of `K_v` by the splitting, so each
factor has degree one and `e(w|v) = 1` — but the decomposition is only the *general* way of
turning a splitting into information about the primes. When `f` actually splits, the splitting
hands one the `n` embeddings `σ_j : L → K_v` directly, and they carry the whole argument. This
is the second time in this session that a milestone declared blocked on a missing Mathlib
development turned out not to need it (the first was `ms:hv-realsplit` and the classification of
the extensions of `ℝ((x))`), and for the same reason: *a splitting is a concrete hypothesis and
deserves a concrete proof.*

`ms:hv-unramified` is therefore **done**, and with it every milestone of the Helton–Vinnikov
chain except `ms:hv-classgroup` (blocked on Jacobians) and the assembly `ms:hv-main`.

### The route

Setting: `A = ℝ[x]`, `K = ℝ(x)`, `L = K[t]/(f)` for `f` monic and irreducible over `K`,
`B` the integral closure of `A` in `L` (`HeltonVinnikov.Normalization f`, from
`ms:hv-codifferent`), `a` a real point, `π = x - a`, and `O = ℝ⟦x⟧ ⊆ F = ℝ⸨x⸩` the completion of
`A` at `π` — along the map `p ↦ p(x + a)`, which is *not* the canonical `ℝ[x] → ℝ⟦x⟧`.

The conclusion is `¬ P ∣ differentIdeal ℝ[X] B` for every prime `P` of `B` containing `x - a`
(`RealRootedFamily.not_dvd_differentIdeal`), and, through Mathlib's `not_dvd_differentIdeal_iff`
(Dedekind's different theorem, Hanselka's Lemma 2.3), `Algebra.IsUnramifiedAt ℝ[X] P`
(`RealRootedFamily.isUnramifiedAt`). The first form is the one `ms:hv-main` wants: it needs the
codifferent to have even order at every real prime, and zero is even.

The proof, with `b_1, …, b_n` an `A`-basis of `B` and `M_{ji} = σ_j(b_i) ∈ O`:

1. **`M` is invertible mod `π`.** Otherwise some `b = ∑ c_i b_i` with `c_i ∈ ℝ` not all zero has
   `σ_j(b) ∈ πO` for every `j`. Every root of `minpoly K b` in `F` is then some `σ_j(b)` — a
   root gives a `K`-embedding of `K(b)` into `F`, and `IntermediateField.exists_algHom_of_splits_of_aeval`
   extends it to `L` because `f` splits — so `minpoly A b` is, over `F`, a product of linear
   factors with all roots in `πO`, so its coefficient in degree `d - i` lies in `π^i O ∩ A =
   π^i A`, so `b/π` satisfies a monic polynomial over `A` and is again in `B`. That contradicts
   the independence of the `b_i`. **This is the only step that uses that `B` is the full
   integral closure**, and it is what replaces `e(w|v) = 1`.
2. **`disc = (det M)²`**, because the trace is the sum over the embeddings. So the discriminant
   of the basis does not vanish at `a`; and the discriminant lies in the different ideal, so the
   different is not contained in any prime over `π`.

The "completion" enters only through four elementary properties of `ℝ[x] → ℝ⟦x⟧`, and they are
the hypotheses of the general ToMathlib theorem: `π` stays prime, `π` stays maximal, the residue
field does not grow, and divisibility by powers of `π` is reflected.

### What was written

Eight lemmas, four new `ToMathlib/` modules, two older `ToMathlib/` files extended, one new
section of `HeltonVinnikov/Unramified.lean`.

| file | contents |
|---|---|
| `ToMathlib/RingTheory/Polynomial/Vieta.lean` (new) | `Polynomial.coeff_prod_X_sub_C_mem_pow`: the coefficients of `∏ (X - w)` lie in `I ^ (card - i)` when every `w ∈ I` |
| `ToMathlib/FieldTheory/Extension.lean` (new) | `AlgHom.mem_range_of_splits`, `AlgHom.bijective_comp_of_splits` |
| `ToMathlib/FieldTheory/Normal/Closure.lean` (new) | `splits_map_minpoly_of_adjoin_simple_eq_top`: every minimal polynomial splits where that of a primitive element does |
| `ToMathlib/RingTheory/DedekindDomain/SplitUnramified.lean` (new) | `IsIntegralClosure.dvd_of_forall_algHom_dvd`, `not_dvd_differentIdeal_of_splits` |
| `ToMathlib/RingTheory/Trace/Basic.lean` | `Algebra.trace_eq_sum_algHom`: the trace as a sum over the embeddings into a field where the minimal polynomials split, not only into an algebraically closed one |
| `ToMathlib/RingTheory/DedekindDomain/Different.lean` | `algebraMap_discr_mem_differentIdeal`: the discriminant of an integral basis lies in the different (Mathlib has it over `ℤ` only, through `absNorm`) |
| `HeltonVinnikov/Unramified.lean` | `RealRootedFamily.not_dvd_differentIdeal`, `RealRootedFamily.isUnramifiedAt` |

`SplitUnramified.lean` is destined for a *new* Mathlib file rather than for a section of
`Mathlib/RingTheory/DedekindDomain/Different.lean`, because it needs
`Mathlib/RingTheory/Polynomial/Vieta.lean`, which `Different.lean` does not import. The import
directions were checked with a script over Mathlib's `import` lines before each "merge cost" was
written, as the code review of `ms:hv-codifferent` asked.

### Mathlib names confirmed

* `IntermediateField.exists_algHom_of_splits_of_aeval`, `nonempty_algHom_of_adjoin_splits`
  (`Mathlib/FieldTheory/Extension.lean`) — extend an embedding to a root of a minimal
  polynomial. **`AlgHom.card_of_splits`** already takes exactly the hypothesis
  `∀ x : E, ((minpoly F x).map (algebraMap F L)).Splits`, so no counting lemma had to be written.
* `IntermediateField.adjoin_root_eq_top (p) [Fact (Irreducible p)] : K⟮AdjoinRoot.root p⟯ = ⊤`.
* `IntermediateField.adjoin_rootSet_isSplittingField`, `Normal.of_isSplittingField`,
  `Normal.splits`, `minpoly.algHom_eq`.
* `Polynomial.Splits.roots_map_of_injective`, `Splits.eq_prod_roots_of_monic`,
  `splits_iff_card_roots`.
* `minpoly.isIntegrallyClosed_eq_field_fractions'`, `Polynomial.scaleRoots_eval₂_mul`,
  `Polynomial.coeff_scaleRoots`.
* `Algebra.discr_localizationLocalization`, `Basis.localizationLocalization`,
  `Algebra.traceMatrix_apply`, `Algebra.discr_def`, `Algebra.discr_isUnit_of_basis`.
* `isIntegral_discr_mul_of_mem_traceDual`, `coeSubmodule_differentIdeal`,
  `not_dvd_differentIdeal_iff`, `Algebra.IsUnramifiedIn`.
* `IsIntegralClosure.isLocalization_of_isSeparable`, `Module.free_of_finite_type_torsion_free'`,
  `Matrix.exists_mulVec_eq_zero_iff`.
* `PowerSeries.X_prime`, `PowerSeries.maximalIdeal_eq_span_X`, `PowerSeries.X_pow_dvd_iff`,
  `Polynomial.coeff_coe`, `Polynomial.coe_injective`, `IsFractionRing.lift`,
  `IsFractionRing.lift_algebraMap`.

### Searched for and missing

* Any form of `L ⊗_K K_v ≅ ∏_w L_w`. Still missing, and **no longer needed anywhere in the
  chain**.
* A charpoly-of-multiplication formula for `AdjoinRoot` (`charpoly (lmul (mk f g)) = ∏ (X - g(y))`).
  Mathlib has `Algebra.charpoly_leftMulMatrix` for the *generator* only. This was the first
  route considered for step 1; it was abandoned for the minimal polynomial plus
  `exists_algHom_of_splits_of_aeval`, which is much shorter, and no charpoly lemma was written.
* `trace_eq_sum_embeddings` without `[IsAlgClosed E]` — hence `Algebra.trace_eq_sum_algHom`.
* `discr_mem_differentIdeal` outside number fields — hence
  `algebraMap_discr_mem_differentIdeal`.
* A "coefficients of a split polynomial lie in the powers of an ideal" lemma in
  `Mathlib/RingTheory/Polynomial/Vieta.lean`.

### Pitfalls found

* **`open Algebra` makes `id` ambiguous** with `Algebra.id`, so `rw [id]` fails with "Ambiguous
  term"; and `Matrix.dotProduct` is `dotProduct` in the root namespace.
* `ᵀ` is scoped notation: a file that does not `open Matrix` must write `Matrix.transpose`.
* `Polynomial.coe_injective` takes the ring explicitly (`Polynomial.coe_injective ℝ`), and it is
  stated for `toPowerSeries`, not for `coeToPowerSeries.ringHom`; the two are defeq.
* `IsIntegralClosure.isIntegral A L b : IsIntegral A b` is about `b : B`, not about its image in
  `L`; compose with `.algebraMap`.
* `IsIntegralClosure.isIntegral_iff` needs `(A := B)` or the instance problem is stuck.
* An error inside a `have h : _ := term` **aborts the rest of the tactic block**, so a single
  term-level error can be reported as "unsolved goals" at the `by` with no error at the tactic
  that failed. Read the *first* error.
* A `refine` of a theorem whose type variables are only pinned by a later argument reports
  "typeclass instance problem is stuck"; name them (`(A := …) (K := …) (L := …) (B := …)`).
* `AlgebraicClosure F` already carries `Algebra K (AlgebraicClosure F)` and
  `IsScalarTower K F (AlgebraicClosure F)` when `F` is a `K`-algebra; defining them again with
  `letI` produces a `SMul` diamond and a type mismatch.
* **Installing a non-canonical algebra structure locally works.** `ℝ[x] → ℝ⟦x⟧`, `x ↦ x + a` is
  not the canonical `Algebra ℝ[X] ℝ⟦X⟧`, and `let _ : Algebra ℝ[X] ℝ⟦X⟧ := ψ.toAlgebra` inside
  the proof shadows it cleanly, together with `Algebra ℝ[X] ℝ⸨X⸩`, `Algebra (RatFunc ℝ) ℝ⸨X⸩`
  (by `IsFractionRing.lift`) and the two `IsScalarTower`s. **But a theorem quoted inside that
  proof carries the canonical instance in its type**, so a `have` whose statement one writes by
  hand gets the local one and the two do not match; state such a `have` in terms of maps that
  are not affected (`algebraMap ℝ⟦X⟧ ℝ⸨X⸩` and the explicitly named `ψ`) instead of
  `algebraMap ℝ[X] ℝ⸨X⸩`.
* `Basis.repr (∑ j, c j • b j) j = c j` is not closed by `simp` alone; `simp [Finsupp.single_apply]`.
* A theorem added to a file that already has the same instances as section variables gets
  "Overlapping instance parameters"; drop them from the signature.

### Code quality

The user asked for it explicitly, as in the previous part.

* **`algebraMap_discr_mem_differentIdeal` was extracted** from the middle of the main proof into
  `ToMathlib/RingTheory/DedekindDomain/Different.lean`, where it belongs: it is a general fact
  about the different, it is Mathlib's `NumberField.discr_mem_differentIdeal` without the number
  field, and it has nothing to do with splittings.
* **`AlgHom.mem_range_of_splits` was extracted** from `bijective_comp_of_splits`: "an embedding
  into a larger field lands in `F`" is the content, the bijection is the packaging.
* The shorter proof of `bijective_comp_of_splits` — injective plus `AlgHom.card_of_splits` on
  both sides — was **not** taken, because it would need `[Algebra.IsSeparable K L]`, which the
  statement does not.
* `hbint` (the basis is integral) was computed once instead of twice.
* The general theorem was stated with `π` and `O` abstract rather than with `x - a` and `ℝ⟦x⟧`,
  so that the four hypotheses on the completion are visible and checkable, and so that the
  `HeltonVinnikov/` file contains only the verification of those four.

### The book

* Milestone `ms:hv-unramified` (14.13) rewritten: the statement, the local argument that was
  thought to block it, what replaces it (the two observations above), and the general statement
  with its four hypotheses. `\statusdone`.
* `ssec:hv-algebraic`: the sentence "nor does it have Newton–Puiseux, which the absence of real
  ramification needs" now records that it is in `ToMathlib/` and that everything but the class
  group is done.
* `ssec:hv-interface`'s status paragraph: the tenth part of the record, and why the milestone
  was not blocked after all.
* The "word on size": twice now a milestone looked blocked on a missing Mathlib development and
  was not, because in each case the hypothesis was a splitting; `ms:hv-classgroup` is not of
  that kind.
* `ms:tomathlib` (chapter 2): a tenth part, with the four new modules and why the last is a new
  Mathlib file.
* Appendix A.1.3: four new rows, three extended. Appendix A.2.1: sixty-three modules, one
  hundred and ninety-five lemmas, twelve definitions.
* Both displayed listings were checked to elaborate in a scratch file.
* `make`: green, 164 pages, all three guards pass, 0 LaTeX warnings, 0 undefined references, 12
  overfull hboxes (unchanged), 0 overfull vboxes. Milestone 14.13 rendered with `gs` and read.

### Build

`lake build`: green, 3849 jobs, one `sorry` (`HeltonVinnikov.hanselka`, unchanged), no linter
warning.

### Open `sorry`s

`HeltonVinnikov.hanselka` only, unchanged.

### Next

Of the Helton–Vinnikov chain only `ms:hv-classgroup` (Hanselka's Corollary 4.2, blocked on the
divisibility of the class group of a smooth affine curve over `ℂ`, i.e. on Jacobians, which
Mathlib does not have) and the assembly `ms:hv-main` are left. `ms:hv-main` cannot be finished
without `ms:hv-classgroup`, but its last step — the matrix of multiplication by `t̄` in an
orthonormal basis of `I` is symmetric with characteristic polynomial `f` — can be done
unconditionally, from `scaledTraceForm_smul_left`.

Unchanged: chapter 6 of the main library (`Curve/Defect.lean`) is the next chapter.

## Follow-up prompt: squares in the narrow class group (`ms:hv-classgroup`)

> Now let's work on `ms:hv-classgroup`. Please take care of code quality as the codebase is
> getting large.

### Is it really blocked? — the search for a concrete substitute

Twice in this session a milestone called blocked turned out not to be, so the first hour went
into looking for a concrete substitute for Hanselka's Theorem 4.1 (the divisibility of the class
group of a Dedekind domain finitely generated over `ℂ`). **This time there is none**, and the
reason is worth recording so that it is not searched for again:

* The two earlier escapes worked because the hypothesis was a *splitting*, which hands one
  concrete roots. Here the hypothesis is a statement about all of `Cl`, with no polynomial in
  sight.
* The obvious concrete attempt fails. Take `f` smooth, so that `B = ℝ[x][t]/(f)` is already the
  normalization. Then the codifferent is the **principal** ideal `(1/f'(t̄))` (Euler), so
  `Δ = c I²` with `I = 1` needs `1/f'(t̄)` to be a sum of squares in `L` — and it is not: at a
  real point the roots are `θ₁ < ⋯ < θ_n` and `f'` alternates in sign along the branches, so the
  form `Tr(uv/f')` has signature `0` or `±1`, as far from positive semidefinite as possible.
  What is missing is exactly the correction of the generator by a divisor class, which *is* the
  theorem. (This also explains why the classical count of symmetric determinantal
  representations is the count of theta characteristics.)
* Hanselka cites a "direct proof" of the divisibility by Frey, valid in positive characteristic
  too; but even that is a statement about `Cl⁰` of a function field, and Mathlib has no divisor
  class group of a function field either, let alone a Jacobian.

So the deliverable is the **reduction**, in the pattern already used for `ms:hv-irreducible`
(`hanselka_of_irreducible` takes the irreducible case as an explicit hypothesis `H`): prove
Corollary 4.2 *from* Theorem 4.1, with the latter an explicit hypothesis, so that the chain
rests on exactly one classical statement and on nothing else. That is what this part does.

### The route

**Corollary 4.2, in ToMathlib, splits in two.**

*The reduction to primes.* `FractionalIdeal.IsNarrowSquare J` says `J = c • I²` with `c` a sum
of squares — "the class of `J` is a square in the narrow class group", without defining the
narrow class group. It is closed under products, inverses, integer powers, and contains squares
and principal ideals generated by a sum of squares. Then
`isNarrowSquare_of_forall_heightOneSpectrum`: if at every prime either `v(J)` is even or `v`
itself is a narrow square, so is `J`. Proof: Mathlib's `FractionalIdeal.count` (the `v`-adic
order) and `finprod_heightOneSpectrum_factorization'` give `J = ∏ᶠ v, v ^ count v J`; write
`count v J = a v * 2 + b v` with `b v = 0` at the even primes; the first factor is a square and
the second a *finite* product of narrow squares (`Finset.prod_induction`).

*Nonreal primes are narrow squares.* `isNarrowSquare_coeIdeal_of_isSquare_neg_one`: if `-1` is a
square in `A ⧸ v` then `v` is a narrow square, given that `Cl B` is 2-divisible for `B` the
integral closure of `A` in `F(i)`. The chain is: `B = A[i]` (trace–norm argument), so the
residue field does not grow at a prime `P` over `v` — `i ≡ ±u` mod `P` where `u² = -1` in
`A ⧸ v` — so `inertiaDeg = 1` and `relNorm A P = v` (Mathlib's
`Ideal.relNorm_eq_pow_of_isMaximal`); divisibility writes `mk0 P = mk0 (E²)`, i.e.
`(x) E² = (y) P` as integral ideals; applying `relNorm` gives
`(N x) (relNorm E)² = (N y) v`, and a norm from `A[i]` is `a² + c²`. Hence
`v = (N x / N y) • (relNorm E)²` with a sum of squares in front.

Two deliberate choices in the statement. The divisibility hypothesis is about the **concrete
ring** `ClassGroup B` rather than quantified over all Dedekind `ℂ`-algebras: it is what the
proof uses, it needs no `Algebra ℂ B` instance, and the caller supplies it for one ring. And a
prime is "real" when `-1` is **not a square** in its residue field, rather than Hanselka's "not
a sum of squares": that is what the proof of this half gives, it makes the theorem stronger
(fewer primes to check), and over a finitely generated `ℝ`-algebra the two notions agree, the
residue fields being `ℝ` or `ℂ`. The converse of Corollary 4.2 — a narrow square has even order
at every real prime — is **not** formalized: it needs the other notion of real prime and a
valuation argument of its own, and nothing in the chain uses it.

**The application, in `HeltonVinnikov/ClassGroup.lean`.** Three things had to be supplied.

1. `L` is formally real (`not_isSquare_neg_one`), so that `L(i)` is a field
   (`irreducible_X_sq_add_one`, through Mathlib's `X_pow_sub_C_irreducible_of_prime`). Proof:
   `f` splits over `ℝ⸨x⸩` by `ms:hv-laurentsplit`, so a root gives a ring map `L → ℝ⸨x⸩`, and
   `Lex ℝ⸨x⸩` is an ordered field.
2. A prime of `B` whose residue field has no square root of `-1` lies over a real point
   (`exists_algebraMap_X_sub_C_mem`). The general fact is that `ℝ` is relatively algebraically
   closed in any field without `√-1` (`Real.exists_algebraMap_eq_of_isAlgebraic`): an
   irreducible real polynomial has degree `≤ 2`, and a real quadratic with no real root has
   negative discriminant, so its roots are `(2y+p)/√(4q-p²)` times a square root of `-1`.
3. At such a prime the codifferent has order `0` (`count_codifferent_eq_zero`), by
   `ms:hv-unramified` and Dedekind's different theorem.

The complexification is `ComplexCurveField f = AdjoinRoot (X² + 1)` over `L` and
`ComplexNormalization f = integralClosure (Normalization f) (ComplexCurveField f)`, with the
instances (Dedekind, module-finite, torsion-free) declared as in `Codifferent.lean`.

### What was written

| file | content |
|---|---|
| `ToMathlib/Algebra/Ring/SumsOfSquares.lean` (new) | `IsSumSq.map`, `IsSumSq.inv`, `IsSumSq.div` |
| `ToMathlib/RingTheory/Norm/Quadratic.lean` (new) | `Algebra.leftMulMatrix_add_mul`, `trace_add_mul`, `norm_add_mul`, `exists_basis_one_i`, `exists_add_mul_of_basis`, `IsIntegralClosure.exists_intNorm_eq` |
| `ToMathlib/RingTheory/DedekindDomain/NarrowClassGroup.lean` (new) | `FractionalIdeal.IsNarrowSquare` + six closure lemmas, `isNarrowSquare_of_forall_heightOneSpectrum`, `isNarrowSquare_coeIdeal_of_isSquare_neg_one`, `isNarrowSquare_of_forall_even` |
| `ToMathlib/Analysis/Complex/Polynomial/Basic.lean` | `Real.exists_algebraMap_eq_of_isAlgebraic` |
| `HeltonVinnikov/ClassGroup.lean` (new) | `natDegree_ne_zero`, `not_isSquare_neg_one`, `irreducible_X_sq_add_one`, `count_codifferent_eq_zero`, `exists_algebraMap_X_sub_C_mem`, `ComplexCurveField`, `ComplexNormalization`, `finrank_complexCurveField`, `root_mul_root`, `exists_spanSingleton_mul_sq_eq_codifferent` |

`ToMathlib/` is now sixty-six modules, two hundred and twelve lemmas and thirteen definitions
(`^theorem` outside comments, as before).

### Mathlib names confirmed

`IsDedekindDomain.HeightOneSpectrum.count` does **not** exist; the `v`-adic order of a fractional
ideal is `FractionalIdeal.count K v I : ℤ` (`Mathlib/RingTheory/DedekindDomain/Factorization.lean`),
with `count_mul`, `count_zpow`, `count_inv`, `count_self`, `count_coe`, `finite_factors` (a
`∀ᶠ … in cofinite`) and `finprod_heightOneSpectrum_factorization'`. `Ideal.relNorm` is a
`MonoidWithZeroHom` with `relNorm_singleton`, `relNorm_algebraMap` and — the key one —
`relNorm_eq_pow_of_isMaximal` (`P.inertiaDeg R` as exponent, needing
`[PerfectField (FractionRing R)]`); `exists_relNorm_eq_pow_of_isPrime` is the weaker version that
needs no perfection. `Ideal.inertiaDeg_eq_of_isMaximal` turns it into a `finrank` of residue
fields. `ClassGroup.mk0`, `mk0_surjective`, `mk0_eq_mk0_iff` (`span {x} * I = span {y} * J`, so
everything can stay with *integral* ideals). `Algebra.intNorm` and `Algebra.algebraMap_intNorm`
tie the integral norm to `Algebra.norm`. `Ideal.comap_ne_bot_of_integral_mem`,
`Ideal.exists_ideal_over_maximal_of_isIntegral`, `IsIntegralClosure.mk'`,
`Submodule.exists_mem_ne_zero_of_ne_bot`, `Associates.count_ne_zero_iff_dvd`,
`Irreducible.natDegree_le_two` (for `ℝ[X]`), `exists_quadratic_eq_zero`, `discrim`,
`X_pow_sub_C_irreducible_of_prime` (root namespace), `PerfectField.ofCharZero` (an instance),
`charZero_of_injective_algebraMap`, `basisOfLinearIndependentOfCardEqFinrank`,
`LinearIndependent.pair_iff`, `Matrix.eta_fin_two`, `differentIdeal_ne_bot`,
`FractionalIdeal.dual_ne_zero`.

### Searched for and missing

* No `IsSumSq.map`, `IsSumSq.inv`, `IsSumSq.div` — added.
* No narrow class group anywhere in Mathlib, and no notion of a real prime.
* No trace/norm formula for a quadratic extension `F(i)`, and no statement that the integral
  closure of `A` in `F(i)` is `A[i]` — added.
* `Algebra (RatFunc K) K⸨X⸩` is **not** a global instance, although
  `Mathlib/RingTheory/LaurentSeries.lean` uses `algebraMap (RatFunc F) F⸨X⸩` in its own
  `RatFunc.coeToLaurentSeries`. Build the ring map by hand with `IsFractionRing.lift`.
* `Polynomial.exists_root_of_splits` does not exist at this version; extract a root from
  `Splits.roots_ne_zero` (which takes `natDegree ≠ 0`, not `degree ≠ 0`) and
  `Multiset.exists_mem_of_ne_zero`.
* `isUnit_of_mul_eq_one` is now `IsUnit.of_mul_eq_one`; there is no `even_zero` to `exact`.

### Pitfalls found

* **An equality of ring homomorphisms into `ℝ⸨X⸩` that mentions `algebraMap ℝ[X] ℝ⸨X⸩` makes
  `isDefEq` diverge**: `⟨IsFractionRing.lift hinj, RingHom.ext fun p ↦ …⟩` for
  `φ.comp (algebraMap ℝ[X] (RatFunc ℝ)) = algebraMap ℝ[X] ℝ⸨X⸩` times out even at a million
  heartbeats, while the *pointwise* form `∀ p, φ (algebraMap _ _ p) = algebraMap _ _ p` compiles
  in a second. State such facts pointwise, and get the polynomial-level consequence with
  `Polynomial.ext` + `coeff_map` instead of `RingHom.ext`.
* `Ideal.Quotient.field` is a `def`, not an instance; Mathlib activates it with
  `attribute [local instance] Ideal.Quotient.field`, and without it `RingHom.injective` fails
  because it now wants `IsSimpleRing` of the residue field.
* The nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search exceed the
  default `synthInstance.maxHeartbeats` (the visible symptom is a search for a nonsensical
  `SMul (CurveField f) ↥(ComplexNormalization f)`); three declarations carry
  `set_option synthInstance.maxHeartbeats 1000000 in`, with the comment the style linter
  requires *after* the `set_option … in` line.
* `set x := e with h` inside a proof makes later `rw [← hfac]` fail on a goal whose type mentions
  `x`; introducing the same data opaquely with
  `obtain ⟨a, b, hab, hb⟩ : ∃ a b, … := ⟨…⟩` avoids the motive problem and reads better.
* `Finset.prod_pow` goes `∏ (f i)^n = (∏ f i)^n`, so it is used *forwards* here;
  `finprod_eq_prod_of_mulSupport_subset` leaves the summand unbeta-reduced, so the support proof
  needs `simp`, not `rw`.
* `lia` is for `ℕ`/`ℤ`; the discriminant argument is over `ℝ` and wants `linarith`.
* `Ideal.comap_ne_bot_of_integral_mem` takes the integrality proof explicitly, and
  `Algebra.IsIntegral.isIntegral` needs `(R := ℝ[X])` or its base ring stays a metavariable.
* `set_option … in` and `omit … in` both go *before* a docstring, never between it and the
  declaration.
* **The book cannot print `⧸` (U+29F8) even inside an `lstlisting`**: the mono font lacks it and
  so does the `latinmodern-math` fallback, so `make check-glyphs` fails. Write
  `HasQuotient.Quotient A I`, which elaborates, and say so in the surrounding prose.

### Code quality

* `IsIntegralClosure.exists_intNorm_eq` was written inside `namespace FractionalIdeal` and moved
  out: it is about an integral closure and a norm, not about fractional ideals. It now lives in
  `ToMathlib/RingTheory/Norm/Quadratic.lean` with the rest of the `R[i]` material.
* `Real.exists_algebraMap_eq_of_isAlgebraic` went to the *existing* mirrored file
  `ToMathlib/Analysis/Complex/Polynomial/Basic.lean`, next to the `Irreducible.natDegree_le_two`
  its proof uses, and costs the merge no new import.
* The ToMathlib interface takes `finrank F F' = 2` rather than a spanning hypothesis: the caller
  gets it from `AdjoinRoot.powerBasis` in one line, and the basis `1, i` is then built inside.
* `count_codifferent_eq_zero` was extracted from the middle of the main proof; a redundant
  `CharZero (Normalization f)` instance was deleted; the merge-cost notes were checked against
  the real import graph (`RelNorm.lean` already imports the factorization, ramification and norm
  files, so the new file is a leaf).

### The book

* §14.3.4, Milestone `ms:hv-classgroup` rewritten: the definition, the two halves of
  Corollary 4.2 with their Lean statements, the application, what the hypothesis is, and the
  deliberate omission of the converse; status `\statusreduced`, orange, "proved in Lean from the
  2-divisibility of `Cl(B[i])`".
* §14.3.4, "a word on size": the failed search for a concrete substitute is recorded, with the
  `1/f'` computation that shows what is really missing.
* §14.3.4, Milestone `ms:hv-main`: it now says where the single `sorry` will come to rest, and
  that the last step (the symmetric matrix of multiplication by `t̄`) needs nothing else.
* §14.2.3 (eleventh part of the status narrative) and §14.3.2 (Theorem 4.1 is a hypothesis, not
  a gap).
* Appendix A.1.3: three new `ToMathlib/` rows, two rows extended, the `ClassGroup.lean` row
  marked done-from-that-hypothesis; A.2.1: sixty-six modules, two hundred and twelve lemmas,
  thirteen definitions, eleven `HeltonVinnikov/` modules.
* §2.1.4: the eleventh part of the `ms:tomathlib` narrative.

### Build

`lake build`: green, 3865 jobs, one `sorry` (`HeltonVinnikov.hanselka`, unchanged), no linter
warning. `make` in `papers/`: 165 pages, `check-listings`, `check-glyphs` and `check-overflow`
all pass, 0 LaTeX warnings, 0 undefined references, 12 overfull hboxes (unchanged), 0 overfull
vboxes.

### Open `sorry`s

`HeltonVinnikov.hanselka` only, unchanged. The class-group input is a *hypothesis*
(`hdiv : ∀ C : ClassGroup (ComplexNormalization f), ∃ D, D ^ 2 = C`), not a `sorry`.

### Next

`ms:hv-main` is the only milestone of the chain left. It can be done now, threading `hdiv`
through: build `Δ = c I²` from this part, orthonormalize with `ms:hv-harder` and
`ms:hv-sylvester`, read off the matrix of multiplication by `t̄`, and remove irreducibility with
`ms:hv-irreducible`. The result would be `hanselka` from the single hypothesis that the class
group of the complexified curve is 2-divisible — at which point the package's `sorry` should
move from `HeltonVinnikov.hanselka` to that statement, which is where it belongs.

Unchanged: chapter 6 of the main library (`Curve/Defect.lean`) is the next chapter.

## Follow-up prompt: the assembly (`ms:hv-main`)

> Now let's work on `ms:hv-main`. Please take special care of code quality as the codebase is
> getting large.

The last link. With `ms:hv-classgroup` done from a hypothesis, everything Hanselka's §5 needs
was in place; what remained was to put the pieces together, and one genuine step: the
positivity of the scaled trace form.

### What the assembly needs, and the one step that is not bookkeeping

For irreducible `f`: `ms:hv-classgroup` gives `Δ = c I²` with `c` a sum of squares; `ms:hv-harder`
wants an orthonormal basis of `I` for `β(a, b) = Tr(abc)` and asks, as its hypothesis, that `β`
be positive semidefinite **at one real point** (the diagonal values are constants, so one point
suffices — the weaker form the code review of `ms:hv-harder` had asked for); then the matrix of
multiplication by `t̄` in that basis is the answer; then `ms:hv-irreducible` removes the
irreducibility.

The positivity is the step with content. Hanselka reads it off his Corollary 3.1 at every point
of the real spectrum of `ℝ[x]`, generic points included. Here Sylvester (`ms:hv-sylvester`) is
available only as `realRootedFamily_iff_eval_trace_nonneg`, a statement about
`ℝ[x][t]/(f) = A[θ]`, and what is needed is a statement about `I`, whose elements are
*quotients* of elements of `B`. Two routes:

1. **Clear denominators.** For `x ∈ I` pick `d ≠ 0` in `ℝ[x]` with `d x ∈ A[θ]`, and `e` with
   `e cᵢ ∈ A[θ]` for each `cᵢ` in a representation `c = ∑ cᵢ²`; then `(de)² β(x, x)` is a sum of
   traces of squares from `A[θ]`, so nonnegative at every point, so `β(x, x)` is nonnegative
   wherever `d e ≠ 0` — and everywhere by continuity. This needs a finite list of `cᵢ` out of
   `IsSumSq` (an induction that does not survive the passage to a common denominator), a
   denominator for the whole of `I`, and a small analytic lemma.
2. **Go to `ℝ⸨x⸩`.** "Nonnegative at the point `0`, up to infinitesimals" is exactly the
   ordering of `Lex ℝ⸨x⸩`, and *that* is an ordered field, so the sum-of-squares induction goes
   through with no denominators at all: `Tr(c y y) = ∑ Tr((cᵢ y)(cᵢ y)) ≥ 0`.

Route 2 was taken. It reuses `AdjoinRoot.nonneg_toLex_trace_mul_self` (built in the ninth part
for `ms:hv-laurentsplit`, which transferred positivity from the real points to `ℝ⸨x⸩` by
approximation), and it needs only two new ingredients: the trace commutes with the base change
`ℝ(x) → ℝ⸨x⸩` (Mathlib has nothing, but `AdjoinRoot.map_trace_mk` of the third part does it),
and a polynomial nonnegative in `ℝ⸨x⸩` has a nonnegative constant coefficient. The moral: an
ordered field is the right place to do an induction over sums of squares; clearing denominators
by hand is what one does when one has not got one.

### What was written

| file | content |
|---|---|
| `HeltonVinnikov/Main.lean` (new, 235 lines) | `IsClassGroupDivisible`; `nonneg_toLex_trace_mul_self`, `nonneg_toLex_trace_mul_mul_self`, `nonneg_eval_scaledTraceForm`; `isIntegral_root`, `charpoly_leftMulMatrix_root`, `exists_isSymm_charpoly_eq_of_basis`; `hanselka_irreducible`, `hanselka_of_isClassGroupDivisible` |
| `HeltonVinnikov/Hanselka.lean` (rewritten) | now imports `Main`; holds `classGroupDivisible` (the package's `sorry`) and proves `hanselka` from it; module docstring rewritten (the skeleton is formalized, with a file for each step) |
| `ToMathlib/LinearAlgebra/Basis/Bilinear.lean` (new) | `LinearMap.BilinForm.repr_eq_apply`: in a basis orthonormal for a bilinear form, `b.repr x i = B x (b i)` |
| `ToMathlib/RingTheory/LaurentSeries/Positivity.lean` | `+ nonneg_coeff_zero_of_nonneg_toLex` |
| `ToMathlib/RingTheory/LaurentSeries.lean` | `+ RatFunc.toLaurentSeries`, `toLaurentSeries_algebraMap` |
| `HeltonVinnikov/ClassGroup.lean` | uses `RatFunc.toLaurentSeries` instead of building the lift inline |

The matrix, in detail (`exists_isSymm_charpoly_eq_of_basis`). `t̄` is in `B` because `f` is monic
(`isIntegral_root`), so multiplication by it is an `ℝ[x]`-linear endomorphism `T` of `I`; the
matrix is `LinearMap.toMatrix b b T`. Symmetry is `scaledTraceForm_smul_left` plus the new
ToMathlib lemma, which turns the entries `b.repr (T (b j)) i` into `β(T (b j), b i)`. For the
characteristic polynomial: `I` is a lattice in `L` (`Submodule.isLocalizedModule_subtype`, from
`ms:hv-codifferent`), so `Basis.ofIsLocalizedModule` promotes `b` to an `ℝ(x)`-basis of `L` with
the same vectors, `Basis.ofIsLocalizedModule_repr_apply` identifies the base-changed matrix with
`Algebra.leftMulMatrix`, and `charpoly_leftMulMatrix_root` says that multiplication by `t̄` has
characteristic polynomial `f` in *every* basis (`LinearMap.charpoly_toMatrix` twice, through the
power basis, where Mathlib's `charpoly_leftMulMatrix` gives the minimal polynomial). Then
`Polynomial.map_injective` descends the equation from `ℝ(x)[X]` to `ℝ[x][X]`.

### Where the `sorry` now lives

`HeltonVinnikov/Hanselka.lean` imports `HeltonVinnikov/Main.lean` and keeps `hanselka`, which is
now *proved*; the file's `sorry` is `classGroupDivisible : IsClassGroupDivisible`. The
alternatives were to leave `hanselka` itself stubbed (then the package's `sorry` would not name
the missing classical theorem, and the book's plan for this milestone says it should), or to
delete `Hanselka.lean` and move the statement into `Main.lean` (then the file named after the
theorem would not hold it). The cost is that `Degree.lean`, `Reduction.lean` and
`Statement.lean`, which consume `hanselka`, now import the whole chain transitively; that is
build time, not architecture, and it is the honest picture.

`IsClassGroupDivisible` is stated for the concrete rings, quantified over `f` and over the two
`Fact` instances, rather than as "every Dedekind domain finitely generated over `ℂ` has a
divisible class group". The general form would need `Algebra ℂ (ComplexNormalization f)` and
`Algebra.FiniteType ℂ (ComplexNormalization f)` to be built, which is real work and buys the
chain nothing.

### Mathlib names confirmed

* `Module.Basis.ofIsLocalizedModule` with `ofIsLocalizedModule_apply` and
  `ofIsLocalizedModule_repr_apply` (both `@[simp]`) — a basis of a module is a basis of its
  localization, exactly what "a lattice basis is a basis of the ambient space" needs.
* `charpoly_leftMulMatrix` (root namespace, `Mathlib/LinearAlgebra/Matrix/Charpoly/Minpoly.lean`),
  `LinearMap.charpoly_toMatrix`, `Algebra.toMatrix_lmul_eq`, `Algebra.leftMulMatrix_eq_repr_mul`,
  `Matrix.charpoly_map`.
* `AdjoinRoot.minpoly_root`, `AdjoinRoot.powerBasis_gen`, `AdjoinRoot.eval₂_root`,
  `AdjoinRoot.induction_on`, `AdjoinRoot.map_trace_mk` (ToMathlib, third part).
* `HahnSeries.leadingCoeff_nonneg_iff`, `HahnSeries.zero_lt_toLex_iff` (ToMathlib, ninth part),
  `PowerSeries.coeff_coe`, `Polynomial.coeff_coe`, `Polynomial.coeff_zero_eq_eval_zero`.
* `DistribSMul.toLinearMap` (`DistribMulAction.toLinearMap` is deprecated),
  `Polynomial.map_injective`, `IsScalarTower.algebraMap_eq`.

### Searched for and missing

* **`Algebra (RatFunc K) K⸨X⸩` is not an instance**, not even with all of Mathlib imported,
  although `Mathlib/RingTheory/LaurentSeries.lean` uses `algebraMap (RatFunc F) F⸨X⸩` and
  defines `RatFunc.coeToLaurentSeries` as the coercion for it. Whatever makes it work inside
  that file is not exported. Hence `RatFunc.toLaurentSeries` in `ToMathlib/`.
* No lemma "the coordinates in a basis orthonormal for a bilinear form are the values of the
  form" — Mathlib has it only for inner product spaces (`OrthonormalBasis.repr_apply_apply`).
  Hence `LinearMap.BilinForm.repr_eq_apply`, stated with no finiteness hypothesis on the index
  (`Finsupp.sum`), which is where its neighbour `LinearMap.sum_repr_mul_repr_mul` lives.
* No "a nonnegative Hahn series has a nonnegative coefficient at its lowest visible exponent" —
  one direction of `HahnSeries.lt_iff`, added as `nonneg_coeff_zero_of_nonneg_toLex`.

### Pitfalls

* **Elaboration blows up on big terms in the context, not on the tactic.** Three timeouts, all
  cured by making a term opaque:
  - `have hpb := charpoly_leftMulMatrix (AdjoinRoot.powerBasis hG.ne_zero)` diverges at
    `isDefEq` unless `(R := RatFunc ℝ) (S := CurveField f)` are given — inferring them from
    `PowerBasis R S` is what is slow.
  - the same `have`, once it worked in isolation, still timed out inside the matrix proof;
    extracting `charpoly_leftMulMatrix_root` as its own theorem (with an arbitrary basis) fixed
    it *and* is the better statement.
  - `LinearMap.toMatrix b b (DistribSMul.toLinearMap ℝ[X] _ θ)` appearing inside a `have`'s
    statement made two later rewrites time out; introducing `T` opaquely with
    `obtain ⟨T, hT⟩ : ∃ T : … →ₗ[ℝ[X]] …, ∀ x, T x = θ • x := ⟨_, fun _ ↦ rfl⟩` made them
    instant. The same trick as the `obtain ⟨a, b, …⟩` of the eleventh part.
* **`lake build` is stricter than `lake env lean`**, again: all three timeouts above appeared
  only under `lake build`, because `lakefile.toml` sets `maxSynthPendingDepth = 3`. Verify with
  `lake build <module>`.
* A `def` whose body fails to elaborate is reported *twice*: once at the error, and once at
  every use site as "Function expected at … but this term has type …". Fix the definition first.
* `conv_rhs => rw [← b.sum_repr x]` followed by a plain `simp` is a no-op: `Basis.sum_repr` is
  itself `@[simp]`, so `simp` folds the sum straight back. Use `simp only`.
* The linter wants the comment explaining a raised `maxHeartbeats` *between* that `set_option …
  in` and whatever follows; with two `set_option`s stacked, the comment goes after the
  `maxHeartbeats` one.
* `induction hc with | @sq_add a s hs ih` — the `s` of `IsSumSq.sq_add` is implicit, so it has to
  be named with `@` before a `show`/`rw` can mention it.

### Code quality

* The `IsFractionRing.lift` of `ClassGroup.lean` became `RatFunc.toLaurentSeries` in
  `ToMathlib/`, where it fills a real gap in Mathlib's own file; both call sites now go through
  it, and both keep the map *opaque* (`obtain ⟨φ, hφ⟩ : ∃ φ, ∀ p, …`), because an equation
  between ring homomorphisms into `ℝ⸨X⸩` is what made `isDefEq` diverge in the eleventh part.
  The two positivity lemmas take `φ` and its property as hypotheses for the same reason.
* `charpoly_leftMulMatrix_root` and `isIntegral_root` are separate theorems rather than steps of
  the matrix proof: both are statements about `CurveField f` that a reader can check on their
  own, and the first fixed a timeout.
* Docstrings of `Codifferent.lean`, `Harder.lean`, `Sylvester.lean` and `Irreducible.lean`
  updated from "Milestone `ms:hv-main` is to …" to what it does, with the declaration names.
* Nothing was restated: the one general lemma the matrix argument needed went to `ToMathlib/`,
  in the file mirroring the Mathlib file its neighbour lives in.

### Build

`lake build`: **green, 3867 jobs**, one warning — `HeltonVinnikov/Hanselka.lean:67: declaration
uses 'sorry'`. No linter warnings. `ToMathlib/` is now sixty-seven modules, two hundred and
fifteen lemmas and fourteen definitions; `HeltonVinnikov/` is twelve modules.

`papers/`: `make` green, **166 pages**, `check-listings`, `check-glyphs` and `check-overflow` all
pass, 0 LaTeX warnings, 0 undefined references, 12 overfull hboxes (unchanged), 0 overfull
vboxes. Changed: the `ms:hv-main` box (rewritten, `\statusdone`), the `ms:hv-hanselka` box (now
`\statusreduced`, with the two new listings), the "word on size" paragraph, the forward-looking
sentences of the `ms:hv-sylvester` and `ms:hv-harder` boxes, §14.2.1 and §14.2.3, the twelfth
part of `ms:tomathlib`, and the three tables of Appendix A.

### Open `sorry`s

One, and it is the point of the exercise: `HeltonVinnikov.classGroupDivisible` — Hanselka's
Theorem 4.1, the `2`-divisibility of `Cl(B[i])`.

### Next

The Helton–Vinnikov subproject is finished as far as it can go without Jacobians. The next
chapter of the main library is 6, `FiniteFreeCurves/Curve/Defect.lean` (Theorem 1.1), the first
consumer of `heltonVinnikov`.

## Follow-up prompt: whole-subproject code review (`/code-review xhigh --fix`)

> Please do the normal code review. Note that the change is probably larger than before, so
> please check again if all definitions and theorems are declared correctly, and code is written
> following the Mathlib standards.

A review of the whole working tree (68 paths: the eleven `HeltonVinnikov/` modules, the
forty-odd new `ToMathlib/` modules, the book and `CLAUDE.md`), run at `xhigh` with `--fix`.

**No correctness findings.** The mathematics of the chain was re-derived rather than trusted to
the build: `IsMonicTernaryForm.scaleRoots` against `coeff_scaleRoots` including `c = 0`; the
`(A, B)` order in `heltonVinnikov`'s `⟨B, A, …⟩` against `Represents`; the `t = 0` and `(1,0)`
density argument of `represents_of_forall_charpoly`; the `n ≤ 1` edge cases of
`sum_sq_apply_eq_charpoly_coeff`; the degree bookkeeping of `exists_bivariate`; Djoković's
descent measure; and the positivity transfer of `Trace/LaurentSeries.lean`. Thirteen findings,
all about placement, hygiene and documentation.

### Applied

1. **`ToMathlib/FieldTheory/PrimitiveElement.lean` did not mirror its destination.** Its
   docstring names `Mathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean`, and `CLAUDE.md`
   makes the path the statement of where a lemma upstreams to. Moved to
   `ToMathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean`. (The two files that *do* deviate,
   `Trace/Splits.lean` and `BilinearForm/Reduction.lean`, say in their docstrings why; this one
   did not.)
2. **Four merge costs were overstated.** A "merge costs one import" line has to be checked
   against the *transitive* imports of the destination file, not its header:
   `Algebra/Polynomial/BigOperators.lean` already reaches `Order/Ring/Defs.lean` through
   `Polynomial/Monic.lean`; `Algebra/Ring/SumsOfSquares.lean` reaches `Field/Basic.lean` through
   `Group/Subgroup/Even.lean`; `Cyclotomic/Roots.lean` reaches `IsAlgClosed/Basic.lean`; and
   `DedekindDomain/Different.lean` reaches both `FreeModule/PID.lean` and
   `Dimension/Localization.lean`. All four now say "costs no import" and name the path.
3. **A seven-line block was duplicated** in `mem_range_expand_iff` and
   `exists_sum_expand_mul_single`. Extracted as
   `LaurentSeries.exists_nonneg_natCast_mul_add_order` (multiplying by `X ^ (e·N)` for a large
   `N` makes a Laurent series a power series).
4. `exists_basis_isDominant_or_apply_self_eq_zero_aux` is now `private`, like its sibling
   `exists_basis_iIsOrtho_isUnit_aux`: it leaked a monomorphic `∀ (k : ℕ) (J : Type) …`
   induction statement into `ToMathlib`'s public API.
5. A non-terminal bare `simp` before `ring` in `Algebra.norm_add_mul`, replaced by the
   `simp only` that `simp?` reports — a bare `simp` there breaks on any change to the
   `Matrix.cons_val*` set, in either direction (leaving a goal `ring` cannot close, or closing it
   and making `ring` fail with "no goals").
6. Redundant and unused imports: `NewtonPuiseux.lean` imported both `Mathlib.…PowerSeries.Expand`
   and `ToMathlib.…PowerSeries.Expand`, which re-exports it; `LaurentSeries/Real.lean` imported
   `…LaurentSeries.Ramified` and used nothing from it, which pulled field theory and roots of
   unity into the cone of `HeltonVinnikov/Unramified.lean` for nothing.
7. Three stray double blank lines (`BilinearForm/Reduction.lean`, `Logic/Equiv/Fin/Basic.lean`,
   `LaurentSeries/Real.lean`), a shadowed hypothesis (`obtain ⟨u, hu⟩ := hu.2 …` rebinding the
   bijectivity `hu` in `IsDominant.degree_eq_zero_of_bijective`), a "a integrally closed" typo,
   and the two undocumented lemmas of `PowerSeries/Order.lean` — `X_pow_mul_divXPow` is the one
   fact a caller of `divXPow` must know, that it is a genuine quotient when `Xᵏ ∣ φ`.
8. `CLAUDE.md` still said `Curve/TernaryForm.lean` is "the one module of `FiniteFreeCurves/` the
   subproject imports", which the chain makes false: `Bivariate.lean` imports
   `Polynomial/RealRooted.lean` and `Degree.lean` imports `Polynomial/RootVector.lean`, both
   foundational modules the import rule allows. Since the subproject invariant in the same
   document is stated *on imports*, the stale sentence would read as a violation.

### Not applied, deliberately

`@[simp] HahnSeries.mapRingHom_apply` unbundles the ring hom, so `simp` rewrites
`mapRingHom f x` to `x.map f` before the sibling `@[simp] coeff_mapRingHom` can match — the
second lemma only ever fires through an explicit `rw`, and the simp-normal form of every
statement about the bundled hom is the unbundled one, which is the opposite of the file's stated
purpose. Dropping the attribute changes proof behaviour in four downstream modules, so it is a
change to make deliberately, not inside a review. Recorded here instead.

### Gaps in the review's own `--fix` pass, found by re-checking it

* The file move of (1) left two stale paths the review did not update: the book's `ms:tomathlib`
  paragraph (`papers/chapter-2/section-1/subsection-4.tex`, the seventh part's file list) and
  this record's own seventh-part file list. Both now name
  `FieldTheory/IntermediateField/Adjoin/Basic.lean`. Moral: a `ToMathlib/` file is named in four
  places — `ToMathlib.lean`, the Appendix A.1.3 table, the chapter-2 census and `CLAUDE.md`'s
  directory census — and a rename has to visit all four plus the records.
* The finding about **transitively-implied imports** was reported as applied and was not. Each
  claim was checked and then applied: `HeltonVinnikov/ClassGroup.lean` dropped
  `HeltonVinnikov.Codifferent` and `ToMathlib.Analysis.Complex.Polynomial.Basic` (both reached
  through `HeltonVinnikov.Unramified`, the second via `Sylvester → Trace.Signature`);
  `HeltonVinnikov/Main.lean` dropped `ToMathlib.RingTheory.Trace.LaurentSeries` (through
  `ClassGroup → Unramified`); `ToMathlib/RingTheory/DedekindDomain/SplitUnramified.lean` dropped
  `Mathlib.LinearAlgebra.FreeModule.PID` (through `ToMathlib.…DedekindDomain.Different`). These
  are what Mathlib's `shake` removes. `LaurentSeries/Real.lean`'s header was also sorted.
* Two lines the review lengthened past 100 characters in `CLAUDE.md` were rewrapped.
* The total `ToMathlib/` figures are unchanged, but two *per-part* figures in the book's
  `ms:tomathlib` census move by one and had to follow: the fourth part (Harder--Djoković) goes
  from twenty-three lemmas to twenty-two, because the reduction helper is now `private` and the
  count recipe is `^theorem`; the seventh part (the finite extensions of `K((x))`) goes from
  twenty-seven to twenty-eight, because the extracted
  `exists_nonneg_natCast_mul_add_order` serves `mem_range_expand_iff` and
  `exists_sum_expand_mul_single`, which are that part's "image of the substitution", not the
  sixth part's Newton–Puiseux.

### Build

`lake build` green at 3867 jobs, the sole warning the documented
`HeltonVinnikov/Hanselka.lean:67: declaration uses 'sorry'`; no linter warnings. `make` in
`papers/` green at 166 pages, `check-listings`, `check-glyphs` and `check-overflow` all passing.
The `ToMathlib/` census reproduces exactly under the recipe `CLAUDE.md` prescribes — sixty-seven
modules, two hundred and fifteen `^theorem`s, fourteen definitions — the extracted lemma of (3)
and the newly-`private` theorem of (4) cancelling.

## Follow-up prompt: `HeltonVinnikov.classGroupDivisible`

> Now let's work on `HeltonVinnikov.classGroupDivisible`. Please take special care of the code
> quality as the codebase is getting large.

### The theorem itself cannot be proved, and this was re-checked rather than assumed

`classGroupDivisible` was Hanselka's Theorem 4.1: the `2`-divisibility of `Cl(B[i])`, the class
group of the coordinate ring of the complexified normalized curve. Before doing anything else
the claim in `CLAUDE.md` that Mathlib cannot support it was re-verified against the pinned
Mathlib, because it was written several sessions ago:

* `grep -rln "genus" Mathlib/` — **nothing**. No genus of a curve, in any form.
* No Riemann–Roch, no Abel–Jacobi, no Jacobian, no abelian varieties.
  `Mathlib/AlgebraicGeometry/` has `AlgebraicCycle/`, `OrderOfVanishing.lean` and
  `EllipticCurve/`, but nothing that computes on a curve of general genus.
* `Mathlib/RingTheory/PicardGroup.lean` is the Picard group **of a commutative ring**
  (`CommRing.Pic`, with `ClassGroup.equivPic`); its own TODO list says connecting it to
  invertible sheaves on `Spec R` is not done. There is no Picard group of a scheme.
* `Mathlib/NumberTheory/FunctionField.lean` does have the right vocabulary for the hypotheses
  — `FunctionField F K` (a finite extension of `F⟮X⟯`) and `FunctionField.ringOfIntegers F K =
  integralClosure F[X] K`, with the `IsDedekindDomain` instance — but nothing about the
  geometry.

The mathematics leaves no way round this. For `R` the coordinate ring of a smooth affine curve
`C` over an algebraically closed field, `Pic(C) = Pic(C̄)/⟨points at infinity⟩`, and its
divisibility *is* the surjectivity of multiplication by `n` on `Jac(C̄)`. The two standard
proofs are (i) `Jac` is an abelian variety, so `[n]` is a nonconstant isogeny, hence surjective
on points of an algebraically closed field, and (ii) over `ℂ`, `Pic⁰ ≅ ℂ^g/Λ` by Abel–Jacobi.
A third route, `Pic(C)/n ↪ H²_ét(C, μₙ) = 0` by Artin vanishing on an affine curve, needs étale
cohomology. Each needs a foundation Mathlib does not have; the elliptic-curve case is concrete
(the duplication formula is a quartic, solvable over `ℂ`) but does not generalise, because for
genus `> 1` the surjectivity is a dimension count on the Jacobian. So no part of the statement
was provable, and the `sorry` stays.

What is used is also not weaker than the whole theorem. `hdiv` enters
`FractionalIdeal.isNarrowSquare_coeIdeal_of_isSquare_neg_one` only for the classes of *primes*
of `B[i]`, but the squares form a subgroup and every class is a product of prime classes, so
"every prime class is a square" and "the class group is `2`-divisible" are the same statement.

### What was done instead: the assumption now names a classical theorem

The `sorry` was moved off the project's own vocabulary and onto a self-contained statement.
Before, the whole chain rested on

```lean
theorem classGroupDivisible : IsClassGroupDivisible := sorry
```

whose content could only be read by unfolding `IsClassGroupDivisible`, `ComplexNormalization`
and `CurveField` and interpreting two `Fact` instances. A reader auditing what the package
assumes had three definitions to chase. Now `HeltonVinnikov/Hanselka.lean` holds

```lean
theorem classGroup_exists_pow_eq (k : Type*) {R : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing R] [IsDedekindDomain R] [Algebra k R] [Algebra.FiniteType k R]
    {n : ℕ} (hn : n ≠ 0) (C : ClassGroup R) :
    ∃ D, D ^ n = C :=
  sorry
```

— no object of this package occurs in it — and **`classGroupDivisible` is now a proved
theorem**, as is `IsClassGroupDivisible`. The statement is deliberately weaker than the
classical theorem where that is free (`CharZero k`, although divisibility holds in every
characteristic), since it is an assumption.

`IsDomain R` was dropped from the hypotheses: the `overlappingInstances` linter pointed out
that `IsDedekindDomain R` already implies it.

Two proved steps take it to the chain.

1. `classGroup_exists_pow_eq_of_isSquare_neg_one`: a Dedekind domain finitely generated over
   `ℝ` in which `-1` is a square contains `ℝ[i] ≅ ℂ`, and generators over `ℝ` generate over `ℂ`
   too, so the assumption applies with `k = ℂ`. Proved with `Complex.liftAux`,
   `IsScalarTower.of_algebraMap_eq` and `Algebra.FiniteType.of_restrictScalars_finiteType`.
2. The `Complexification` section checks the two hypotheses for `B[i]`:
   `isSquare_neg_one_complexNormalization` (the adjoined root is integral over `B`, so
   `complexI : ComplexNormalization f` exists and squares to `-1`) and
   `finiteType_complexNormalization` (`B[i]` is module-finite over `B`, which is module-finite
   over `ℝ[x]`, which is finitely generated over `ℝ`).

Both live in `Hanselka.lean` rather than next to `ComplexNormalization` in `ClassGroup.lean`:
they are not part of Milestone `ms:hv-classgroup`, they exist only to discharge the assumption,
and `Hanselka.lean` is the top of the import graph, so nothing below can be slowed by them.

### The dead end that shaped the design: `Algebra.complexToReal`

The obvious route — put an `Algebra ℂ (ComplexNormalization f)` instance on the concrete ring
and apply the general theorem with `k = ℂ` directly — was tried first and **does not work**.
Declaring that instance switches on Mathlib's

```lean
instance (priority := 900) Algebra.complexToReal {A} [Semiring A] [Algebra ℂ A] : Algebra ℝ A
```

which outranks `Subalgebra.algebra'` (priority 500), the instance that gave
`↥(ComplexNormalization f)` its `ℝ`-algebra structure in the first place. From that point on
`Algebra ℝ ↥(ComplexNormalization f)` resolves to a *different* structure, and the symptoms are
two:

```
error: synthesized type class instance is not definitionally equal to expression inferred by
typing rules, synthesized Algebra.complexToReal, inferred (ComplexNormalization f).algebra'
error: failed to synthesize instance of type class IsScalarTower ℝ ℝ[X] ↥(ComplexNormalization f)
```

the second being fatal, since that tower is what carries `Algebra.FiniteType ℝ` up from `ℝ[x]`.
Raising `Subalgebra.algebra'` or erasing `Algebra.complexToReal` for the file would work but is
a global change made to dodge a local problem. Stating the intermediate step over a *variable*
ring is the clean fix: there `Algebra ℝ R` is a local instance, local instances outrank every
global one, and the `ℂ`-structure introduced by `let _ : Algebra ℂ R := …` inside the proof
cannot displace it. This is recorded in `CLAUDE.md` and as a `leannote` in the book.

Smaller frictions on the way:

* `Complex.lift` and `Complex.liftAux` are in `Mathlib/LinearAlgebra/Complex/Module.lean`, not
  under `Mathlib/Data/Complex/` (which at this version holds only `Basic` and `BigOperators`).
* `IsScalarTower.of_algHom` looks like the right lemma but its conclusion carries
  `Algebra.complexToReal.toSMul` for `SMul ℝ ℂ` where the goal carries
  `Complex.instRCLike.toSMul`, and the two are not defeq without unfolding `Complex.mulAux`,
  which the module system does not expose.
* `algebraMap ℂ R` for an instance defined as `f.toRingHom.toAlgebra` is **not** `rfl`-equal to
  `f` once the instance is named — the `Semiring` paths differ and the defeq is blocked on
  unexposed `instAdd`/`instNeg`. The way through is propositional:
  `rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]`.
* `Algebra.FiniteType.trans` leaves the middle ring a metavariable ("typeclass instance problem
  is stuck"); pass `(S := ℝ[X])`. `Algebra.FiniteType.of_restrictScalars_finiteType` takes its
  three rings explicitly. `Module.Finite R A → Algebra.FiniteType R A` is an instance.
* Every declaration touching `↥(ComplexNormalization f)` still needs
  `set_option synthInstance.maxHeartbeats 1000000 in`, as elsewhere in the subproject.

### Mathlib names searched for

Found and used: `Complex.liftAux`, `RingHom.toAlgebra`, `RingHom.algebraMap_toAlgebra`,
`AlgHom.toRingHom_eq_coe`, `RingHom.coe_coe`, `AlgHom.commutes`,
`IsScalarTower.of_algebraMap_eq`, `Algebra.FiniteType.trans`,
`Algebra.FiniteType.of_restrictScalars_finiteType`, `Module.Finite.trans`,
`Polynomial.monic_X_pow_add_C`, `Complex.isAlgClosed`, `IsAlgClosed`.
Found and *not* used: `IsScalarTower.of_algHom` (see above), `FunctionField.ringOfIntegers`
(the statement over a general Dedekind domain finitely generated over `k` is shorter than the
one over a ring of integers and applies without building `Algebra (RatFunc ℂ) (L(i))`),
`RootableBy`/`DivisibleBy` (constructive classes carrying a root function; the `∃ D, D ^ n = C`
form is what the consumer wants).
Missing, and the reason the `sorry` stays: genus, Riemann–Roch, Jacobian, abelian varieties,
Picard group of a scheme.

### Book, `CLAUDE.md`

* `papers/chapter-14/section-3/subsection-4.tex`: Milestone `ms:hv-hanselka` now displays
  `classGroup_exists_pow_eq`, says why it mentions nothing of the package, displays
  `IsClassGroupDivisible` together with the now-proved `classGroupDivisible`, and describes the
  two-step bridge; its `\statusreduced` line names the general theorem. A new `leannote` after
  the box records the `Algebra.complexToReal` trap. The closing paragraph of the subsection and
  the subsection's opening sentence name the new `sorry`.
* `papers/chapter-14/section-2/subsection-1.tex` and `.../subsection-3.tex`: the project's
  single remaining assumption is renamed in the three places that state it.
* `papers/chapter-A/section-1/subsection-3.tex` (file table) and
  `papers/chapter-A/section-2/subsection-1.tex` (status table): same.
* A repository-wide pass fixed eight `\lean{...\_...}` occurrences introduced by these edits:
  `\lean{}` is `\path`, so an escaped underscore prints literally.
* `CLAUDE.md`: the four places naming the package's `sorry`; the `ms:hv-main` paragraph now
  warns against turning the real form back into a direct `ℂ` application; and a thirteenth
  entry in the pitfall list records `Complex.liftAux`, the `Algebra.complexToReal` priority
  trap, the `RingHom.toAlgebra` rewrite, the `Algebra.FiniteType` signatures, and what Mathlib
  lacks.

### Build

`lake build` green at 3867 jobs, sole warning `HeltonVinnikov/Hanselka.lean:95:8: declaration
uses 'sorry'`, no linter warnings. `make` in `papers/` green at 167 pages (was 166), 12 overfull
hboxes as before, 0 overfull vboxes, 0 LaTeX warnings, 0 missing characters;
`check-listings`, `check-glyphs` and `check-overflow` all pass.

### Open `sorry`s

One, unchanged in content and changed in form: `HeltonVinnikov.classGroup_exists_pow_eq`,
Hanselka's Theorem 4.1 — the class group of a Dedekind domain finitely generated over an
algebraically closed field of characteristic zero is divisible. `classGroupDivisible`,
`hanselka`, `heltonVinnikov` and everything below them are proved from it.
