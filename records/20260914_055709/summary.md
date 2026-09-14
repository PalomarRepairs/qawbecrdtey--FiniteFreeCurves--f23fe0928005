# Session 2026-09-14 05:57 UTC — Walsh's theorem, proved

(The directory timestamp is the machine clock a couple of minutes after the first prompt; the
session started with `/clear`.)

## Prompt

> Now let's work on Walsh's theorem, taking the route you have suggested. However, as the Walsh's
> theorem shouldn't be too hard, let's omit or postpone the proof of the 'easy theorem'. If you
> have questions, please feel free to ask.

Interpretation: take the Grace–Walsh–Szegő route recommended in the book (ch. 12, §12.3.1), and
skip Milestone `ms:walsh-easy` (`Walsh/Easy.lean`: point masses and degree two). No questions
were needed; the one design question (over which field to define `⊞[n]`) had an answer the book
itself suggests (plan item 5 of §12.3.3).

## Outcome

**Walsh's theorem is proved.** `FiniteFree.RealRooted.conv` in `Walsh/Statement.lean` has a
proof, no `sorry` anywhere, `lake build` (both libraries, 2899 jobs) clean with no warnings.
The whole subproject was written in this session: four files, 593 lines.

```lean
theorem RealRooted.conv {n : ℕ} {p q : ℝ[X]} (hp : RealRooted p) (hq : RealRooted q)
    (hpn : p.natDegree = n) (hqn : q.natDegree = n) : RealRooted (p ⊞[n] q)
```

**Statement change, recorded here and mirrored in the book (§12.2.1):** the book's planned
statement had `(hpm : p.Monic) (hqm : q.Monic)`. Dropped, per the standing rule "keep hypotheses
minimal": a nonzero constant factor changes neither the roots nor, by bilinearity, the convolution
up to the same factor (`C_mul_conv`, `conv_C_mul`), and the reduction to root vectors goes
through the new `C_leadingCoeff_mul_rootPoly_sortedRoots`, which needs no `Monic` either. There
are no consumers yet, so nothing downstream was affected.

## What was built, in order

### Main library (prerequisites that did not exist yet)

1. **`Polynomial/RootVector.lean` — `rootPoly` generalized** from `Fin n → ℝ` to `Fin n → R` for
   any `[CommRing R]`. Lemmas keep exactly the instances they need: `natDegree_rootPoly` gets
   `[Nontrivial R]`, `roots_rootPoly` gets `[IsDomain R]`, the rest none. New:
   `rootPoly_eq_multiset_prod`, `map_rootPoly` (`(rootPoly α).map f = rootPoly (f ∘ α)`),
   `C_leadingCoeff_mul_rootPoly_sortedRoots`; `rootPoly_sortedRoots` is now a one-line corollary.
   `Affine.lean` and `Rolle.lean` compile unchanged.
2. **`Convolution/Def.lean` (new)** — Milestones `ms:conv-def` and `ms:conv-algebra`, over an
   arbitrary `[Field K]` (`[CharZero K]` on the lemmas that invert `n!`), by the book's
   coefficient formula (the design decision "defined by the coefficient formula" is kept; only the
   field is generalized, reason: the Walsh proof needs `⊞[n]` over `ℂ`). Contents: `convWeight K`,
   `conv`, notation `⊞[n]` (scoped to `FiniteFree`), `convWeight_comm/_zero_left/_zero_right`,
   `map_convWeight`, `coeff_conv`, `coeff_conv_of_lt`, `natDegree_conv_le`, `coeff_conv_self`,
   `natDegree_conv` (hypotheses: `p.coeff n ≠ 0`, `q.coeff n ≠ 0` — weaker than Monic),
   `conv_monic`, `conv_add_left/right`, `conv_smul_left/right`, `C_mul_conv`, `conv_C_mul`,
   `zero_conv`, `conv_zero`, `convBilin`, `conv_comm`, `X_pow_conv`, `conv_X_pow`, `map_conv`,
   and the **differential-operator form** (paper eq. (64), part of `ms:conv-symbol`):
   `conv_eq_sum_iterate_derivative : p.natDegree ≤ n → p ⊞[n] q = ∑ k ∈ range (n+1),
   ((n-k)!/n! * q.coeff (n-k)) • derivative^[k] p`.
3. **`Convolution/Covariance.lean` (new)** — the point-mass identity of `ms:conv-covariance`:
   `pow_X_sub_C_conv : (X - C a)^n ⊞[n] q = taylor (-a) q` for `q.natDegree ≤ n`, and its
   evaluated form. Proved from the operator form, not the permutation formula.
   `taylor_conv`, `scaleRoots_conv`, additivity: still planned.
4. Root module `FiniteFreeCurves.lean` imports the two new modules.

### Walsh subproject (`Walsh/`, new library)

- `lakefile.toml`: `[[lean_lib]] name = "Walsh"`, `defaultTargets = ["FiniteFreeCurves", "Walsh"]`.
  Root module `Walsh.lean` imports the four files.
- **`Walsh/Laguerre.lean`** (224 lines). Half-planes are `{z | c < (u * z).im}` (`u = 1`: above
  height `c`; `u = -1`: below `-c`). `HalfPlaneStable u c g` (structure: `g ≠ 0`, no root in the
  half-plane). `polar n w g := n • g - (X - C w) * derivative g` (general `CommRing`),
  `coeff_polar`, `natDegree_polar_le`. The disk inequality
  `normSq_sum_add_card_mul_im_sum_le` (convexity of `{s | d|s|² + im s ≤ 0}` as a sum inequality,
  by multiset induction; the Cauchy–Schwarz step is `nlinarith` with hints `(m·s.re − σ.re)²`,
  `(m·s.im − σ.im)²` and the two hypotheses multiplied by `m(m+1)` and `m+1`), the core inequality
  `natCast_ne_mul_sum_inv`, and **Laguerre's theorem** `HalfPlaneStable.polar`.
- **`Walsh/Polarization.lean`** (184 lines). The pairing
  `pair n g P := ∑ k ∈ range (n+1), g.coeff k * (-1)^k * P.coeff (n-k) / C(n,k)` — the
  polarization of `g` at `z` when `P = ∏ (X - C (z i))`, with no `esymm` and no `MvPolynomial`.
  `pair_X_sub_C_pow` (diagonal), `pair_sub_C`, `pair_X_sub_C_mul` (the recursion
  `⟨g,(X-w)P⟩ₙ₊₁ = ⟨polar (n+1) w g, P⟩ₙ/(n+1)`), `pair_ne_zero` (induction on `n` via
  `Fin.prod_univ_castSucc` + Laguerre), `exists_pair_eq_eval` (Grace–Walsh–Szegő for open
  half-planes; needs `u ≠ 0` so the half-plane is nonempty in the constant case).
- **`Walsh/Coincidence.lean`** (105 lines). `shiftPoly n q x := ∑ k, C ((-1)^k * (hasseDeriv k q).eval x) * X^k`
  (the polynomial `ζ ↦ q(x - ζ)`; `eval_shiftPoly`), the link
  `eval_conv_eq_pair : (P ⊞[n] q).eval x = pair n (shiftPoly n q x) P` (needs only
  `q.natDegree ≤ n`; the degree bound on `P` turned out unnecessary and was dropped), and the
  coincidence theorem `exists_eval_sub_eq_zero`.
- **`Walsh/Statement.lean`** (80 lines). `Walsh.realRooted_rootPoly_conv` (root vectors; the
  two-half-planes argument with `c = -ε` for every `ε > 0`, `u = 1` and `u = -1`, then
  `Splits.of_splits_map_of_injective`) and `FiniteFree.RealRooted.conv`.

Only `RealRooted.conv` is in namespace `FiniteFree`; everything else is in `Walsh`, as the rules
require. The invariant "`RealRooted.conv` appears outside `Walsh/` only in
`Convolution/RealRooted.lean`" holds vacuously (that consumer file does not exist yet).

### Route actually taken vs. the book's plan

The book's file plan (Gauss–Lucas, a symmetric-multi-affine predicate on `MvPolynomial`, the
permutation formula over `ℂ`) was replaced by: Laguerre's theorem (which *is* the half-plane
Gauss–Lucas in the form the induction needs), the pairing (a linear functional of `P_z`, so
"symmetric multi-affine" is automatic), and the operator form of `⊞[n]` instead of the
permutation formula. The permutation formula (`ms:perm`) is not needed for Walsh at all. Also,
*open* half-planes suffice: the real line lies in `{im z > -ε}` and `{im z < ε}` for every `ε`,
so no closed-region/limiting argument is needed. All of this is now written into the book
(§12.1.2, §12.3.1, §12.3.3).

## Mathlib: found and used

`Polynomial.Splits.eval_derivative` (logarithmic derivative as a multiset sum),
`Splits.eval_eq_prod_roots`, `Splits.natDegree_eq_card_roots`, `IsAlgClosed.splits`,
`Polynomial.Splits.of_splits_map_of_injective` (exactly "all complex roots real ⇒ splits over ℝ"),
`Splits.C`, `Splits.mul`, `coeff_iterate_derivative`, `hasseDeriv_coeff`,
`factorial_smul_hasseDeriv`, `natDegree_hasseDeriv_le`, `taylor_coeff`, `taylor_eval`,
`natDegree_taylor`, `eval_eq_sum_range'`, `coeff_X_add_C_pow`, `coeff_X_sub_C_mul`,
`mul_coeff_zero`, `coeff_C_mul_X_pow`, `finsetSum_coeff`, `eval_finsetSum`,
`natDegree_sum_le_of_forall_le`, `natDegree_C_mul_X_pow_le`, `monic_of_natDegree_le_of_coeff_eq_one`,
`natDegree_eq_of_le_of_coeff_ne_zero`, `Finset.Nat.sum_antidiagonal_swap`,
`Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk`, `Finset.Nat.antidiagonal_zero`,
`Finset.mem_antidiagonal`, `Finset.range_mono`, `Finset.sum_range_succ'`, `Finset.sum_div`
(needs `Mathlib.Algebra.BigOperators.Field`), `Fin.prod_univ_castSucc`, `Multiset.prod_map_erase`,
`Multiset.sum_map_mul_left`, `Nat.factorial_mul_descFactorial`,
`Nat.choose_mul_factorial_mul_factorial`, `Nat.add_choose_mul_factorial_mul_factorial`,
`Nat.choose_succ_right_eq`, `Nat.choose_mul_succ_eq`, `Nat.choose_symm`, `Nat.sub_sub_self`,
`Nat.cast_choose K h : (n.choose k : K) = n ! / (k ! * (n - k)!)` (explicit `K`; in
`Mathlib/Data/Nat/Choose/Cast.lean`, needs `[DivisionSemiring K] [CharZero K]`; use it
instead of re-deriving the division form from `Nat.choose_mul_factorial_mul_factorial`),
`Complex.inv_im`, `Complex.normSq_inv`, `Complex.normSq_pos`, `Complex.normSq_apply`,
`Complex.ofRealHom`, `Complex.ofReal_injective`, `le_of_forall_pos_lt_add`, `LinearMap.mk₂`
(needs `Mathlib.LinearAlgebra.BilinearMap`).

## Mathlib: searched for and missing / renamed

- `Nat.succ_mul_choose_eq` — does not exist at this version; `(n+1)·C(n,k) = C(n+1,k+1)·(k+1)` is
  `(Nat.choose_succ_right_eq (n+1) k).trans (Nat.choose_mul_succ_eq n k).symm`.
- `Finset.sum_antidiagonal_swap` — lives in namespace `Finset.Nat`.
- `Finset.antidiagonal_zero` — for ℕ it is `Finset.Nat.antidiagonal_zero`.
- `Finset.range_subset` is `range n ⊆ s ↔ ∀ x < n, x ∈ s`, not the monotonicity statement; use
  `Finset.range_mono`.
- `Polynomial.finset_sum_coeff`, `eval_finset_sum` — deprecated; `finsetSum_coeff`, `eval_finsetSum`.
- `push_neg` — deprecated in favour of `push Not`; avoided instead.
- No coefficient lemma for `p.comp (-X)` (only `roots_comp_neg_X`, `degree_comp_neg_X`,
  `comp_neg_X_leadingCoeff_eq`); this is why `shiftPoly` is defined as an explicit sum of
  Hasse derivatives rather than as `q.comp (C x - X)`.
- Nothing on Laguerre, Gauss–Lucas, Grace, or Grace–Walsh–Szegő, as the book had recorded.

## Dead ends and lessons (all resolved)

- **`(by omega)` on a lemma with an implicit index that is still a metavariable** (e.g.
  `coeff_eq_zero_of_natDegree_lt (by omega)` inside `rw`, `Finset.range_subset.2 (by omega)`
  inside `Finset.sum_subset`): omega runs before unification and sees `?n`, reporting a bogus
  counterexample. Fix: name the implicit, `(p := p) (n := m + k)`.
- **`rw [Finset.sum_range_succ]` / `sum_range_succ'` rewrite the first matching sum**, which was
  the wrong one twice in `pair_X_sub_C_mul`; pass the function explicitly (`sum_range_succ E n`).
- **`Σ` is a reserved token** and cannot be a `set` variable name.
- **`set m : ℝ := T.card`** does not insert the coercion; write `(T.card : ℝ)` inline instead.
- **`rw [h1, convWeight, ...]` order**: `h1 : n - (k₀ - k) = …` must come *after* unfolding
  `convWeight`, which exposes a second occurrence.
- `linear_combination` coefficients for `e1`, `e2` in the core inequality had to be worked out by
  hand (`τ.im * h1 - τ.re * h2` and `-(n + X) * h1 - Y * h2` with `X = τ.re σ.re - τ.im σ.im`,
  `Y = τ.re σ.im + τ.im σ.re`).
- `field_simp` closes several goals on its own; a following `ring` then errors with "no goals".
- The multiset-indexed version of Cauchy–Schwarz is not in Mathlib in a directly usable form;
  the direct `nlinarith` induction (with the `m = 0` case split off) was quicker than converting
  to `Finset` sums or to `Convex.sum_mem`.

## Open `sorry`s

None, in either library.

## Postponed / still planned

- `Walsh/Easy.lean` (Milestone `ms:walsh-easy`): postponed by the prompt. Its `discrim_conv_two`
  is still referenced by the Fujie chapter (§13.2.3) as a shared computation.
- `Convolution/RealRooted.lean` (`ms:conv-realrooted`): the consumer file, to restate
  `Walsh.realRooted_rootPoly_conv` under the planned names; `ms:hyperbolic` follows.
- `ms:conv-symbol` (symbol, associativity, `frozen` as a linear map), `ms:perm`, the rest of
  `ms:conv-covariance` (`taylor_conv` from the point-mass identity once associativity exists,
  `scaleRoots_conv`), `ms:conv-additivity`.

## Book changes (same session, per the maintenance rules)

- ch. 2 §2.2.1 (`ms:rootpoly`): listing over `R`, new lemmas, status updated, leannote paragraph
  on the generalization. §2.2.2 (`ms:sortedroots`): `C_leadingCoeff_mul_rootPoly_sortedRoots`.
- ch. 3 §3.1.1 (`ms:conv-def`): listing over `K`, status done, leannote on the field (replaces
  "weights are real numbers from the start"). §3.1.2 (`ms:conv-algebra`): done. §3.1.3
  (`ms:conv-symbol`): note that the operator form is done. §3.3.1 (`ms:conv-covariance`):
  point-mass identity added, route noted. §3.4.1: theorem without "monic", `RealRooted.conv`
  proved, `ms:conv-realrooted` status `planned` instead of `assumed`. §3.4.3: Walsh row marked
  proved.
- ch. 5 §5.1.3 (`ms:hyperbolic`): status `planned` instead of `assumed`; text updated.
- ch. 12: intro; §12.1.2 (three remarks: open half-planes, no permutation formula, Laguerre);
  §12.2.1 orange `assumption` box → blue milestone `ms:walsh-thm` (new label), listing without
  `Monic`, leannote updated; §12.2.3 past tense, easy cases postponed; §12.3 intro; §12.3.1 the
  full formalized proof; §12.3.2 alternative not needed; §12.3.3 replaced the plan by three new
  milestone boxes `ms:walsh-laguerre`, `ms:walsh-gws`, `ms:walsh-coincidence` (listings copied
  from the compiled code) and the file list.
- ch. 1 §1.2.3, §1.2.4; ch. 13 §13.2.3; ch. 14 §14.2.3: one sentence each.
- Appendix A.1.1, A.1.2, A.1.3 (file tables: `Convolution/Def`, `Covariance`, the four Walsh
  files), A.2.1 (current status).
- `make` in `papers/`: `check-listings` 173 files clean, LuaLaTeX 0 errors, 0 undefined
  references, `check-glyphs` clean, 122 pages (119 before), **13 overfull boxes, the same count as
  before this session** (three new ones from over-long appendix table rows and a `\file{}` path
  mid-sentence were removed by shortening; a first background `make` silently ran in the wrong
  directory and had to be repeated with `make -C papers`). Pages 87 and 91 (the new Walsh boxes)
  rendered with `gs` and inspected.

## `CLAUDE.md`

Updated: Walsh done (statement, route, namespaces, `Easy.lean` postponed), Lake wiring (Walsh
declared; Fujie/HV not), the was/is table (`rootPoly` over `R`, `conv` over `K`), new pitfalls
(antidiagonal lemma namespaces, missing `Nat.succ_mul_choose_eq`, deprecations, the
omega-metavariable trap).

## Files changed in the working tree (not committed, per the standing rule)

```
CLAUDE.md
lakefile.toml
FiniteFreeCurves.lean
FiniteFreeCurves/Polynomial/RootVector.lean
FiniteFreeCurves/Convolution/Def.lean          (new)
FiniteFreeCurves/Convolution/Covariance.lean   (new)
Walsh.lean                                     (new)
Walsh/Laguerre.lean                            (new)
Walsh/Polarization.lean                        (new)
Walsh/Coincidence.lean                         (new)
Walsh/Statement.lean                           (new)
papers/chapter-1/section-2/subsection-3.tex
papers/chapter-1/section-2/subsection-4.tex
papers/chapter-2/section-2/subsection-1.tex
papers/chapter-2/section-2/subsection-2.tex
papers/chapter-3/section-1/subsection-1.tex
papers/chapter-3/section-1/subsection-2.tex
papers/chapter-3/section-1/subsection-3.tex
papers/chapter-3/section-3/subsection-1.tex
papers/chapter-3/section-4/subsection-1.tex
papers/chapter-3/section-4/subsection-3.tex
papers/chapter-5/section-1/subsection-3.tex
papers/chapter-12/section-1.tex
papers/chapter-12/section-1/subsection-2.tex
papers/chapter-12/section-2/subsection-1.tex
papers/chapter-12/section-2/subsection-3.tex
papers/chapter-12/section-3.tex
papers/chapter-12/section-3/subsection-1.tex
papers/chapter-12/section-3/subsection-2.tex
papers/chapter-12/section-3/subsection-3.tex
papers/chapter-13/section-2/subsection-3.tex
papers/chapter-14/section-2/subsection-3.tex
papers/chapter-A/section-1/subsection-1.tex
papers/chapter-A/section-1/subsection-2.tex
papers/chapter-A/section-1/subsection-3.tex
papers/chapter-A/section-2/subsection-1.tex
records/20260914_055709/summary.md             (this file)
```

## Follow-up prompt

> It would be nice if `conv` in `FiniteFreeCurves/Convolution/Def.lean` is defined with `_ • _`,
> not `C _ * _`.

Done. The summand of `conv` is now
`(convWeight K n ij.1 ij.2 * p.coeff (n - ij.1) * q.coeff (n - ij.2)) • X ^ (n - k)`.
Every statement in the file is unchanged; only the definition and five proofs that unfold it were
touched:

- `coeff_conv`, `coeff_conv_of_lt`: `smul_eq_C_mul` added to the `simp only` set, so the old
  `coeff_C_mul_X_pow` step still applies.
- `conv_add_left`, `conv_add_right`: `C_add` replaced by `add_smul` (and the now-unused
  `add_mul` dropped from the right-hand lemma, flagged by the `unusedSimpArgs` linter).
- `conv_smul_left`, `conv_smul_right`: `smul_smul` in the `simp only` set, then `ring_nf` on
  the scalars; the detour through `smul_eq_C_mul`/`C_mul` is gone.
- `map_conv`: `Polynomial.map_mul` replaced by `Polynomial.map_smul`
  (`(r • p).map f = f r • p.map f`, in `Mathlib.Algebra.Polynomial.Eval.SMul`, which is *not*
  reached from the file's other imports, so it is now imported privately).

Nothing outside the file uses the unfolded definition (`Covariance.lean` and `Walsh/` go through
`coeff_conv`, `conv_eq_sum_iterate_derivative`, `map_conv`). Book: the listing in §3.1.1
(Milestone `ms:conv-def`) mirrors the new definition. `lake build`: 2899 jobs, no errors;
`make -C papers`: 0 undefined references, glyph check clean, 13 overfull boxes as before.

Note: `#min_imports` and `#lint` were run on the file while checking the change (imports are
minimal, lint passes). They are commands, not part of the mathematics, so they were removed
again; no committed module contains them (`CLAUDE.md`: search tools are not dependencies of the
mathematics).
