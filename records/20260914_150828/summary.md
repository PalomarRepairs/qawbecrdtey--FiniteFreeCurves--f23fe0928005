# Session 20260914_150828 — Fujie's atom theorem, proved

## Prompt

> Now let's work on Fujie's atom theorem, taking the route you have suggested. Let's omit or
> postpone the easy case.

(The conversation had been `/clear`ed just before; "the route you have suggested" refers to the
book's provisional proof-strategy section, ch. 13 §3, which was written before Fujie's paper had
been read. The first thing this session did was read the paper.)

## Outcome

**Fujie's atom theorem, part (ii), is proved.** `FiniteFree.exists_atom_of_two_le_rootMultiplicity_conv`
in `Fujie/Statement.lean`, no `sorry`, `lake build` clean (2913 jobs, no warnings). Part (i),
`FiniteFree.rootMultiplicity_conv_add`, is proved in the main library
(`FiniteFreeCurves/Convolution/Multiplicity.lean`). `Fujie/Easy.lean` postponed by the user's
decision, as `Walsh/Easy.lean` was. Two assumptions down, one (Helton–Vinnikov) to go.

## Reading the source

The book said the source had not been read. The paper is Katsunori Fujie, *Regularity and
convergence properties of finite free convolutions*, Int. J. Math. 37(2), 2026 = **arXiv
2505.15575**. A `web-fetch` subagent retrieved it (the arXiv HTML page and the PDF) and
reported: part (i) is Prop. 3.6, part (ii) is Prop. 3.8, whose proof is Appendix A. Caveat from
the subagent: only the first ~39k characters of the page came back verbatim; Sections 2.3 onward,
including Appendix A, were summarized by four independent extraction passes that agreed with
each other. The PDF was saved under the session's `tool-results/` directory but not read directly.

Fujie's proof of (ii), as reported:

- **Reductions.** Shift the repeated root to 0; differentiate (∂ commutes with ⊞ up to a
  constant) until the multiplicity is exactly 2.
- **Facts F1/F2 (continuity of roots).** A polynomial with simple real roots stays real-rooted
  under a small constant perturbation; one with a double root does not, for one sign of the
  constant.
- **Lemma A.1.** `p = ∏(X − α_i)` with distinct roots and its cofactors `p/(X − α_j)` form a basis
  of the polynomials of degree ≤ d.
- **Case 1** (p simple): `(p + ε) ⊞ q = p ⊞ q + ε` contradicts F2.
- **Case 2** (repeated root α with cofactor `U_α = p_α ⊞ q`): 2a `U_α(0) ≠ 0` contradicts F2;
  2b `U_α(0) = U_α'(0) = 0`: perturb α alone, multiplicity of α drops, iterate;
  2c `U_α(0) = 0 ≠ U_α'(0)`: pair α with another such root β and perturb both, solving for one
  perturbation as a rational function of the other so that the double root at 0 survives.
- **Case 3** (unique repeated root α, all other cofactors doubly vanishing): Lemma A.1 shows
  `(X − α)^d` and `r = (X − 1 − α)^{k}(X − α)^{d − k}` lie in the span, `q(X − α)` has a double
  root at 0, and part (i) applied to `r` gives the contradiction unless the atom exists.

Tools he does **not** use: the matrix model, Cauchy transforms, subordination, cumulants,
interlacing.

## The route actually formalized

Fujie's skeleton, with three changes.

1. **Laguerre's inequality replaces F1/F2.** For real-rooted `F`, `F(x) F''(x) ≤ F'(x)²` for
   all real `x` (`Fujie.laguerre`; induction on the root multiset through
   `F'² − F F'' = G² + (x − ρ)²(G'² − G G'')` for `F = (X − ρ) G`). Consequence, the **pencil
   lemma** `Fujie.eval_eq_zero_of_pencil`: if `F + t G` is real-rooted for every real `t` and `c`
   is a root of `F` of multiplicity exactly two, then `G(c) = 0` (take `t = δ G(c) F''(c)`, δ
   small). Applied with `F = p ⊞ q`, `G = p_γ ⊞ q` and Walsh's theorem for the real-rootedness of
   `((X − γ + t) p_γ) ⊞ q`, this gives `Φ(p_γ) := (p_γ ⊞ q)(c) = 0` for every root γ of `p`
   (`evalConv_cofactor_eq_zero`). This is Fujie's Cases 1 and 2a at once, with no limits.
2. **The two-root perturbation is made linear.** With `A = Ψ(p_α)`, `B = Ψ(p_β)` (where
   `Ψ(P) = (P ⊞ q)'(c) = (P' ⊞ q)(c)`), the direction `h = B p_α − A p_β` is in `ker Φ ∩ ker Ψ`,
   so `p − t h = R · Q_t` keeps the double root for every `t`; `Q_t` is a monic quadratic whose
   discriminant `(α−β)² + 2t(α−β)(A+B) + t²(B−A)²` is positive for small `t > 0`, and
   `Q_t(γ) = 0` is linear in `t` for each root γ of `R`. So a `t` in a small interval avoiding a
   finite set works (`Set.Ioo_infinite`, `Set.Infinite.exists_notMem_finset`), and the two roots
   of `Q_t` are written out with `Real.sqrt` to factor it. Fujie's rational-function choice would
   have needed injectivity of a Möbius map to make "finitely many bad parameters" formal.
3. **Part (i) proved directly**, not via Theorem 6.1: after translation (`taylor_conv_taylor`)
   multiplicities at 0 are trailing degrees, and the coefficient formula gives the trailing
   coefficient of `p ⊞ q` as a single term (`coeff_conv_add_sub`). This is Fujie's own proof of
   Prop. 3.6 and is what Case 3 needs, so it went to the main library first.

The induction structure: outer induction on `n` (`Fujie.exists_atom`, producing the *inequality*
`n + r ≤ m + k`; part (i) upgrades it to equality in `Statement.lean`); multiplicity ≥ 3 by the
derivative formula (`Fujie/Derivative.lean`); multiplicity exactly 2 by strong induction on the
excess `n − #distinct roots of p` (`exists_atom_of_two_le_of_three`), with cases

- excess 0 → `False` (span lemma with `g = 1`, then `Φ((X − a)^n) = q(c − a) ≠ 0` for some `a`);
- a repeated *good* root (`Ψ(p_α) = 0`) → `descent_one`;
- all repeated roots bad and a second bad root → `descent_two`;
- otherwise the worst case `exists_atom_of_unique_bad` (Fujie's Case 3; uses part (i) twice).

The transfer of the atom from the perturbed `p' = Q · P` back to `p = R · P`
(`exists_atom_of_factor`) needs only: roots of `Q` simple and not roots of `P`. The excess
strictly increases in both descents because the perturbed root α stays a root of the cofactor.

Fujie's Lemma A.1 became `map_mul_eq_zero_of_natDegree_le` (`Fujie/Span.lean`): a linear map
killing `g · nodal s` and every `g · nodal (s.erase γ)` kills `g · h` for `deg h ≤ #s`, by
`Lagrange.eq_interpolate` after subtracting a multiple of the nodal polynomial.

## Files

New, main library (`FiniteFreeCurves/Convolution/`), all field-generic (`[Field K] [CharZero K]`):

- `Derivative.lean` (71 lines): `derivative_conv : ∂p ⊞[n] ∂q = (n+1) • ∂(p ⊞[n+1] q)` for
  `deg p ≤ n + 1` (no hypothesis on `q`), `derivative_conv_left : ∂(p ⊞[n] q) = ∂p ⊞[n] q`.
  Both from the operator form `conv_eq_sum_iterate_derivative`.
- `Covariance.lean` (+40 lines): `Polynomial.derivative_taylor`, `iterate_derivative_taylor`,
  `taylor_conv`, `conv_taylor`, `taylor_conv_taylor` (paper eq. (22)). Docstring updated.
- `Multiplicity.lean` (122 lines): `coeff_conv_eq_zero_of_lt`, `coeff_conv_add_sub`,
  `convWeight_ne_zero`, `coeff_conv_natTrailingDegree_add`, `natTrailingDegree_conv`,
  `Polynomial.rootMultiplicity_taylor`, `rootMultiplicity_conv_add` (Fujie (i)).

New subproject `Fujie/` (1016 lines), namespace `Fujie` except the final statement:

| file | lines | content |
|---|---|---|
| `Laguerre.lean` | 91 | `laguerre_smul_prod`, `laguerre`, `eval_eq_zero_of_pencil` |
| `Span.lean` | 137 | span lemma, `roots_eq_replicate_add_erase`, `natDegree_eq_rootMultiplicity_add_card`, `eq_smul_pow_mul_nodal`, `eq_X_sub_C_mul_of_mem_erase`, `card_roots_toFinset_eq_natDegree`, `Polynomial.rootMultiplicity_le_natDegree` |
| `Pencil.lean` | 156 | `evalConv` (Φ), `evalConvPair` ((Φ,Ψ)), `conv_ne_zero`, `two_le_rootMultiplicity_iff_evalConvPair`, `eval_derivative_derivative_ne_zero`, `evalConv_cofactor_eq_zero`, `exists_atom_of_factor` |
| `Descent.lean` | 217 | `descent_one`, `descent_two` |
| `DoubleRoot.lean` | 271 | nonzero-ness helpers, cofactor-root helpers, `false_of_forall_rootMultiplicity_le_one`, `exists_atom_of_unique_bad`, `exists_atom_of_two_le_of_three` |
| `Derivative.lean` | 60 | `exists_atom_of_three_le` |
| `Statement.lean` | 84 | `Fujie.exists_atom`, `FiniteFree.exists_atom_of_two_le_rootMultiplicity_conv` |

Wiring: `lakefile.toml` gained `[[lean_lib]] name = "Fujie"` and `"Fujie"` in `defaultTargets`;
`Fujie.lean` imports the seven modules; `FiniteFreeCurves.lean` imports the two new
`Convolution/` modules. `Fujie/Pencil.lean` imports `Walsh.Statement` — the first import between
subprojects (recorded in CLAUDE.md and book §1.2.4).

**Statement change**, recorded here and in the book (§13.2.1): the interface lost `hpm : p.Monic`
and `hqm : q.Monic`, exactly as Walsh's did. No consumer existed to update
(`Convolution/Atoms.lean` is still unwritten; the grep invariant of §13.2.2 holds trivially).

## Verification

- `lake build`: 2913 jobs, success, no warnings. `grep -rn sorry` over all three libraries and
  the roots: 0.
- Tactic census (`FiniteFreeCurves/`, `Walsh/`, `Fujie/`): `omega` 0, `grind` 0, `decide` 0,
  `lia` 85 (was 47). No trailing whitespace, no line over 100 characters.
- Book: `make` → `check-listings: 173 files, every listing character is covered`;
  `check-glyphs: every character reached the PDF`; 0 undefined references; 13 overfull boxes
  (same count as before; not compared individually); 128 pages (was 123). Pages 15 (Figure 1.1),
  103 (§13.2.1) and 107 (§13.3.2) rendered with `gs` and inspected.

## Open `sorry`s

None in any Lean file. Helton–Vinnikov is still unwritten (empty directory, undeclared).

## Book changes

- ch. 13 rewritten around the proof: §13.1 intro; §13.1.1 (arXiv id); §13.1.3 (part (i) proved
  directly, new box `ms:conv-multiplicity`); §13.2.1 assumption box → blue milestone
  `ms:fujie-thm` with `\statusdone`, leannote on the dropped `Monic` and on the Walsh import;
  §13.2.2 (consumer not yet written); §13.2.3 (discharged; easy cases postponed, box kept
  planned); §13.3 intro, §13.3.1 (derivative step as formalized), §13.3.2 new "The double-root
  case" (label `ssec:fujie-doubleroot`; replaces the provisional "counting route"), §13.3.3 "The
  files" with six `\statusdone` boxes (`ms:fujie-laguerre`, `-span`, `-pencil`, `-descent`,
  `-doubleroot`, `-derivative-step`).
- Figure 1.1: `fujie` node `ext` → `box`, new arrow `walsh → fujie`; prose and caption.
- §1.2.4 (wiring; "Walsh's and Fujie's are proved"; the subprojects-import-each-other sentence),
  §1.3.2.
- ch. 3: `ms:conv-derivative` box (file `Convolution/Derivative.lean`, `derivative_conv` done,
  frozen-operator form still planned in `Symbol.lean`); `ms:conv-covariance` box (translation
  done, dilation planned; planned name `taylor_conv` was taken by the polynomial form);
  §3.4.2 paragraph and `ms:conv-atoms` (Monic dropped, `\statusassumed` → `\statusplanned`);
  §3.4.3 table.
- `\statusassumed` → `\statusplanned` in the 14 boxes that depended on Fujie but not on
  Helton–Vinnikov: `ms:lemma33`, `lemma34`, `split`, `splitlocus`, `onerootpencil`, `thm51`,
  `thm52`, `thm53`, `lemma62`, `prop63`, `cor64`, `thm71`, `thm72`, `thm74`. Boxes depending on
  HV (ch. 6, §7.3, ch. 8 through `ms:defect-example`, §11.3.2) unchanged. Prose in §7.2.1,
  §7.2.2, §10.1 intro, §10.1.2 (Fujie (i) via Thm 6.1 is now a consistency check), §14.2.3.
- Appendix A: statement table rows, both file tables, §A.2.1 status text and table.

## Mathlib lemmas

Found and used (all at the pinned version):
`Polynomial.rootMultiplicity_eq_natTrailingDegree'` (at 0), `rootMultiplicity_eq_rootMultiplicity`
(`p.rootMultiplicity t = (p.comp (X + C t)).rootMultiplicity 0`), `natTrailingDegree_le_of_ne_zero`,
`le_natTrailingDegree`, `coeff_eq_zero_of_lt_natTrailingDegree`, `trailingCoeff_nonzero_iff_nonzero`,
`taylor_apply`, `taylor_taylor`, `taylor_eq_zero`, `natDegree_taylor`, `derivative_comp`,
`one_lt_rootMultiplicity_iff_isRoot`, `lt_rootMultiplicity_iff_isRoot_iterate_derivative`,
`derivative_rootMultiplicity_of_root`, `rootMultiplicity_mul`, `rootMultiplicity_C`,
`rootMultiplicity_X_sub_C`, `rootMultiplicity_X_sub_C_self`, `rootMultiplicity_X_sub_C_pow`,
`rootMultiplicity_eq_zero(_iff)`, `rootMultiplicity_pos`, `pow_rootMultiplicity_dvd`,
`natDegree_le_of_dvd`, `natDegree_derivative` (unconditional; `degree_derivative_eq` is
deprecated), `dvd_iff_isRoot`, `root_X_sub_C`, `IsRoot.eq_zero`, `splits_X_sub_C_mul_iff`,
`C_leadingCoeff_mul_prod_multiset_X_sub_C`, `Monic.natDegree_mul'`, `Monic.natDegree_pow`,
`Polynomial.leval`, `LinearMap.prod`/`flip`, `Lagrange.interpolate_apply`, `Lagrange.eq_interpolate`,
`Lagrange.basis_eq_prod_sub_inv_mul_nodal_div`, `Lagrange.nodal_erase_eq_nodal_div`,
`Lagrange.nodal_eq_mul_nodal_erase`, `Lagrange.nodal_monic`, `Lagrange.natDegree_nodal`,
`Multiset.count_replicate`, `count_eq_one_of_mem`, `count_eq_zero_of_notMem`,
`toFinset_card_of_nodup`, `toFinset_card_le`, `toFinset_add`, `toFinset_singleton`,
`Finset.insert_eq`, `insert_eq_of_mem`, `card_insert_of_notMem`, `card_insert_le`,
`erase_eq_of_notMem`, `Set.infinite_univ`, `Set.Infinite.exists_notMem_finset`, `Set.Ioo_infinite`,
`Real.sqrt_pos`, `Real.mul_self_sqrt` (in `Mathlib.Analysis.Real.Sqrt`), `neg_abs_le`.

Confirmed absent: `rootMultiplicity_le_natDegree` (proved in `Fujie/Span.lean` from
`pow_rootMultiplicity_dvd`), `derivative_taylor` (proved in `Covariance.lean`),
`rootMultiplicity_taylor` (proved in `Multiplicity.lean`), a Laguerre inequality, `root_mul`
under that name (used `eval_mul` + `mul_eq_zero` instead).

## Dead ends and pitfalls (all resolved)

- `(by lia)` after a `_` that is only determined by a *later* `rw` (`have := hspan _ (by ...)`):
  the goal has metavariables and `lia` fails with `⊢ False` and nonsense facts. Give the term.
- After `set k := q.rootMultiplicity (c - α) with hk`, a lemma whose statement contains a fresh
  `q.rootMultiplicity (c - α)` gives `lia` an atom different from `k`; `rw [← hk]` first, or
  prove `k ≤ n` separately and use `Nat.sub_add_cancel`.
- `classical` inside `exists_atom_of_two_le_of_three` made `Multiset.toFinset_card_le` fail to
  unify with the statement's `toFinset` (different `DecidableEq ℝ` instance). Removing `classical`
  (ℝ has its own instance) fixed it. The other proofs kept `classical` harmlessly because the
  instance never met the statement's.
- `push_neg` is deprecated at this version (warning suggests `push Not`); converted.
- `rw [Finset.card_insert_of_notMem, ...]` picked the wrong `insert` (the LHS one); named the
  arguments `(a := r₁) (s := ...)`. The `?_` side goals come in reverse of the order I expected.
- `show` that changes the goal is a lint warning; use `change`.
- `LinearMap.prod_apply` rewrote to `Function.prod`; `Prod.ext (show ... by ...) rfl` was cleaner
  than any rewrite chain.
- `Finset.mem_val` is an `=`, not an `Iff`; membership in `s.val` is defeq to membership in `s`.
- `Multiset.toFinset_card_le` and `Set.Ioo_infinite` take their main argument implicitly; the
  former needed `(m := ...)`.

## Process notes

- Order of work: read the paper (subagent) → fix the route → main-library modules
  (`Derivative`, `Covariance` additions, `Multiplicity`) → `Fujie/` bottom-up, each file
  typechecked with `lake env lean` before the next (a stale `.olean` of an edited import gives
  "unknown identifier": `lake build` the import first) → full `lake build` → book → CLAUDE.md →
  this record.
- The tree at the start of the session had the previous two sessions' work already committed by
  the user (`16638b8`); this session's changes are uncommitted, per CLAUDE.md.
- Files changed: `lakefile.toml`, `FiniteFreeCurves.lean`, `FiniteFreeCurves/Convolution/Covariance.lean`,
  new `FiniteFreeCurves/Convolution/{Derivative,Multiplicity}.lean`, new `Fujie.lean`, new
  `Fujie/*.lean` (7 files), `CLAUDE.md`, 38 files under `papers/`, this record.

## Follow-up prompt: scalar multiples as `•`

> It would be nice if `laguerre_C_mul_prod` defined in `Fujie/Laguerre.lean` used `a •` instead
> of `C a *`. It should be good to also apply to other theorems and definitions.

Every *statement* that multiplied a polynomial by a constant as `C a * p` now says `a • p`
(the `C a * p` form is `smul_eq_C_mul` away and is what Mathlib's
`C_leadingCoeff_mul_prod_multiset_X_sub_C` produces, so it appears inside proofs where that
lemma is used, but no longer in a statement of this project):

| declaration | file | change |
|---|---|---|
| `laguerre_C_mul_prod` → `laguerre_smul_prod` | `Fujie/Laguerre.lean` | `a • ∏ (X - C ρ)` |
| `eval_eq_zero_of_pencil` | `Fujie/Laguerre.lean` | pencil `F + t • G` |
| `eq_C_mul_pow_mul_nodal` → `eq_smul_pow_mul_nodal` | `Fujie/Span.lean` | `p = lc • ((X - C α)^m * nodal …)` |
| `eq_X_sub_C_mul_of_mem_erase` | `Fujie/Span.lean` | cofactor `lc • (…)` |
| `derivative_conv` | `Convolution/Derivative.lean` | `((n : K) + 1) • ∂(p ⊞[n+1] q)` |

Internal `set`s followed (`Qt` in `Fujie/Descent.lean`, `hpencil` in `Fujie/Pencil.lean`).
Consumers adjusted with `smul_eq_C_mul` / `conv_smul_left` (`Fujie/Pencil.lean`,
`Fujie/DoubleRoot.lean`, `Fujie/Derivative.lean`). Book listings updated in the same session
(`ms:fujie-laguerre`, `ms:fujie-span`, `ms:conv-derivative`). `lake build` clean (2913 jobs,
no warnings, no `sorry`; census lia 85 / omega 0 / grind 0). No Mathlib `rootMultiplicity_smul`
at this version; `rootMultiplicity_mul` + `rootMultiplicity_C` after `smul_eq_C_mul` instead.

Second pass (the user still found `C a *` inside proofs, e.g. `Fujie/DoubleRoot.lean:147`):

| site | change |
|---|---|
| `C_leadingCoeff_mul_rootPoly_sortedRoots` → `leadingCoeff_smul_rootPoly_sortedRoots` (`Polynomial/RootVector.lean`) | `p.leadingCoeff • rootPoly (sortedRoots n p) = p` |
| `C_mul_conv`, `conv_C_mul` (`Convolution/Def.lean`) | **removed**; `conv_smul_left/right` are the only homogeneity lemmas |
| `Walsh/Statement.lean` (`RealRooted.conv`) | `conv_smul_left, conv_smul_right, smul_smul, smul_eq_C_mul` before `Splits.C` |
| `Fujie/DoubleRoot.lean`, both span-lemma calls | `g := 1` resp. `g := (X - C α)^m` instead of `C lc * …`; the leading coefficient is cancelled with `map_smul, smul_eq_zero` |
| `Fujie/Span.lean` (`set r`) | `h - h.coeff s.card • nodal`; `coeff_smul`, `mul_smul_comm` |
| `Fujie/Descent.lean` (quadratic expansion) | `X ^ 2 - (r₁ + r₂) • X + C (r₁ * r₂)` |

Book: `ms:conv-algebra` listing loses the two removed lemmas; `ms:sortedroots` listing and the
three prose mentions (§2.2.2, §12.2.1, §12.3.3) use the new name. Remaining `C … *` in the
project: `X - C ρ` linear factors, `C (r₁ * r₂)` constant terms, and `C (r.eval i) * (C w * …)`
in `Fujie/Span.lean`, which is the shape `Lagrange.interpolate_apply` /
`Lagrange.basis_eq_prod_sub_inv_mul_nodal_div` produce; those are Mathlib's, not ours.
`lake build` clean again after the pass.
