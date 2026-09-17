# Session 20260915_145524 — code review of chapter 3, then generality

## Prompts

> `/code-review xhigh --fix`

> If there are some findings which you think it can be generalized, for example `m + k = n + r`
> instead of `n + 2 ≤ m + k` or `[Field K]` instead of `\bbR`, then please generalize them.

> Please drop the restatement and use the atom theorem directly.

No new mathematics. The session reviews the working tree left by `records/20260915_053916`
(book chapter 3 / `Convolution/`, uncommitted), applies the mechanical fixes, and then — on the
second prompt — strengthens and generalizes the statements the review had flagged but left alone
as "author decisions".

## Outcome

`lake build` clean (2917 jobs, no warnings, no `sorry`; arithmetic census: lia 127 / omega 0 /
grind 0 — one `lia` disappeared with `exists_collision_of_two_le_rootMultiplicity_conv`). `make`
in `papers/` rebuilds `main.pdf` with `check-listings` and `check-glyphs` passing and no
undefined references. No new files and no new declarations; one declaration removed; no commits.

## Part 1 — the review (15 findings, 6 applied)

Applied:

| file | change |
|---|---|
| `Polynomial/RootVector.lean` | `derivative_rootPoly` is `simp [rootPoly, derivative_prod_finset]`; the 5-line detour through the multiset `derivative_prod` and `Finset.erase_val` is gone |
| `Polynomial/RootVector.lean` | `coeff_rootPoly_succ` is one `simpa` from `prod_X_sub_C_coeff_card_pred`; the 7-line induction is gone |
| `Convolution/Derivative.lean` | `Polynomial.iterate_derivative_X_mul_succ` is one `rw` from `Polynomial.iterate_derivative_mul_X` (commute the factors, shift the index so no truncated subtraction appears); the 9-line induction is gone |
| `Convolution/Derivative.lean` | module docstring cited book §3.3.2 (means and variances) for the derivative formula; it is §3.3.3 |
| `Convolution/Permutation.lean` | unused `import Mathlib.Tactic.FieldSimp`; unused `with hQ` on a `set` |
| `Convolution/Covariance.lean` | unused `with hγdef` on a `set` |
| `CLAUDE.md` | two lines added by the previous session ran to 134 and 141 columns; rewrapped to 100 |

Book edits mirroring those: `chapter-3/section-2/subsection-3.tex` (`derivative_prod` →
`derivative_prod_finset`), `chapter-3/section-3/subsection-3.tex` (the `X`-Leibniz identity is
credited to Mathlib).

Findings reported and **not** applied, because each is a naming or API decision rather than a
defect: `symbol_injOn` is not a `Set.InjOn` (it is an `eq_of_…_eq` implication under degree
bounds); `frozen_eq_sum_coeff_symbol` and `convWeight_one_one` take an explicit `(n : ℕ)` that
shadows their section's implicit `{n}`; `conv_sub_right` and `sum_conv` are declared but never
consumed (only their mirrors `conv_sub_left`, `conv_sum` are); `derivative_frozen` and
`derivative_conv_left` repeat the same two-line `rw`; `Convolution/RealRooted.lean` exports no
`hr`-discharged forms of the six real-rootedness-carrying theorems of `Covariance.lean`, so
consumers in `Score/` will have to write `realRooted_rootPoly_conv` at each use (the module
docstring of `Covariance.lean` promises otherwise); and the root-splitting lemma in
`chapter-3/section-2/subsection-2.tex` is written 1-based while the proof of Lemma 2.1 below it
is 0-based, as is the Lean.

## Part 2 — generality (the second prompt)

Three statements were weaker or less general than what their proofs give.

**`exists_collision_of_two_le_rootMultiplicity_conv` is gone; the atom theorem is used
directly.** The restatement used to weaken Fujie's theorem to `n + 2 ≤ m + k`, which is all
`SimpleRooted.conv_of_left` needs. Since `Convolution/Atoms.lean` is by the layout rule the only
file of the main library that may import `Fujie/Statement.lean`, the exact count was unreachable
downstream, while the book's `cor:fujie-simple` and the consumers planned in chapters 9 and 10
(strict contraction, the convolution at a collision) state and need the equality
`m + k = n + r`.

Strengthening it to that equality (the second prompt) made it a word-for-word copy of
`exists_atom_of_two_le_rootMultiplicity_conv`, at which point the restatement earns nothing, so
on the third prompt it was removed. `SimpleRooted.conv_of_left` now calls the atom theorem and
recovers its bound by `lia` from `m + k = n + r` and `¬ (r ≤ 1)`. Modules downstream of
`Convolution/Atoms.lean` see the atom theorem through its `public import` and apply it directly.

This is the situation CLAUDE.md already recorded for Walsh's `RealRooted.conv`, which
`Atoms.lean` likewise applies rather than restates, and it makes the two consumer files behave
the same way. The invariant that survives is the one on imports, and it is now the only one:
`grep -rn "import Fujie" FiniteFreeCurves/` returns `Convolution/Atoms.lean:4` and nothing else
(the old check, a grep for the *name* of the atom theorem outside `Fujie/` and `Atoms.lean`, no
longer applies, since downstream modules will now name it; the book's §"Consumers" in the Fujie
chapter has been changed accordingly).

**`Polynomial/Affine.lean`: the three `P_α` lemmas move from `ℝ` to a commutative ring.**
`rootPoly` itself has been general since `records/20260914_055709`; only these lemmas were still
over `ℝ`. `taylor_rootPoly` needs `[CommRing R]` and nothing else (`taylor_apply`, `prod_comp`,
`C_sub`, `ring`). `scaleRoots_prod_X_sub_C` and `scaleRoots_rootPoly` need
`[CommRing R] [NoZeroDivisors R]`, which is exactly the hypothesis of Mathlib's
`mul_scaleRoots_of_noZeroDivisors`; they are in a `section CommRing` with the `NoZeroDivisors`
instance introduced by a second `variable` line partway down, so the proofs did not change at
all. The statements about the mean and the variance stay over `ℝ`, where `variance` is defined.

**`rootPoly_smul_conv` moves from `ℝ` to the section's `[Field K] [CharZero K]`.** It was the
only `ℝ`-bound declaration in `Convolution/Covariance.lean` outside the deliberate `section Real`,
and the only thing that bound it was `scaleRoots_rootPoly`. With that generalized the statement
goes through unchanged, and the whole of `Convolution/` outside `Atoms.lean`, `RealRooted.lean`
and the root-statistics section of `Covariance.lean` is now over an arbitrary field.

**`coeff_rootPoly_succ` and `two_mul_coeff_rootPoly` lose `[Nontrivial R]`.** Mathlib's
`prod_X_sub_C_coeff_card_pred` sits in the `CommRing` section of
`Mathlib/Algebra/Polynomial/BigOperators.lean` *above* that file's `variable [Nontrivial R]`
line, so it holds in the zero ring too; the hypothesis was inherited from the induction the
review replaced. `natDegree_rootPoly` and `coeff_rootPoly_self` keep it — the first is false
without it (in the zero ring every polynomial has degree `0`), and the second is about the
coefficient in degree `natDegree`.

## Mathlib names confirmed at the pinned version

* `Polynomial.derivative_prod_finset : derivative (∏ b ∈ s, f b) = ∑ a ∈ s, (∏ b ∈ s.erase a, f b) * derivative (f a)` — the Finset form; the previous session used the multiset `derivative_prod` and rebuilt the Finset statement by hand.
* `Polynomial.prod_X_sub_C_coeff_card_pred (s : Finset ι) (f : ι → R) (hs : 0 < #s) : (∏ i ∈ s, (X - C (f i))).coeff (#s - 1) = -∑ i ∈ s, f i` — `[CommRing R]` only. Neighbours: `multiset_prod_X_sub_C_coeff_card_pred`, `prod_X_sub_C_nextCoeff`, `multiset_prod_X_sub_C_nextCoeff`.
* `Polynomial.iterate_derivative_mul_X : derivative^[n] (p * X) = derivative^[n] p * X + n • derivative^[n-1] p`.
* `Polynomial.mul_scaleRoots_of_noZeroDivisors` wants `[CommSemiring R] [NoZeroDivisors R]`; `Polynomial.X_sub_C_scaleRoots` wants `[Ring R]`. Together they bound `scaleRoots_prod_X_sub_C` at `[CommRing R] [NoZeroDivisors R]`.

All four were searched for by the previous session and not found; they are listed here rather
than in `records/20260915_053916`, which is left as written.

## Book and CLAUDE.md

* `chapter-2/section-2/subsection-1.tex` — the two Vieta listings lose `[Nontrivial R]`; the
  leannote on hypotheses says why they need neither.
* `chapter-2/section-3/subsection-1.tex` — `ms:affine` listing is now the `CommRing` section as
  it stands in the file, `variable` lines included; the status line records the generalization
  and points at `rootPoly_smul_conv`.
* `chapter-3/section-2/subsection-3.tex`, `chapter-3/section-3/subsection-3.tex` — the two
  Mathlib attributions from part 1.
* `chapter-3/section-3/subsection-1.tex` — `rootPoly_smul_conv` over `K`; status line says why
  it can be.
* `chapter-3/section-4/subsection-2.tex` — `ms:conv-atoms` lists two declarations, not three;
  the prose above it and the status line record what happened to the third and why.
* `chapter-13/section-2/subsection-2.tex` (§"Consumers" of the Fujie chapter) — restated around
  the import invariant rather than the name of the atom theorem.
* `CLAUDE.md` — the consumer-file bullet lists only `SimpleRooted.conv_of_left/right` for Fujie
  and states the no-verbatim-restatement rule for both subprojects; the `lia` census is 127 as
  of this record.

## Open `sorry`s

None, in either the main library or the two finished subprojects. `HeltonVinnikov/` is still
empty and undeclared in `lakefile.toml`, as before.
