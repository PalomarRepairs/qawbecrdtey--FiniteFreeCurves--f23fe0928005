# Session 20260915_053916 — Chapter 3 (finite free convolution) completed

## Prompt

> Now let's work on Chapter 3, taking the route you have suggested.

(The conversation had been `/clear`ed just before, so "the route you have suggested" could only
be recovered from the book: chapter 3's own proof-strategy remarks — the differential symbol for
associativity, the operator form for the covariance statements, and the coefficient computation
for the additivity of mean and variance. Those routes were followed. For the permutation formula
the book's route (elementary symmetric polynomials, a double counting over permutations and
subsets) was *not* followed; see "Dead ends and decisions".)

## Outcome

**Every milestone of the book's chapter 3 is done.** `lake build` clean (2917 jobs, no warnings,
no `sorry`; arithmetic census: lia 128 / omega 0 / grind 0). Four new modules under
`FiniteFreeCurves/Convolution/`, additions to four existing ones, the root module extended,
the book updated (chapters 2, 3, 12, 13, appendix), CLAUDE.md updated. The main library now
covers the book's chapters 2 and 3 completely; the next chapter is 4 (`Score/`).

| milestone (book label) | file | declarations |
|---|---|---|
| `ms:conv-algebra` (addition) | `Convolution/Def.lean` | `conv_sub_left`, `conv_sub_right`, `sum_conv`, `conv_sum` |
| `ms:conv-derivative` (completed) | `Convolution/Derivative.lean` | `normDeriv`, `coeff_normDeriv`, `conv_succ` (paper eq. (65)), `Polynomial.iterate_derivative_X_mul_succ`, `coeff_sub_X_mul_normDeriv`, `X_mul_conv`, `normDeriv_conv` |
| `ms:conv-symbol` | **new** `Convolution/Symbol.lean` | `symbol`, `coeff_symbol_of_le/of_lt`, `symbol_injOn`, `coeff_mul_eq_of_coeff_eq`, `coeff_symbol_conv`, `conv_assoc`, `frozen`, `frozen_eq_sum_coeff_symbol`, `frozen_apply`, `frozen_X_pow`, `derivative_frozen`, `frozen_succ_apply` |
| `ms:perm` | **new** `Convolution/Permutation.lean` | `permAvg`, `X_sub_C_mul_conv_rootPoly`, `permAvg_eq_conv` (paper Lemma 2.1) |
| `ms:conv-covariance` (completed) | `Convolution/Covariance.lean` | `scaleRoots_conv`, `monic_rootPoly_conv`, `natDegree_rootPoly_conv`, `rootPoly_smul_conv` |
| `ms:conv-additivity` | `Convolution/Covariance.lean` | `convWeight_one_one`, `coeff_conv_succ`, `coeff_conv_add_two`, `sum_sortedRoots_conv`, `sum_sq_sortedRoots_conv`, `sum_roots_conv`, `sum_sq_roots_conv`, `expect_sortedRoots_conv`, `variance_sortedRoots_conv` |
| `ms:conv-realrooted` | **new** `Convolution/RealRooted.lean` | `realRooted_rootPoly_conv`, `rootPoly_sortedRoots_conv`, `exists_rootPoly_conv` |
| `ms:conv-atoms` | **new** `Convolution/Atoms.lean` | `exists_collision_of_two_le_rootMultiplicity_conv`, `SimpleRooted.conv_of_left`, `SimpleRooted.conv_of_right` |
| `ms:rootpoly` (addition) | `Polynomial/RootVector.lean` | `derivative_rootPoly`, `rootPoly_succ`, `coeff_rootPoly_self`, `coeff_rootPoly_succ`, `two_mul_coeff_rootPoly` |
| `ms:statistics` (addition) | `Polynomial/Statistics.lean` | `variance_eq_sum_sq_div_sub_sq` |

Everything in `Convolution/` except the root statistics is over an arbitrary
`[Field K] [CharZero K]`, like `conv` itself (the book's listings said `ℝ`; changed in the book).

## The routes

**Associativity through the symbol** (book §3.1.3, as planned). `symbol n p =
∑ₖ (p.coeff (n-k) / (n)ₖ) • X^k`. `coeff_symbol_conv`: the symbol of `p ⊞[n] q` agrees with
`symbol p * symbol q` in degrees `≤ n`; the weight identity `(n)ₖ/((n)ᵢ(n)ⱼ) = (n-i)!(n-j)!/(n!(n-k)!)`
is three instances of `Nat.factorial_mul_descFactorial` ((n-k)!·(n)ₖ = n!) closed by
`field_simp` + `linear_combination`. `conv_assoc`: both triple products have the same symbol
(`coeff_mul_eq_of_coeff_eq`: a product's coefficient of degree `k` only sees the factors'
coefficients of degree `≤ k`), and `symbol_injOn` (injective on degree `≤ n`, because `(n)ₖ ≠ 0`
for `k ≤ n`, via `Nat.descFactorial_eq_zero_iff_lt`). `frozen n q : K[X] →ₗ[K] K[X]` is
`∑ (q.coeff (n-k)/(n)ₖ) • derivative ^ k` in `Module.End`; `frozen_apply` is
`conv_eq_sum_iterate_derivative` with factorials rewritten, and `frozen_X_pow` (`p = 𝒟_p(∂) Xⁿ`)
is `frozen_apply` + `X_pow_conv`.

**Paper eq. (65) and the `X`-Leibniz identity** (`Derivative.lean`). `conv_succ`:
`p ⊞[n+1] q = p ⊞[n] normDeriv (n+1) q` for `deg p ≤ n` — compare the two operator forms; the
`k = n+1` term dies (`iterate_derivative_eq_zero`). `X_mul_conv`: `(X*p) ⊞[n+1] q =
X*(p ⊞[n+1] q) + p ⊞[n] (q - X * normDeriv (n+1) q)` — from `∂^{k+1}(Xp) = X∂^{k+1}p + (k+1)∂^k p`
(`iterate_derivative_X_mul_succ`, by induction) and the coefficient computation
`coeff_sub_X_mul_normDeriv : (q - X q̂).coeff m = (n+1-m)/(n+1) · q.coeff m`.
`normDeriv_conv` is `derivative_conv` divided by `(n+1)²` and needs only `deg p ≤ n+1`.

**The permutation formula by a root-splitting recursion** (`Permutation.lean`). The key lemma
`X_sub_C_mul_conv_rootPoly`: for `deg P ≤ n`, `((X - a) P) ⊞[n+1] P_β = (n+1)⁻¹ ∑ⱼ (X - a - βⱼ) ·
(P ⊞[n] Qⱼ)` with `Qⱼ = ∏_{i≠j} (X - βᵢ)`. Proof: `(X - a)P = XP - a•P`; `X_mul_conv` and
`conv_succ`; `derivative_rootPoly` gives `q' = ∑ Qⱼ` and `Finset.mul_prod_erase` gives
`q = (X - βⱼ) Qⱼ`, hence `q - X q̂ = -(n+1)⁻¹ ∑ βⱼ Qⱼ` (proved by cancelling `(n+1)` with
`smul_right_injective`); bilinearity (`conv_sum`, `conv_smul_right`) and `ring` per term.
Then `permAvg_eq_conv` by induction on `n`: `rootPoly_succ` splits `P_α = (X - α₀) P_{α'}`,
`Equiv.sum_comp Equiv.Perm.decomposeFin.symm` + `Fintype.sum_prod_type` split the sum over
`S_{n+1}` into `j = π(0)` and `e ∈ Sₙ`, `Fin.prod_univ_succ` + `decomposeFin_symm_apply_zero/succ`
split each product, the induction hypothesis handles the inner sum with `β' = β ∘ swap 0 j ∘ succ`,
and `rootPoly β' = Qⱼ` by cancelling `X - βⱼ` (`mul_left_cancel₀ (X_sub_C_ne_zero _)`,
`rootPoly_comp_perm`). The `(n+1)!⁻¹ = (n+1)⁻¹ n!⁻¹` bookkeeping is `Nat.factorial_succ` + `mul_inv`.
Base case `n = 0`: both sides are `1` (`X_pow_conv` with `n = 0`; `simp` for the empty product
and `Fintype.card_perm`).

**Dilation covariance from the coefficient formula.** `scaleRoots_conv` for `deg p = deg q = n`:
`coeff_scaleRoots` multiplies `coeff (n-i)` by `c^i`, so each term of the coefficient formula
picks up `c^i c^j = c^k`; `natDegree_conv` is needed to know the degree of `p ⊞ q` (case split on
`p = 0`, `q = 0` first, both sides `0` then). No hypothesis on `c`.

**Additivity of mean and variance from two coefficients.** `coeff_conv_succ` (`c₁ = a₁ + b₁`)
and `coeff_conv_add_two` (`c₂ = a₂ + b₂ + (n+1)/(n+2) a₁ b₁`) from `coeff_conv` with
`Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk` and `convWeight_one_one`. Vieta for
`rootPoly`: `coeff_rootPoly_succ` (`-∑α`) and `two_mul_coeff_rootPoly` (`(∑α)² - ∑α²`), both
by induction with `rootPoly_succ`. `sum_sq_sortedRoots_conv` compares the coefficient `n` of
`rootPoly γ = rootPoly α ⊞[n+2] rootPoly β` (`γ` the sorted roots), closes with one
`linear_combination` (`hγ2 - hα2 - hβ2 - 2*h + (Sγ+Sα+Sβ)*hs`), and treats `n = 0, 1` by hand.
Statements are stated for all `n` (no `2 ≤ n`), with the real-rootedness of the output as the
only hypothesis, as the book planned.

**Consumers.** `RealRooted.lean` derives its three statements from `RealRooted.conv`.
`Atoms.lean`: `SimpleRooted.conv_of_left` via `Multiset.nodup_iff_count_le_one`,
`Polynomial.count_roots`, the collision form, `rootMultiplicity_le_natDegree`; `q ≠ 0` from the
multiplicity hypothesis (`p ⊞ 0 = 0` has multiplicity `0`). `conv_of_right` by `conv_comm`.

## Dead ends and decisions

- **Permutation formula: the book's route was rejected before writing any Lean.** The double
  counting needs (a) Vieta via `Multiset.prod_X_sub_C_coeff` and `Finset.esymm_map_val`,
  (b) that `∑_π ∏_{r∈R} β(π r)` depends only on `|R|`, i.e. the transitivity of `Sₙ` on
  `j`-subsets (available: `Fintype.equivOfCardEq` + `Equiv.extendSubtype`, but fiddly), and
  (c) a reindexing of pairs `(S, T ⊆ S)` as `(T, R)` with `T ∩ R = ∅`. The recursion route needs
  none of these and produced reusable lemmas (`conv_succ`, `X_mul_conv`,
  `X_sub_C_mul_conv_rootPoly`). The book's auxiliary `sum_perm_prod_eq` was not written; the
  book's §3.2.2 now presents the recursion proof and keeps the paper's proof as a remark.
- **Walsh's `pair` is not the permutation formula.** `Walsh/Polarization.lean` pairs a
  polynomial with `P_z` over `ℂ`; it was checked and left alone.
- **`n - 1` avoided everywhere.** The book's `frozen_apply_of_natDegree_le_pred` (with `1 ≤ n`)
  and `normDeriv_conv` (with `n - 1`) became `frozen_succ_apply`, `conv_succ`, `normDeriv_conv`
  in degree `n + 1`; likewise `coeff_conv_succ`/`coeff_conv_add_two`, `coeff_rootPoly_succ`/
  `two_mul_coeff_rootPoly`. Consumers that need the `n - 1` form should `obtain ⟨m, rfl⟩`.
- **`hr` kept.** `Covariance.lean` keeps `RealRooted (rootPoly α ⊞[n] rootPoly β)` as a
  hypothesis so it does not import `Walsh.Statement`; `RealRooted.lean` supplies it. No `hr`-free
  copies of the additivity statements were made (no duplication).
- **`Atoms.lean` uses `RealRooted.conv` directly** (as `hp.realRooted.conv hq hpn hqn`) for the
  real-rootedness half of `SimpleRooted`; a restatement for general polynomials would be a
  verbatim copy of the interface statement. The import invariant (only
  `Convolution/RealRooted.lean` imports `Walsh.Statement` from the main library) holds; the book
  (ch. 12 §2.2) now states the invariant on imports. Flagged for the user.
- **`[Nontrivial R]`** on `coeff_rootPoly_self`, `coeff_rootPoly_succ`, `two_mul_coeff_rootPoly`:
  needed for `natDegree_rootPoly`; the statements are false-by-degeneracy only in the zero ring.
- The docstring of `coeff_symbol_conv` first cited "paper eq. (109)", a number I could not
  verify; changed to "Paper Appendix A".
- Two `\deps` lines changed (`ms:perm` gains `ms:conv-derivative`; `ms:conv-covariance` loses
  `ms:perm`). Figure 1.1 groups all of chapter 3 in one node, so no arrow changed.

## Mathlib names confirmed (pinned v4.33.1)

`Equiv.Perm.decomposeFin` (+ `_symm_apply_zero`, `_symm_apply_succ`), `Fintype.sum_prod_type`,
`Equiv.sum_comp`, `Fin.prod_univ_succ`, `Fin.sum_univ_succ`, `Fin.prod_univ_two`,
`Fin.sum_univ_zero`, `Polynomial.derivative_prod` (multiset form; used via
`Finset.prod_eq_multiset_prod`, `Finset.sum_eq_multiset_sum`, `Finset.erase_val`),
`Finset.mul_prod_erase`, `Polynomial.iterate_derivative_eq_zero`, `Polynomial.coeff_derivative`,
`Polynomial.coeff_X_mul`, `coeff_X_mul_zero`, `Polynomial.coeff_scaleRoots`,
`Nat.factorial_mul_descFactorial`, `Nat.descFactorial_eq_zero_iff_lt`, `Module.End.pow_apply`,
`LinearMap.sum_apply`, `LinearMap.smul_apply`, `Multiset.nodup_iff_count_le_one`,
`Polynomial.count_roots`, `Polynomial.rootMultiplicity_le_natDegree`, `rootMultiplicity_zero`,
`Fintype.card_perm`, `Finset.sum_ite_eq` (unprimed: `a = x` form), `Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk`,
`Nat.cast_smul_eq_nsmul`, `smul_right_injective`, `Finset.sum_div` (needs
`Mathlib.Algebra.BigOperators.Field`), `div_left_inj'`.

Missing / not used: no Mathlib "normalized derivative"; no Finset-indexed `derivative_prod`
(multiset one suffices); `LinearMap.pow_apply` does not exist (it is `Module.End.pow_apply`);
`abel` is not available without `Mathlib.Tactic.Abel` (used `nsmul_eq_mul; push_cast; ring`).

## Lean pitfalls met

- `rw [Fin.sum_univ_succ]` without the function argument rewrote the sum produced by the
  induction hypothesis instead of the target sum; pass it explicitly (`Fin.sum_univ_succ α`,
  `Fin.sum_univ_succ (fun i ↦ α i ^ 2)`).
- `Finset.sum_ite_eq` vs `sum_ite_eq'`: the condition produced by `coeff_X_pow` is `k = x`,
  which is the unprimed lemma.
- After `refine smul_right_injective K[X] hn ?_` the goal is `(fun x ↦ c • x) a = (fun x ↦ c • x) b`
  and `rw` will not see `c • a`; `change` first.
- `rw [Finset.mul_sum]` fails on `X * (∑ + c)`; `mul_add` first. Three `Finset.smul_sum` in one
  `rw` list rewrote three of four sums; `simp only [Finset.smul_sum, Finset.mul_sum]` instead.
- `Finset.sum_range_succ' _ (n + 1)` leaves `n.succ` in the result; `simp only [Nat.succ_eq_add_one]`
  before `congr`.
- `linear_combination` coefficient signs: read the residual goal `ring` prints (it is
  `goal - Σ cᵢ hᵢ`) and adjust; two iterations were needed for `frozen_apply`.
- `field_simp` on `(n+2)/(n+1+1) = 1` does not close; rewrite `n + 1 + 1 = n + 2` by `ring` first.
- `push_cast` before `field_simp` when a `((n+1 : ℕ) : K)` cast and an `(n : K) + 1` both occur.
- `natDegree_X_pow_le` takes `n` explicitly.
- `simp only [Fin.sum_univ_one]` makes no progress on `Fin (0 + 1)`; use `Fin.sum_univ_succ,
  Fin.sum_univ_zero`.
- `[CharZero K]` unused-variable lint on `coeff_normDeriv`, `coeff_symbol_*`, `coeff_mul_eq_of_coeff_eq`,
  `frozen_eq_sum_coeff_symbol`, `derivative_frozen`: `omit [CharZero K] in`.

## Book

Chapter 3: §1.2 (four new algebra lemmas), §1.3 (listing over `K`, status done, leannote
extended), §2.2 rewritten (recursion proof; paper's proof as a remark), §2.3 (listing, deps,
status, leannote on `decomposeFin`), §3.1 (listing, deps, status, `c = 0` paragraph), §3.2
(prose, listing with `𝔼`, deps, status, leannote), §3.3 (listing, deps, status), §4.1 (listing,
deps, status, prose on the second consumer), §4.2 (status). Chapter 2: `ms:rootpoly` and
`ms:statistics` boxes gained the new declarations and a status addendum. Chapter 12 §2.2 and
chapter 13 §2.2–2.3: the consumer files exist. Appendix A.1.2 (stage 1 needs no assumption),
A.1.3 (file table), A.2.1 (status). `make` succeeds; `check-listings` and `check-glyphs` pass;
one undefined reference (`ssec:poly-statistics`, my invention) fixed to `ssec:poly-variance`.

## CLAUDE.md

Consumer files marked done; status line for chapters 2–3 and the non-obvious routes of this
session; lia census (128); this session's Mathlib pitfalls added to the pitfalls paragraph.

## Files changed (uncommitted, per CLAUDE.md)

`FiniteFreeCurves.lean`; `FiniteFreeCurves/Convolution/{Def,Derivative,Covariance}.lean`
(edited); `FiniteFreeCurves/Convolution/{Symbol,Permutation,RealRooted,Atoms}.lean` (new);
`FiniteFreeCurves/Polynomial/{RootVector,Statistics}.lean` (edited); `CLAUDE.md`; 14 files under
`papers/`; this record. No open `sorry`.
