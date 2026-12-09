# Pitfalls 1: `Polynomial/`, `Convolution/`, `Score/`, `Curve/` basics, Walsh, Fujie

Sources: records/20260912_082729–20260917_160239.

**Polynomials and finsets**
- `Polynomial R` is `abbrev AddMonoidAlgebra R ℕ` (v4.36.0); `p.coeff : ℕ →₀ R` is the field
  `AddMonoidAlgebra.coeff`, so `Polynomial.coeff` is no constant (`fun q : K[X] ↦ q.coeff n`).
  **`coeff_monomial` was reused** for `(monomial n r).coeff = Finsupp.single n r`; the pointwise
  `if n = m` lemma is `coeff_monomial_apply`. `coeff_smul` → `AddMonoidAlgebra.coeff_smul_apply`;
  neither it nor `finsetSum_coeff` is `@[simp]`, but plain `simp` gets there through the
  unapplied `AddMonoidAlgebra.coeff_smul`/`coeff_sum` (so `simp [them]` warns "unused"; `simp
  only`/`rw` must name them). `Polynomial.ext`/`ext_iff` are deprecated: write `ext n`, as a
  term `by ext n` (`AddMonoidAlgebra.ext <| Finsupp.ext …` exposes the representation); it also
  descends into coefficients that have an `@[ext]` lemma (`ℝ⸨X⸩`: write `ext n : 2`).
  `toFinsupp`/`ofFinsupp` are `id`.
- Root `Finset.antidiagonal` is `Set.IsPWO`'s: write `Finset.HasAntidiagonal.antidiagonal k`;
  `Finset.Nat.sum_antidiagonal_swap`, `Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk`.
- Infix `⊞[n]` needs precedences (`p:71 " ⊞[" n "] " q:71`) or it swallows a `=`.
- `Polynomial.Splits` is unary. No `Nat.succ_mul_choose_eq` (`Nat.choose_succ_right_eq`,
  `Nat.choose_mul_succ_eq`). `finset_sum_coeff`/`eval_finset_sum` → `finsetSum_coeff`/
  `eval_finsetSum`. `natDegree_derivative` needs `[HasUniqueDiv R]`; `natDegree_pow` needs
  `[NoZeroDivisors R]` (`natDegree_pow_le` does not).
- `classical` with `Multiset.toFinset` on `ℝ` in the statement: `DecidableEq` clash (drop it).

**Calculus**
- `convert … using 1` on a `Pi`/product-valued `HasDerivAt` leaves an instance goal:
  `HasDerivAt.congr_deriv` + `funext`.
- `HasFDerivAt.comp`/`comp_hasDerivAt_of_eq` time out unless the composite is written
  `(fun w ↦ …) ∘ fun σ ↦ …`. `HasDerivAt.comp` needs `…Calculus.Deriv.Comp` imported (else
  `HasFDerivAtFilter.comp`); `hasDerivAt_pi` needs `…Deriv.Prod`.
- `HasDerivAt.sum` gives a sum of *functions* (`Finset.sum_fn`). `ContDiffAt.differentiableAt`/
  `hasStrictFDerivAt` take `n ≠ 0`; `contDiff_apply 𝕜 F' i` takes a family (`fun _ ↦ ℝ`).

**Matrices and misc.**
- A `1` typed only through an implicit `K` is `ℕ` (`(K := K)`). No `Pi.single_ne_zero` for plain
  `Pi`. `conjStarAlgAut_apply` is in `Unitary`.
- `submatrix_mul_equiv` with `Equiv.refl` misses `id` (`submatrix_mul … Function.bijective_id`);
  `rw [submatrix_smul]` gives a `Pi`-smul `det_smul` misses (state the `rfl`); after
  `rw [Matrix.charpoly_map]` ascribe the type before dot notation;
  `rw [Matrix.charpoly_add_smul_eq_map]` without arguments matches with `t := X`.
- `rw [← Fintype.sum_prod_type]` misses `∑ i, ∑ j, f i j` (`have` it from
  `(Fintype.sum_prod_type _).symm`); `simp [mul_comm]` on `a * y = y * a` loops (`ring`).
- `Mathlib.Algebra.Order.Ring.Lemmas` does not exist (`Order/Ring/Defs`). `match n, hn, … with`
  over small cases avoids `interval_cases`.

**Mathlib has / lacks** for this area: `.claude/rules/mathlib-inventory/01-paper.md`
(path-scoped; read it when no file it covers has been read).
