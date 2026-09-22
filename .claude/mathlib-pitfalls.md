# Pitfalls at this Mathlib version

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
no reduction theory for `K[X]`-lattices (all now in `ToMathlib/LinearAlgebra/SesquilinearForm/`,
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
**A fifth silent failure mode of the book** (`records/20260921_020638`): an em-dash `---` placed
at the *start of the line following* a `\lean{…}` is dropped from the PDF, leaving only
whitespace; on the same line as the closing brace it renders, which is what the rest of the book
does. Neither `make check-glyphs` (no character is missing from a font) nor `make check-overflow`
sees it, so **render the pages a session changed** —
`gs -sDEVICE=png16m -r200 -dFirstPage=N -dLastPage=N -o out.png main.pdf` — before reporting.
Render at **400 dpi before believing the eye**, though: at 150 dpi
`records/20260921_043053` mistook three em-dashes and a pair of brackets for dropped
characters. The cheap discriminator is the text layer — a character this failure mode drops is
missing from `pypdf`'s `extract_text()` as well, so a character that is *in* the text layer is
drawn.
More in `records/20260921_020638` (chapter 9): `abs_add` is `abs_add_le`; `add_le_add_right h s`
proves `s + a ≤ s + b`, the one that adds on the *right* is `add_le_add_left`;
`hasDerivAt_id t` introduces an `id` that `ring` cannot see through (add `id_eq` to the
`simp only` set, or let `rw [hfun]; simp` compute the derivative); `HasDerivAt.sub` on `ℝ → ℝ`
can elaborate to the `Pi` subtraction with an inner-product module instance instead of
`Semiring.toModule`, so `hd.deriv` then matches nothing — name the first factor in its own
`have` with an explicit type; `LinearMap.sum_apply` leaves the scalar outside
(`(∑ k, c k • f k) x` becomes `∑ k, ((c k • f k) x)`, so follow it with
`simp only [LinearMap.smul_apply, Module.End.pow_apply]`); `Finset.sum_subset h hf` runs from
the *small* set to the big one, so a sum over `range (n+2)` collapses with
`rw [← Finset.sum_subset …]` and the side condition needs
`simp only [mem_range, not_lt] at hk2`; `rw [← hsq]` with `hsq : √a ^ 2 = a` also rewrites the
`a` *under* the square root (state the cancellation and `rw` it in the goal instead);
`![a, b, c] 2` is `rfl` but neither `simp` nor `norm_num` evaluates it, while indices `0` and
`1` are fine — every numeric `Fin 3` goal needs a `have : ![…] 2 = … := rfl` in its `rw` set,
and `norm_num` normalises `-1/2` to `-(1/2)` inside `![…]`, so such a `rfl` fact must be
rewritten *before* `norm_num` runs. `Finset.card_univ` and `NoZeroSMulDivisors` are not in
scope in `Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean` (use `Finset.card_pos` and
`IsAddTorsionFree`), and `field_simp`/`linear_combination` are not in scope below
`Mathlib/RingTheory/Polynomial/Wronskian.lean` — introduce a quotient opaquely with
`obtain ⟨c, hc⟩ : ∃ c, a = c * b := ⟨a / b, (div_mul_cancel₀ _ h).symm⟩` and finish with `ring`.
Mathlib has `doublyStochastic` with `mem_doublyStochastic_iff_sum`,
`StrictConvexOn.map_sum_lt`, `strictConvexOn_rpow`, `Even.strictConvexOn_pow`,
`Polynomial.wronskian` (**`wronskian a b = a b' - a' b`**, so the Wronskian of the pencil is
`wronskian b a`), `Polynomial.IsMonicOfDegree` with `.mul`/`.sub`/`.ne_zero`,
`Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg` (its root hypothesis is vacuous for
a rootless polynomial, which is the whole of "monic with no real root ⟹ positive"),
`Polynomial.one_lt_rootMultiplicity_iff_isRoot`, `Polynomial.natDegree_derivative` and
`leadingCoeff_derivative` (both unconditional under `IsAddTorsionFree`),
`Finset.sum_mul_sq_le_sq_mul_sq` and — the lemma a first search missed, costing a whole
`ToMathlib/` module that the code review then deleted — **`Real.sum_mul_le_sqrt_mul_sqrt`**, the
square-root form `∑ fg ≤ ‖f‖₂‖g‖₂` of Cauchy–Schwarz for finsets, two lines below the
`Real.sum_sqrt_mul_sqrt_le` the search did find (`Mathlib/Analysis/Real/Sqrt.lean`); also
`strictMonoOn_of_deriv_pos`, `Finset.sum_erase_eq_sub`, `Fintype.card_le_one_iff_subsingleton`
(in `Data/Fintype/EquivFin.lean`, *not* `Card.lean`),
`Fin.prod_univ_succAbove`, `Fin.succAbove_right_injective`, `Function.update_eq_self`,
`Fintype.expect_balance` and `Monic.of_mul_monic_left`; it has **no** strict convexity of
`|x|^p` on `ℝ` (only `x^p` on `[0,∞)`), no
Jensen statement for `doublyStochastic`, nothing about `Polynomial.wronskian` over `ℝ`, and
neither "a monic polynomial whose multiplicity at a point is its degree is `(X - C a)^n`" nor
"a root of a polynomial with `roots.Nodup` is simple" (all now in `ToMathlib/`).
More in `records/20260921_033602` (chapter 10): **`ring` cannot compute with a fraction under
`Polynomial.C`** — `map_ofNat` turns `C 2` into `2` but `C (14/3)` stays an atom, `module` after
converting every `C a * p` to `a • p` does not help (products of `smul`s), and
`linear_combination` would need division by numerals in `ℝ[X]`; check such an identity pointwise
with **`Polynomial.funext`** (two polynomials over an infinite domain agreeing everywhere are
equal), where `C (14/3)` becomes a real number. A full `simp` applies `map_pow` and turns
`C (ε^2)` into `C ε ^ 2`, after which `derivative_C` and `coeff_C` no longer fire and the goal
fills with `derivative (C ε ^ 2)`: apply the derivative and coefficient lemmas in a `simp only`
*first*, then `Polynomial.funext`, then `simp`. `set` folds only what is in the context at the
time, so a term produced later by `obtain` or by `refine` from a structure's field is a different
atom for `lia` (do the `set`s after the `obtain`s; `have hx0 : ∀ k, x k 0 = γ k := hb.apply_zero`
is accepted by defeq; fold a `def` back with a `… = … := rfl` lemma such as `tangentPoly_eq`).
`rw [show (0 : ℝ) = 0 * c from …]` also rewrites the `0` of `𝓝[≠] 0` (state the `Tendsto` with
the unnormalized limit in a `have` and `simpa`). `Tendsto (f i j)` is eta-reduced, so
`simp only [hf]` with `hf : ∀ i j ε, f i j ε = …` does not fire (use
`Tendsto.congr (fun ε ↦ (hf i j ε).symm)`). `Finset.sum_comm'` needs its target fixed by a `calc`
step, not just a `rw`. `Finset.sum_pos_iff_exists_pos` does not exist (`Nat.pos_iff_ne_zero` and
`Finset.sum_eq_zero_iff`). `Multiset.mem_map.2` wants `∈ univ.val`, not `∈ univ` (close it with
`by simp`). Mathlib has `Polynomial.one_lt_rootMultiplicity_iff_isRoot` (`p ≠ 0` ⟹
`1 < rootMultiplicity t p ↔ p.IsRoot t ∧ (derivative p).IsRoot t`), which is the short way to say
"a simple root is not a root of the derivative", `Polynomial.funext`, `Polynomial.natDegree_iterate_derivative`,
`Polynomial.coeff_iterate_derivative`, `Nat.factorial_mul_descFactorial`,
`Polynomial.comp_C_mul_X_coeff`, `hasDerivAt_iff_tendsto_slope` with `slope_def_field`,
`tendsto_finsetProd`, `Finset.prod_pow_eq_pow_sum`, `Finset.ssubset_iff_of_subset`,
`Finset.one_lt_card`, `Even.pow_abs` and `ContDiffAt.abs`; it has **no** single-root implicit
function theorem for polynomials, no "the coefficients of a product of polynomial families are
`C^k`" and no "a nonzero scalar does not move a root multiplicity" (all now in `ToMathlib/`), and
still no discriminant of a polynomial as a polynomial in its coefficients. **A sixth silent
failure mode of the book**: `\ref{…}` inside an `lstlisting` is typeset *literally*, and none of
the three `make` guards sees it — it was found by rendering the page, which is why the rule to
render the pages a session changed exists. More in `records/20260921_043053` (chapter 11):
**`decide` cannot evaluate `Composition.index`** (it is `Nat.find`, and the kernel does not
reduce well-founded recursion) **nor `Equiv.Perm.cycleType`** (`cycleFactorsAux` likewise), so a
concrete monodromy is computed by `Composition.val_index_eq_of` + `fin_cases` + `decide` and its
cycle type through `List.formPerm` (`List.isCycle_formPerm`, `List.support_formPerm_of_nodup`,
`Equiv.Perm.IsCycle.cycleType`); `decide` *does* work on `Composition.sizeUpTo` for a literal
block list and on the two `Composition` constructor fields, provided the type is ascribed.
**A `private` helper cannot back a public `def` in a `module` file** ("would need to be
public"), and a `rfl` lemma about that `def` then fails with "Not a definitional equality".
`Module.finrank ℝ (p ⊔ q)` does not elaborate — the expected type `Type` is propagated into the
`⊔` and the error is `failed to synthesize Max Type`; write `↥(p ⊔ q)` (a single
`Submodule`-headed argument needs no arrow). The `{i | p i}` Finset-comprehension elaborates as
a **`Set`** in *any* position without a propagated `Finset` expected type — inside `⊆`, inside
`.toLeft`, and on either side of a `have … = …` — so ascribe *both* sides.
`Filter.Tendsto.eventually_lt_const (hv) (h)` with `(by linarith)` for `hv` leaves the *bound* a
metavariable, the same trap as `(by lia)`. `Monotone fun i ↦ -f i.rev` needs the binder
annotated (`fun i : Fin n ↦ …`), although the identical expression in a theorem statement does
not. `Finset.card_erase_of_mem (mem_filter.2 ⟨mem_univ i, rfl⟩)` guesses the wrong finset,
because the `rfl` leaves the predicate a metavariable — bind the membership to a `have` with the
finset ascribed; `Finset.add_sum_erase _ _ hx` does not infer `f`; `simpa using
Finset.card_image_le` is "typeclass instance problem is stuck" unless `f` and `s` are pinned.
**`SimpleRooted.nodup` is a positive field**, so after `refine ⟨_, ?_⟩` the goal is
`roots.Nodup` and `intro` fails with "There are no additional binders"; use `by_contra` — or,
better, the two wrappers `SimpleRooted.rootMultiplicity_le_one` and
`simpleRooted_of_rootMultiplicity_le_one` added to `Polynomial/RealRooted.lean` this session,
which ten files now use instead of unfolding through `Multiset.nodup_iff_count_le_one`.
`rw [← h]` with `h : rootPoly (sortedRoots r Q) = Q` rewrites the `Q` *inside* `sortedRoots r Q`
as well (and the same hazard applies to `block`, `tangentPoly`, `tangentConst`, all functions of
their configuration): introduce the root vector opaquely with
`obtain ⟨ζ, _, _⟩ : ∃ ζ, StrictMono ζ ∧ rootPoly ζ = … := ⟨sortedRoots …, …⟩`.
`div_eq_div_iff` takes `≠ 0` where `div_le_div_iff₀` takes `0 <`.
`Polynomial.not_nodup_roots_of_one_lt_rootMultiplicity (by lia)` leaves the root a metavariable
(pin `(x := x)`). Inside `namespace MvPolynomial` a theorem named `IsHomogeneous.foo` resolves a
bare `aeval` to `MvPolynomial.IsHomogeneous.aeval`, so qualify it. `MvPolynomial.funext`,
`bind₁` and `funext_set` are **not** reachable from `Mathlib/RingTheory/MvPolynomial/Homogeneous.lean`
(but `IsHomogeneous.funext` is, in that file), and `comp_aeval`/`aeval_bind₁` are the
composition laws for a substitution. Mathlib has `MvPolynomial.funext_set` (a box with infinite
sides), `Finset.sum_sq_le_sq_sum_of_nonneg`, `Finset.exists_subsuperset_card_eq` and its
`Fintype` form `Finset.exists_superset_card_eq`, `Finset.toLeft`/`toRight`/
`card_toLeft_add_card_toRight` for splitting a `Finset (α ⊕ β)`,
`Finset.sum_fiberwise_of_maps_to'` (the *primed* one sums `f j`, which is what a squared
multiplicity needs), `Finset.card_eq_sum_card_image`, `nhdsGT_le_nhdsNE`/`nhdsLT_le_nhdsNE`,
`Filter.Tendsto.eventually_lt_const`, `Composition.mem_range_embedding_iff'`,
`cycleType_finRotate_of_le` with `Equiv.Perm.lcm_cycleType` (whence `orderOf (finRotate m) = m`),
`orderOf_pow`, `Polynomial.taylor_coeff_zero`/`taylor_coeff_one`, `Prod.mk_eq_zero`,
`MvPolynomial.homogeneousComponent` with `sum_homogeneousComponent` and
`homogeneousComponent_isHomogeneous`, and `Mathlib`'s `Composition` in full; it has **no** link
between `Polynomial.roots.Nodup` and `rootMultiplicity`, no `rootMultiplicity` lemma for
`scaleRoots`, no converse characterisation of `Composition.index` and no cardinality of a block,
no group power of `finRotate` (only the iterate form `finCycle_eq_finRotate_iterate`), **no
cycle type of a power of a cycle**, and nothing relating a homogeneous decomposition to the
restriction of the polynomial to a line (all but the cycle type now in `ToMathlib/`).
More in `records/20260921_070719` (chapter 15): **`ω` is not a legal identifier in a file that
`open scoped ContDiff`s** — it is the smoothness index, so `∀ ρ ω : Fin n → ℝ` fails with
`unexpected token 'ω'`, the same family as the `π` and `λ` traps — and **`𝔼` needs
`open scoped BigOperators`** even where `Finset` is open; `HasDerivAt.sum` names its finset
argument `u`, not `s`, and returns a `Finset` sum of *functions* (`simpa [Finset.sum_fn]`);
`simpa using hf.pow k` on a `HasDerivAt` goal rewrites `fun t ↦ f t ^ k` to `(fun t ↦ f t) ^ k`
(`Pi.pow`) *and* picks the `NormedAlgebra.toNormedSpace` module path where the goal has
`Semiring.toModule`, so the two do not unify — `HasDerivAt.congr_deriv` takes the function from
the goal and leaves only the derivative to massage; `Fintype.expect_add_distrib` does not exist
(it is `Finset.expect_add_distrib`, and `Fintype.expect_eq_sum_div_card` plus the `Finset` sum
lemmas is shorter); `⨅ z ∈ S, f z` is wrong for a real infimum, since `⨅ _ : False, a` is
`sInf ∅ = 0`, so use the subtype form `⨅ z : ↥S, f z`; `rw [← h]` under a `Subtype.mk` whose
proof mentions the rewritten term is "motive is not type correct" (`change` to the folded form
works, and the style linter prefers `change` to `show` there); and `field_simp` closes goals
that a following `ring` then reports as "No goals to be solved". **`set` does not scale to a
proof with a dozen abbreviations**: fourteen `set`s of sums made `isDefEq` diverge at an
`nlinarith`, because the lemmas produce the unfolded sums while the goal carries the let-bound
names. Do every step that needs the definitional unfolding first, each as one explicitly-typed
`have`, then `clear_value` all of them and do the algebra on opaque atoms; the defining
equations survive, so `simp only [← hAdef, …]` folds a sum a later lemma produces. A term that
appears only *under a binder* cannot be folded by `set` at all — introduce it opaquely with
`obtain ⟨Q, hQ⟩ : ∃ Q, ∀ i, Q i = … := ⟨_, fun _ ↦ rfl⟩` and rewrite with `simp only [hQ]`.
Mathlib has `Finset.sum_mul_sq_le_sq_mul_sq` (Cauchy–Schwarz, squared version, in
`Algebra/Order/BigOperators/Ring/Finset.lean`), `Finset.sum_disjSum`, `Fintype.sum_sumElim`,
`ciInf_le_of_le`, `le_ciInf`, `Fintype.balance_add`, `Fintype.expect_balance`,
`HasDerivAt.congr_deriv`, `Finset.sum_fn`, `le_of_mul_le_mul_right` and
`eq_neg_of_add_eq_zero_left` (`a + b = 0 → a = -b`); it has **no** Cauchy–Schwarz for a pair of
families, no `Fin 3` Gram identity, no `Fin 3` Newton identity and no discriminant of a cubic
(all four now in `ToMathlib/`). The follow-up part of the same record (the optimality of `c₃`)
adds: **`linear_combination` cannot use `R ≠ 0`**, so coefficients containing `R⁻¹` leave a
residual of terms `X - X·R·R⁻¹` — multiply the goal through instead, with
`refine mul_left_cancel₀ (a := 3 * R) (by positivity) ?_`, and give integer coefficients;
`nlinarith` on a degree-6 goal in ten atoms hits the heartbeat limit, and the explicit
cancellation `le_of_sub_nonneg (le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < c))` followed
by `rw [mul_zero, key]` is instant; and `pow_pos_iff` is not the `0 < a ^ 2` lemma, which is
`sq_pos_of_ne_zero`. The third part of the same record (Appendix A, the coupling spectrum) adds:
**the postfix factorial `n !` is scoped notation in `namespace Nat`**, so writing `(a ! : K)` in a
file that does not `open Nat` fails with `unexpected token ':'; expected no space before or term`
— this project spells it `a.factorial` throughout, and that is the convention to follow;
`Polynomial.coeff_eq_zero_of_natDegree_lt` matches the *first* `?p.coeff ?n` in the goal, which
in `p.coeff d • q.coeff m` is the scalar, so pin `(p := …) (n := …)`;
`basisOfLinearIndependentOfCardEqFinrank` needs `[Nonempty ι]` and so fails at `n = 0`, while the
primed `basisOfLinearIndependentOfCardEqFinrank' b hb hι` needs only `[FiniteDimensional K V]`
and is the one to use (its `coe_…'` lemma is `@[simp]`); `pow_two a : a ^ 2 = a * a` is the
lemma, not `sq`; and the `rw [← h]` motive hazard has two new instances worth naming, both cured
the same way — `rw [← rootPoly_sortedRoots_heatPoly h]` and `conv_lhs => rw [heatPoly_eq_X_sub_C_mul …]`
both rewrite the `heatPoly n τ` *inside* `sortedRoots n (heatPoly n τ)`, so state the fact
forward instead, as `congrArg (eval (h i)) hfac` or a `have … := lemma …; rwa [hP] at this`.
A `linear_combination` coefficient after `field_simp` is best *read off the failure*: if
`linear_combination e * h` leaves a residual `R`, the right coefficient is `e` corrected by
`R/(h.lhs - h.rhs)`, which the error message prints in full. Mathlib has
`Polynomial.scaleRoots_eval_mul (p) (r s) : eval (s * r) (p.scaleRoots s) = s ^ p.natDegree * eval r p`,
`Polynomial.natDegree_divByMonic`, `Polynomial.modByMonic_add_div` (no `Monic` hypothesis),
`Polynomial.natDegree_modByMonic_lt`, `Polynomial.natDegree_sum_le_of_forall_le`,
`Fin.exists_succAbove_eq (h : x ≠ y) : ∃ z, y.succAbove z = x`,
`Nat.factorial_mul_descFactorial`, `Nat.descFactorial_succ`, `Nat.descFactorial_eq_zero_iff_lt`,
`Finset.sum_sub_distrib`/`sum_neg_distrib`, `pow_le_pow_of_le_one` and
`Fintype.linearIndependent_iff`; it has **no Gauss quadrature of any kind, no orthogonal
polynomials, and no orthogonality of `Polynomial.hermite`** — its Hermite files are
`RingTheory/Polynomial/Hermite/{Basic,Gaussian}.lean` and neither mentions an inner product — so
all of that is `FiniteFreeCurves/Score/Quadrature.lean`, in the main library and not `ToMathlib/`,
because every statement in it mentions `heatPoly`.
The fourth part of the same record (Appendix B, local convergence) adds: **`WithLp` is a
*structure* at this Mathlib version**, so `EuclideanSpace ℝ (Fin n)` is not a transparent synonym
of `Fin n → ℝ` and transporting an estimate through it costs a `ContinuousLinearEquiv` — which is
why the Euclidean length is `euclidNorm` (`Polynomial/Statistics.lean`) and the bridge to
Mathlib's analysis is the pair of *inequalities* `‖ρ‖ ≤ euclidNorm ρ ≤ √n ‖ρ‖`, enough whenever
the constant is existential; `mem_nhds_iff` is ambiguous between the root namespace and `Metric`
(qualify `Metric.mem_nhds_iff`) while `mem_ball_iff_norm` is root-namespace only;
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'` needs `NormedSpace ℝ E`, so over an
`RCLike 𝕂` open the proof with `let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕂 E`,
as Mathlib's own `lipschitzWith_of_nnnorm_fderiv_le` does; one `rw [← dist_eq_norm]` rewrote
*both* norms of `‖A - B‖ ≤ K * ‖z - x‖` at once, so a second copy errors; `ContDiffAt.comp` and
`HasFDerivAt.comp` unify `g ∘ f` from the *first* argument and picked `f := Prod.mk r` for the
diagonal `fun s ↦ (s, s)` — pass `(f := fun s : Fin n → ℝ ↦ (s, s))` and give the inner `have` an
explicit type, since `contDiffAt_id.prodMk contDiffAt_id` elaborates as `fun x ↦ (id x, id x)`;
`ContDiffAt.const_smul` takes the scalar *first*, `HasFDerivAt.const_smul` last; a type ascription
`(by tac : ∀ i ∈ s, P i)` makes the tactic see the `∀` goal, so write `fun i _ ↦ by tac`;
`nlinarith [f (by norm_num), …]` is a *parse* error (`unexpected token; expected ']'`), hoist the
`by` into a `have`; `simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]` normalises
`∑(A - B + C)` unpredictably — push the scalars in with `simp only [mul_sum]`, combine with
`← sum_sub_distrib, ← sum_add_distrib`, then `sum_congr` and `ring`; `Function.iterate_succ`
leaves a `^[0]` behind (add `Function.iterate_zero, id_eq`); `le_or_lt` is not an identifier at
this version (use `by_cases`); `smul_right_injective` names its scalar `r`, not `c`, and applying
it to `c • a = c • b` needs the equation stated beta-reduced (`show (c : ℝ) • _ = c • _`); and
`field_simp` closes some of these goals and not others, so check each before adding a `ring`.
Mathlib has `Real.sum_mul_le_sqrt_mul_sqrt` (Cauchy–Schwarz for a finset in square-root form, in
`Analysis/Real/Sqrt.lean`), `ContDiffAt.exists_lipschitzOnWith` (`ContDiff/RCLike.lean`),
`ContDiffAt.fderiv_right` (`ContDiff/Comp.lean`), `ContDiffAt.eventually`,
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`, `pi_norm_le_iff_of_nonneg` and
`norm_le_pi_norm` (`Analysis/Normed/Group/Constructions.lean`, with `Real.norm_eq_abs` in
`Analysis/Normed/Group/Real.lean`), `inv_lt_one_of_one_lt₀`, `Real.add_one_le_exp`,
`Real.log_pow`, `Real.log_sqrt`, `Real.exp_le_exp`, `pow_le_pow_left₀`, `sum_le_card_nsmul`,
`Function.iterate_succ_apply'`, `mul_le_of_le_one_left`, `geom_sum_eq` (`Algebra/Field/GeomSum.lean`)
and `IsGreatest`; it has **no Minkowski inequality for a bare `√(∑ fᵢ²)`** (only through
`EuclideanSpace`/`PiLp`, or `Real.Lp_add_le` in `rpow` form), **no quadratic Taylor remainder for
a `C²` map** (every first-order form exists, nothing turns `C²` into `O(‖y-x‖²)`) and no
`∑_{i<k} ρⁱ ≤ 1/(1-ρ)` (both of the first two now in `ToMathlib/`). **A sixth shape that makes a
milestone header wrong in the book**: `after title={\hfill…\path{#3}}` leaves *no* gap at all
when the path's first line happens to fill the bar exactly, and the title then runs straight into
the file name (Milestone 15.5). `preamble.tex` now uses `\hskip 1em plus 1fill`, a floor on that
gap; `make check-hbox` does not see this, because nothing overflows — only a render does.
More in `records/20260921_131407` (follow-up, H3): the positional arguments of every lemma of
`Mathlib/RingTheory/DedekindDomain/Different.lean` are **`(A K L B)`**, not `(A K B L)`, because
the file's opening `variable (A K : Type*) {L : Type u} {B}` fixes the order and the later
`variable (A K B L)` only changes explicitness — passing them in the written order gives
`failed to synthesize Field ↥(Normalization f)`. **A section `variable {I : FractionalIdeal …}`
over the nested integral closures is re-elaborated at each declaration under the *default*
heartbeat budget**, which no `set_option … in` can raise; moving `I` into the binders of each
statement took `HermitianCodifferent.lean` from a 500-second failure to a 46-second build, and
is the fix whenever a section variable's type is expensive. Inside a declaration *named*
`RatFunc.foo`, a bare `X` or `C` resolves to `RatFunc.X`/`RatFunc.C` even with `open Polynomial`
in force (the error is a stuck `IsDomain ?m`), so qualify `Polynomial.X`/`Polynomial.C` there —
the dotted declaration name opens the namespace exactly as `namespace` does. `rw` of a lemma
about `conjField f x` fails inside a goal that writes the same map through its `RingHom`
coercion `↑(conjField f) x`; prove such statements by `Polynomial.induction_on'` instead of
`Polynomial.ringHom_ext'`/`hom_eval₂`. **A `@[simp]` lemma whose left-hand side mentions
`algebraMap` of a `RingHom.toAlgebra` instance can never fire**, because `simp` unfolds that
`algebraMap` to the underlying map first — state the simp lemma in the unfolded form (here
`Polynomial.complexConj_map_ofReal` beside `complexConj_algebraMap`); and a `@[simp]` unfolding
lemma (`complexConj_apply`) shadows every other `@[simp]` lemma about the same head, so it must
not be `@[simp]`. `inv_mul_cancel₀` over the concrete fractional ideals still diverges (the H2
trap), which is why `FractionalIdeal.dual_eq_iff_mul_eq_dual_one` was added to `ToMathlib/`:
it keeps `I⁻¹` inside an abstract proof. `IsLocalization.ringEquiv_ext` does not exist;
`traceForm_nondegenerate` is **root-namespace**, not `Algebra.`. Mathlib has
**`FractionalIdeal.dual_eq_dual_mul_dual`** (transitivity of the *codifferent*, which avoids
`differentIdeal_eq_differentIdeal_mul_differentIdeal` and its `FractionRing` separability
instances), `aeval_derivative_mem_differentIdeal` (with `Ideal.eq_top_of_isUnit_mem`, the cheap
way to see a different is `⊤`), `minpoly.isIntegrallyClosed_eq_field_fractions` (with
`Polynomial.map_injective`, the way to descend a minimal polynomial to the base ring),
`Complex.liftAux`/`Complex.algHom_ext`/`Complex.conjAe` (all in
`Mathlib/LinearAlgebra/Complex/Module.lean`), `RatFunc.mapRingHom`,
`IsFractionRing.ringEquivOfRingEquiv` with `ringEquivOfRingEquiv_algebraMap`,
`IsFractionRing.div_surjective`, `Polynomial.lifts_iff_coeff_lifts`, `Complex.conj_eq_iff_real`,
`LinearIndependent.pair_iff` and `Matrix.range_cons_cons_empty`; it has **no `Algebra R[X] S[X]`
instance** (for `S = R` it would clash with `Algebra.id R[X]`, `Polynomial.map_id` not being
`rfl`) and **no `Star` instance on `Polynomial`** at all, so `Matrix.IsHermitian` is unavailable
over `ℂ[x]` and the conjugation has to be carried as an explicit `RingEquiv`.
More in the same record (follow-up, H4): **Mathlib's sesquilinear-form API is the Hermitian
one**, and everything the Djoković chain used has a sesquilinear original —
`LinearMap.IsSymm (B : M →ₛₗ[I] M →ₗ[R] R)` with field `eq : ∀ x y, I (B x y) = B y x`,
`Submodule.orthogonalBilin`, `LinearMap.IsOrthoᵢ` with `isOrthoᵢ_def`, `LinearMap.domRestrict₁₂`
with `domRestrict₁₂_apply` and `LinearMap.IsSymm.domRestrict` — because
`LinearMap.BilinForm.orthogonal B N` is *defined* as `N.orthogonalBilin B`,
`BilinForm.iIsOrtho` as `IsOrthoᵢ`, `BilinForm.restrict B W` as `domRestrict₁₂ B W W` and
`BilinForm.isSymm_iff` bridges the two `IsSymm`; so generalizing a bilinear development to
sesquilinear is a rename plus `map_smul → map_smulₛₗ` in the *first* argument, and never a
second copy. **`LinearMap.BilinForm` is `protected`**, so inside `namespace LinearMap` the short
name is out of scope (add `open LinearMap (BilinForm)`), and `B.iIsOrtho b` for
`B : BilinForm R M` resolves through the `abbrev` to the nonexistent `LinearMap.iIsOrtho` —
write `LinearMap.BilinForm.iIsOrtho B b`. `Mathlib.LinearAlgebra.Dimension.StrongRankCondition`
does **not** reach `Module.finBasis`; that is `Mathlib/LinearAlgebra/Dimension/Free.lean`, which
imports it. `rw [← map_ofNat σ 2]` in a goal mentioning `⅟(2 : R)` is "motive is not type
correct", since the `Invertible 2` instance argument depends on the `2` being abstracted —
rewrite *forward* inside a `calc` step (`σ (⅟2 * 2) = σ ⅟2 * σ 2`, then `map_ofNat`). A `refine`
that supplies a function literal leaves later goals with an un-beta-reduced `(fun i ↦ e) i`, so
`split_ifs` reports "no if-then-else conditions to split" and `rw [← h]` cannot find its
pattern; `exact` closes such a goal by defeq, and a hypothesis of that shape is usable as
`show P from h0`. Mathlib has `Complex.conj_eq_iff_re`, `Polynomial.C_injective`,
`Polynomial.degree_map_eq_of_injective`, `Polynomial.isUnit_iff` and `Basis.unitsSMul` with
`unitsSMul_apply`; it has **no Harder or Djoković theorem in any generality**, which is why
`ToMathlib/LinearAlgebra/SesquilinearForm/` exists. And **a scratch file under `lake env lean` cannot even state
the Hermitian milestone's hypothesis**: elaborating the binder
`(h : conjIdeal f I * I = complexCodifferent f)` makes `isDefEq` diverge at two million
heartbeats there, while the same statement elaborates in seconds under `lake build`. It is the
recorded `lake env lean` / `lake build` difference — `lakefile.toml`'s `leanOptions`, here
`maxSynthPendingDepth = 3`, are not applied by the former — biting in the opposite direction from
the recorded instance. So check a restatement over these rings in a **temporary module inside the
library**, built with `lake build <Module>` and deleted afterwards; `#print axioms` in a scratch
file is unaffected, since it re-elaborates nothing.
More in the same record (follow-up, H5): **that trap is worse than H4 recorded.** The binder
`(h : conjIdeal f I * I = complexCodifferent f)` diverges at `isDefEq` even under `lake build`
when `f` and its two `Fact`s are binders of the statement; it elaborates when they are *section
variables* and the declaration is given four million heartbeats. So a restatement over these
rings wants the H3 shape — `f` and the instances in a `variable` line, the fractional ideal in
the binders — and not the other way round. `ᵀ` is **scoped to `Matrix`**, so a file outside
`namespace Matrix` that states a transpose needs `open scoped Matrix` (the error is
`unexpected token 'ᵀ'`). `rw [map_mul]` rewrites only the occurrences of the *first*
instantiation it finds, so a goal with `algebraMap (u * u)` and `algebraMap (v * v)` in it needs
`simp only [map_mul]`, not a second `rw`. `AdjoinRoot.mk_C` produces `of g`, and `ring` treats
that as a different atom from `algebraMap R (AdjoinRoot g)` although `AdjoinRoot.algebraMap_eq`
is `rfl` — `simp only [algebraMap_eq]` before the `ring`. `Polynomial.modByMonic_add_div p q`
takes the *polynomial* `q`, not a `Monic` proof (it needs none). `rw` of
`eq_X_add_C_of_natDegree_le_one` rewrites the `p %ₘ g` inside the coefficients on the other side
of the goal as well — the recorded motive hazard — so use
`Polynomial.exists_eq_X_add_C_of_natDegree_le_one` and keep the pair opaque.
`LinearMap.flip_apply B m n` is `B.flip n m = B m n`, with the arguments in the order of the
*unflipped* form, so a `.trans` chain built the other way round is a type mismatch; `rw` it
instead. `Polynomial.eq_of_monic_of_dvd_of_natDegree_le hp hq hdvd hdeg` concludes `q = p`, the
divisor *last*, so proving `minpoly … = f.map …` from it needs a `.symm`.
`Algebra.trace_trace` wants `Module.Free` and `Module.Finite` at both steps and
`Algebra.trace_algebraMap` gives `finrank R S • x`: the two towers `ℝ(x) ⊆ ℂ(x) ⊆ L(i)` and
`ℝ(x) ⊆ L ⊆ L(i)` therefore each contribute a factor `2`, which cancels — that is what makes a
base change of the trace along `L ⊆ L(i)` unnecessary. Mathlib has
`PowerBasis.ofAdjoinEqTop` with `_gen` and `_dim`
(`Mathlib/RingTheory/Adjoin/PowerBasis.lean`, over a field; `ofAdjoinEqTop'` in
`Mathlib/FieldTheory/Minpoly/IsIntegrallyClosed.lean` is the version over a general base), which
with `PowerBasis.finrank` is the short way to say "`x` generates, so its minimal polynomial has
degree `[S : R]`"; `Algebra.adjoin_adjoin_of_tower`, `Algebra.adjoin_induction` (cases `mem`,
`algebraMap`, `add`, `mul`), `Polynomial.aeval_map_algebraMap`, `Polynomial.aeval_algHom_apply`,
`Polynomial.natDegree_modByMonic_lt`, `Matrix.fromBlocks_map`, `Matrix.fromBlocks_transpose`,
`Matrix.transpose_submatrix` and `Matrix.submatrix_map`.
More in the same record (follow-up, H6): **a missing import shows up as a `Function.` field
error**. `Mathlib/LinearAlgebra/Matrix/Trace.lean` does not reach
`Mathlib/LinearAlgebra/Matrix/Hermitian.lean`, and `M.IsHermitian` for `M : Matrix n n R` then
reports "Invalid field `IsHermitian`: the environment does not contain `Function.IsHermitian`
… of type `n → n → R`" — `Matrix` had been unfolded after the real lookup failed, so the
message names neither `Matrix.IsHermitian` nor the missing import.
`RCLike.mul_conj z : z * conj z = ↑‖z‖ ^ 2` puts the coercion **inside** the power, `(↑‖z‖)^2`
and not `↑(‖z‖^2)`, so a proof that produces the second needs `map_pow`.
`ContinuousLinearMap.contDiff` takes its map explicitly, but `RCLike.ofRealCLM.contDiff` leaves
the field a metavariable and the application type-mismatches; write
`(RCLike.ofRealCLM (K := 𝕜)).contDiff`. `ContDiff.restrict_scalars` does handle `k = ω` (it
matches on `ω` and uses `AnalyticOn.restrictScalars`), so an analytic `𝕜`-function of a real
variable stays analytic. `Set.Infinite.mono` takes the *inclusion* first and the infinite set
second, and `Set.Infinite.image` is an alias of `(Set.infinite_image_iff hinj.injOn).2`.
`Polynomial.eq_of_infinite_eval_eq` leaves a `∈ {x | …}` goal that `Set.mem_setOf_eq` is
deprecated for: use `change`, which is also what the `linter.style.show` linter wants.
`Algebra.algebraMap_self : algebraMap R R = RingHom.id R` is the name (`Algebra.id.map_eq_id`
does not exist), and it plus `Polynomial.map_id` is how a statement over an `ℝ`-algebra
specialises to `ℝ`. `Complex.ofReal_sum` lives in `Mathlib/Data/Complex/BigOperators.lean`,
which a file importing only `Data/Complex/Basic.lean` does not have — use
`map_sum Complex.ofRealHom` with `Complex.ofRealHom_eq_coe`. `RCLike.ofReal_real_eq_id` does
not fire when the goal already *displays* the coercion as the identity (`diagonal fun i ↦ γ i`
against `hdiag : … = diagonal γ`): close it with `exact hdiag` instead of a rewrite.
`Matrix.IsHermitian.smul` asks for `IsSelfAdjoint k`, which for a `TrivialStar` scalar is
`IsSelfAdjoint.all _`; `congrFun₂ h i j` is how an equation of matrices becomes an equation of
entries. **`\lean{}` inside `$…$` breaks the book** the same way the recorded `\[ … \]` case
does (`! Undefined control sequence` at `\Url@FormatString`), because `\lean{}` is `\path`.
And the recorded rule that a table which can grow must be a `longtable` bit again: one added
row to Appendix A.2.1's `tabular` overflowed the page and `make check-overflow` caught it.
