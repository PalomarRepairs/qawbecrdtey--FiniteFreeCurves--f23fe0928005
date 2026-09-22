# The Helton–Vinnikov subproject

- **Helton–Vinnikov** (`HeltonVinnikov/`): **`heltonVinnikov` is proved**
  (`records/20260917_160239`), from Hanselka's theorem, which is the one remaining assumption.
  The interface is unchanged: hypotheses `IsMonicTernaryForm n h` on a family
  `h : ℝ → ℝ → ℝ[X]` (fields `monic`, `natDegree`, and `homogeneous : ∀ m, ∃ P :
  MvPolynomial (Fin 2) ℝ, P.IsHomogeneous (n - m) ∧ ∀ y t, (h y t).coeff m = eval ![y, t] P`,
  indexed by the coefficient index for every `m`, not the book's first draft `∀ k ≤ n`) and
  `∀ y t, RealRooted (h y t)`, conclusion
  `∃ A B, A.IsSymm ∧ B.IsSymm ∧ Represents A B h`. Theorem 1.2 does *not* need it; Theorem 1.1
  and Corollary 1.3 do.
  Hanselka's paper (arXiv:1610.06634) was read in full in `records/20260917_160239` and the
  book's chapter 14 §3 now describes the actual proof. **The one deep input is the divisibility
  of the class group of a smooth affine curve over ℂ** (his Theorem 4.1 — surjectivity of
  multiplication by `n` on the Jacobian), which Mathlib cannot support at all (no Jacobians, no
  Riemann–Roch, no Abel–Jacobi); his Corollary 3.5 needs Newton–Puiseux, also absent. So the
  subproject is a milestone chain and the top of it is done:
  `Bivariate.lean` (`RealRootedFamily (f : ℝ[X][X])`, closure lemmas, and the easy direction
  `realRootedFamily_charpoly`), `Hanselka.lean` (`hanselka {n} {f : ℝ[X][X]} (hf : f.Monic)
  (hn : f.natDegree = n) (hr : RealRootedFamily f) : ∃ M : Matrix (Fin n) (Fin n) ℝ[X],
  M.IsSymm ∧ M.charpoly = f`, proved from `classGroup_exists_pow_eq`, which is **the only
  `sorry`**;
  the file sits at the *top* of the subproject's import graph since `ms:hv-main`), `Degree.lean` (Hanselka §6: for real
  symmetric `S`, `∑ᵢⱼ Sᵢⱼ² = charpoly.coeff (n-1)² - 2·charpoly.coeff (n-2)` for `2 ≤ n`, whence
  `natDegree_le_one_of_isSymm`; the Frobenius-norm route
  replaces Hanselka's valuation argument, and the eigenvalue route through
  `Matrix.IsHermitian.eigenvalues` is what avoids importing `Curve/Pencil.lean`),
  `Reduction.lean` (`exists_bivariate`, dehomogenise at `t = 1`; `represents_of_forall_charpoly`,
  rehomogenise by scaling, with `(1,0)` reached by a density argument in `t`), `Statement.lean`
  (the proof). "Linear entries, therefore a pencil" is **not** in `Degree.lean`: it is
  `Matrix.exists_isSymm_map_C_add_X_smul` in `ToMathlib/LinearAlgebra/Matrix/Polynomial.lean`,
  over any `CommRing` and any index type, moved there by the code review of
  `records/20260917_160239`. The two theorems that did stay in `Degree.lean` state only Mathlib
  facts but *prove* them through `FiniteFree.rootPoly`, which is project vocabulary, so moving
  them would mean reproving them through `Multiset.prod_X_sub_C_coeff`. `Unramified.lean` is done
  and holds both `ms:hv-laurentsplit` and `ms:hv-unramified` (see below); `ClassGroup.lean` is
  done from one hypothesis (`ms:hv-classgroup`, see below); `Main.lean` is the assembly
  (`ms:hv-main`, see below) and closes the chain. **`Irreducible.lean` (`ms:hv-irreducible`) is done**
  (`records/20260917_180012`): `hanselka_of_irreducible` takes the irreducible case as an
  explicit hypothesis `H` (so it carries no `sorry` of its own; `ms:hv-main` closes `hanselka`
  by supplying `H`), proved by strong induction on the degree with Mathlib's
  `Polynomial.Monic.irreducible_iff_natDegree` (a reducible monic polynomial is a product of
  two monic factors of positive degree — do not restate it) and
  `Matrix.exists_isSymm_charpoly_eq_mul` (block sum reindexed along `finSumFinEquiv`, over any
  commutative ring, in `ToMathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean` with
  `exists_isSymm_charpoly_eq_one`). Gauss's lemma is *not* part of the reduction;
  `hanselka_of_irreducible_ratFunc` is the corollary whose hypothesis is irreducibility over
  `RatFunc ℝ`, the form Hanselka's field `L` needs (`IsIntegrallyClosed ℝ[X]` comes from
  `Mathlib.Algebra.GCDMonoid.IntegrallyClosed`, not from `GaussLemma.lean`'s own imports). **`Sylvester.lean` (`ms:hv-sylvester`) is done** (`records/20260917_180012`, follow-up):
  Hanselka's Corollary 3.1 in project vocabulary, `realRooted_iff_traceForm_nonneg` (at the
  real point) and `realRootedFamily_iff_eval_trace_nonneg` (for `ℝ[x]` at every real `a`, via
  base change of the trace `AdjoinRoot.map_trace_mk`). Sylvester's theorem itself is in
  `ToMathlib/RingTheory/Trace/Signature.lean` over `ℝ` (`AdjoinRoot.sigPos_traceForm`,
  `sigNeg_traceForm`: the positive/negative index of the trace form of `ℝ[X]/(f)` is the number
  of distinct complex roots with `0 ≤ Im`/`0 < Im`; hence signature = distinct real roots,
  rank = distinct complex roots, PSD ↔ `f.Splits`, PosDef ↔ split and squarefree), proved by
  bounding subspaces with Mathlib's `sigPos_add_finrank_le_of_nonpos`/`le_sigPos_of_posDef`
  (no orthogonal basis), from a trace formula for `AdjoinRoot` in
  `ToMathlib/RingTheory/Trace/Basic.lean` (`trace_mk_eq_sum_roots`, CRT + nilpotents; Mathlib
  has only the generator's trace) and real interpolation in
  `ToMathlib/Analysis/Complex/Polynomial/Basic.lean`. Hanselka's general ordered-field /
  real-spectrum form is *not* formalized (Mathlib has no real closure, no `Sper`).
  **`Codifferent.lean` (`ms:hv-codifferent`) is done** (`records/20260917_180012`, third part):
  Hanselka's §2 in his §5 setting — `CurveField f` (`L = ℝ(x)[t]/(f)`, an `abbrev` for
  `AdjoinRoot` under `[Fact (Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))))]`),
  `Normalization f` (`B = integralClosure ℝ[X] L`, with the AKLB instances: Dedekind, finite
  and torsion-free over `ℝ[X]`, fraction field `L`), `codifferent f` (`Δ = dual ℝ[X] (RatFunc ℝ) 1`,
  the inverse of `differentIdeal`), every fractional ideal of `B` free over `ℝ[X]` of rank
  `deg_t f` when nonzero, and for `c I² = Δ` the scaled trace form `scaledTraceForm h :
  I →ₗ[ℝ[X]] I →ₗ[ℝ[X]] ℝ[X]`, symmetric, `B`-self-adjoint and **bijective** (Bender's lemma,
  `bijective_scaledTraceForm`) — the input of Harder–Djoković. Bender's lemma is in
  `ToMathlib/` in Mathlib's generality (`LinearMap.BilinForm.bijective_dualSubmoduleToDual_comp_inclusion_iff`:
  a lattice is unimodular for a nondegenerate form iff it is its own dual;
  `FractionalIdeal.dualSubmodule_eq_self_iff`: for the scaled trace form on a fractional ideal
  of a Dedekind domain, iff `c I² = dual A K 1`). Hanselka's Lemma 2.3 is Mathlib's
  `not_dvd_differentIdeal_iff` and is not restated.
  **There is no `HeltonVinnikov/Easy.lean`**:
  the easy-cases milestone was dropped by the user's decision (`records/20260917_160239`,
  follow-up) — unlike `Walsh/Easy.lean` and `Fujie/Easy.lean` it is dropped, not postponed. Its
  split case is a fact about diagonal matrices, not about this theorem
  (`Matrix.charpoly_diagonal` against `SplitsIntoLines`), and belongs in the main library's
  `Curve/TernaryForm.lean` as `represents_diagonal_of_splitsIntoLines`, listed in book
  Milestone `ms:defect-split`; its `n = 2` case was a test of the interface, which the proof of
  `heltonVinnikov` now performs end to end. **`Harder.lean` (`ms:hv-harder`) is done**
  (`records/20260917_180012`, fourth part): `exists_basis_scaledTraceForm_eq_ite_C` (for
  `c I² = Δ`, `I` has an `ℝ[X]`-basis of size `deg_t f` orthogonal for the scaled trace form
  with nonzero real constants on the diagonal) and `exists_basis_scaledTraceForm_eq_ite_one`
  (orthonormal, under the hypothesis `∀ x, 0 ≤ (scaledTraceForm h x x).eval a` at one real
  point `a`, which `ms:hv-main` derives at `a = 0` from Sylvester and `c` a sum of squares).
  Harder's theorem itself,
  `LinearMap.BilinForm.exists_basis_iIsOrtho_isUnit` (unimodular symmetric form on a free
  `K[X]`-module of finite rank, `NeZero (2 : K)` ⟹ orthogonal basis with unit diagonal;
  "unimodular" is `Function.Bijective B`), is the `σ = RingHom.id` case of
  `LinearMap.exists_basis_isOrthoᵢ_isUnit` in
  `ToMathlib/LinearAlgebra/SesquilinearForm/Harder.lean`,
  from Djoković's reduction (`DominantDiagonal.lean`: `IsDominant`, the degree formula,
  reduction modulo a dominant family, constant diagonal when unimodular; `Reduction.lean`: the
  descent by well-founded induction on `Lex (Fin n → ℕ∞)`, with a prefix of a basis
  `Basis (Fin k ⊕ J)` and an explicit bijection `Equiv.finSumInsert` instead of permutations — it never assumes
  anisotropy, it stops at the first isotropic basis vector) and the splitting off of a vector of
  unit value over a commutative ring (`Orthogonal.lean`, `Basis.mkFinCons` for the rank
  induction). **Newton–Puiseux is done** (`records/20260917_180012`, fifth part), in
  `ToMathlib/`, as two milestones: `ms:hv-hensel` is Hensel's factorization lemma over a
  complete local ring (`Polynomial.Monic.exists_monic_mul_of_notMem_maximalIdeal`,
  `ToMathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean`) — Mathlib lifts *roots* along
  a henselian ring but says in its own docstring that it does not lift *factorizations*, and the
  only case Newton–Puiseux needs is Weierstrass preparation, which Mathlib **does** have
  (`PowerSeries.exists_isWeierstrassFactorization`) — and `ms:hv-puiseux` is the theorem itself
  (`Polynomial.Monic.exists_isRoot_map_expand`, `exists_map_expand_eq_prod`,
  `ToMathlib/RingTheory/PowerSeries/NewtonPuiseux.lean`): over `K` algebraically closed of
  characteristic zero a monic `f : K⟦X⟧[X]` of positive degree has a root in `K⟦X⟧`, and then
  splits, after the ramified substitution `X ↦ X ^ e` — which is Mathlib's `PowerSeries.expand`,
  so **no field of Puiseux series has to be built**, and none is. The
  **Laurent-series form is also done** (`records/20260917_180012`, sixth part), as
  `ms:hv-laurent`: `LaurentSeries.exists_splits_map_expand` and `exists_isRoot_map_expand` in
  `ToMathlib/RingTheory/LaurentSeries/NewtonPuiseux.lean`, with the substitution
  `LaurentSeries.expand R e he : R⸨X⸩ →+* R⸨X⸩` and the clearing of denominators
  (`exists_scaleRoots_single_mem_lifts`) in `ToMathlib/RingTheory/LaurentSeries.lean`. Over the
  field `K⸨X⸩` the conclusion is Mathlib's `Polynomial.Splits`, so the splitting is the theorem
  and the root form its corollary; the proof scales the roots by `X ^ N`, lifts to `K⟦X⟧[X]`,
  quotes `ms:hv-puiseux` and unscales with `Polynomial.Splits.scaleRoots`. **The finite
  extensions of `K⸨X⸩` are classified** (`records/20260917_180012`, seventh part), as
  `ms:hv-ramified`: for `K` algebraically closed of characteristic zero every finite extension is
  a ramified `K((x^(1/e)))`, i.e. is `K⸨X⸩` again as an algebra over `expand K e`
  (`LaurentSeries.exists_ringEquiv_expand`), and over any `f : R →+* C` into such a `C` every
  finite extension of `R⸨X⸩` at least embeds into one (`exists_ringHom_mapRingHom`), both in
  `ToMathlib/RingTheory/LaurentSeries/FiniteExtension.lean`. **No Galois correspondence is
  used**: the two inputs are the degree (`LaurentSeries.finrank_fieldRange_expand`, from the
  basis `1, X, …, X^(e-1)` obtained by splitting a series by the residue class of its exponent,
  proved for power series and transported) and the `e` rescalings
  `LaurentSeries.rescale u : ∑ aₙ xⁿ ↦ ∑ uⁿ aₙ xⁿ` (the Laurent analogue of
  `PowerSeries.rescale`, which needs `u` a unit), whose fixed series are exactly the series in
  `x^e` (`rescale_eq_self_iff`); with `e` least, the orbit of a root has `e` elements, so its
  degree is at least `e`, which is the whole degree. Supporting new modules:
  `ToMathlib/RingTheory/LaurentSeries/Ramified.lean`,
  `ToMathlib/RingTheory/HahnSeries/Multiplication.lean` (`HahnSeries.mapRingHom`, which Mathlib
  lacks), `ToMathlib/FieldTheory/IntermediateField/Adjoin/Basic.lean`
  (`exists_ringHom_of_isRoot`: extend a ring hom to `F⟮α⟯` along a given root) and
  `ToMathlib/RingTheory/Polynomial/Cyclotomic/Roots.lean` (a primitive root of unity in an
  algebraically closed field). **Hanselka's Lemma 3.4 is done** (`records/20260917_180012`,
  eighth part), as `ms:hv-realsplit`: `LaurentSeries.splits_of_splits_map_expand_rescale_neg_one`
  in `ToMathlib/RingTheory/LaurentSeries/Real.lean` — if `f` over `ℝ⸨X⸩` splits after
  `X ↦ X ^ e` and `f.map (rescale (-1))` splits after `X ↦ X ^ d`, then `f` splits over `ℝ⸨X⸩`.
  That is "real rooted for both orderings implies split", with the real closure of `ℝ((x))`
  (= the union of the `ℝ((x^(1/e)))`) replaced by the concrete family, exactly as
  `ms:hv-puiseux` replaces the field of Puiseux series by `expand`. **It needs no classification
  of the extensions of `ℝ((x))`**, only the rescalings: `rescale ζ` fixes the coefficients of a
  series in `X ^ e` and so permutes the roots, all of which are real, so `ζ ^ n * y n` is real
  and a real root of unity is `±1`, forcing `e ∣ 2n`; the second ordering is `rescale (-1)`,
  which after `X ↦ X ^ 2` becomes `rescale I` over `ℂ` and kills the remaining factor 2.
  Supporting: `Polynomial.splits_of_splits_map` (descent of a splitting along any injective
  change of coefficients, in `ToMathlib/Algebra/Polynomial/Splits.lean`),
  `expand_rescale`/`mapRingHom_rescale`/`expand_comp_expand`/`expand_eq_expand`
  (in `LaurentSeries.lean`) and `IsPrimitiveRoot.dvd_two_mul_of_im_zpow_eq_zero` (in
  `ToMathlib/RingTheory/RootsOfUnity/Complex.lean`). **Therefore the descent of the
  classification from `ℂ((x))` to `ℝ((x))` is not needed anywhere in the chain and is
  deliberately not formalized** — Hanselka uses the classification only inside Lemma 3.4.
  **Hanselka's Lemma 3.3 is done too** (`records/20260917_180012`, ninth part), as
  `ms:hv-laurentsplit`, and with it the whole splitting: `RealRootedFamily.exists_splits_map_expand`
  (a monic real rooted family splits after `x ↦ x ^ e` for some `e`, which is real rootedness over
  `ℝ((x))`), `RealRootedFamily.splits_map` (with Lemma 3.4, it splits over `ℝ⸨X⸩` itself) and
  `RealRootedFamily.splits_map_comp_X_add_C` (the same at every real point), in
  `HeltonVinnikov/Unramified.lean`. **Hanselka's preordering argument is not the one formalized**
  — no preordering, no diagonalization over `ℝ(x)`, and no Sylvester theorem over `ℝ((x))`.
  Instead the trace form is carried to `ℝ⸨X⸩` in two halves: positivity transfers from the real
  points by *approximation* (`AdjoinRoot.nonneg_toLex_trace_mul_self`, in
  `ToMathlib/RingTheory/Trace/LaurentSeries.lean`) — multiply by a power of `x`, a square, to make
  the argument a polynomial over `ℝ⟦x⟧`, reduce modulo `x ^ M`, which the trace commutes with, lift
  the reduction to `ℝ[x]`, where `ms:hv-sylvester` applies, and use that a real polynomial
  nonnegative at every real point has a nonnegative lowest coefficient
  (`Polynomial.coeff_nonneg_of_forall_eval_nonneg`, `LaurentSeries.nonneg_toLex_ofPowerSeries`);
  and a polynomial that splits over `R[i]` but not over `R` makes the trace form take the value
  `-(m c²)` (`AdjoinRoot.exists_trace_mk_mul_self_eq_neg`, in `ToMathlib/RingTheory/Trace/Splits.lean`),
  which is the half of Sylvester's theorem that counts nothing — a monic irreducible factor of
  degree `> 1` is a quadratic `(t - α)² + β²`, and a Bézout combination, not an interpolation,
  exhibits the negative value. The order on `ℝ⸨X⸩` is Mathlib's `Lex`, written `0 ≤ toLex x`.
  **Hanselka's Corollary 3.5 is done** (`records/20260917_180012`, tenth part), as
  `ms:hv-unramified`: `RealRootedFamily.not_dvd_differentIdeal` (no prime of `B` over a real
  point `x - a` divides `differentIdeal ℝ[X] B`) and `RealRootedFamily.isUnramifiedAt` (the same
  through Mathlib's `not_dvd_differentIdeal_iff`, Dedekind's different theorem, which is
  Hanselka's Lemma 2.3 and is not restated), in `HeltonVinnikov/Unramified.lean`. **The
  decomposition `L ⊗_K K_v ≅ ∏_w L_w`, which Mathlib does not have in any form and which the
  milestone had been called blocked on, is not needed**: when `f` splits over `K_v = ℝ((x - a))`
  it supplies the `n` embeddings `σ_j : L → K_v` directly, and they carry the argument. With
  `b_i` an `ℝ[x]`-basis of `B` and `M_{ji} = σ_j(b_i)`: `M` is invertible mod `x - a` (else some
  `b = ∑ c_i b_i` with real `c_i` has all `σ_j(b)` in `(x-a)ℝ⟦x-a⟧`, so every root of
  `minpoly K b` — each root gives an embedding of `K(b)`, which
  `IntermediateField.exists_algHom_of_splits_of_aeval` extends to `L` because `f` splits — lies
  there too, so the coefficients of `minpoly ℝ[x] b` lie in the right powers of `x - a` and
  `b/(x-a)` is again integral, **the one step that uses that `B` is the full integral closure**);
  and `disc = (det M)²` because the trace is the sum over the embeddings, so the discriminant
  does not vanish at `a`, and it lies in the different. The general statement is
  `not_dvd_differentIdeal_of_splits` in
  `ToMathlib/RingTheory/DedekindDomain/SplitUnramified.lean`, with the completion abstracted to
  a domain `O ⊆ F` and four hypotheses on `A → O` (`π` stays prime, `π` stays maximal, the
  residue field does not grow, divisibility by powers of `π` is reflected); supporting:
  `Algebra.trace_eq_sum_algHom` (the trace as a sum over the embeddings into a field that need
  not be algebraically closed) and `algebraMap_discr_mem_differentIdeal` in the two older
  `ToMathlib/` files, `splits_map_minpoly_of_adjoin_simple_eq_top`
  (`ToMathlib/FieldTheory/Normal/Closure.lean`), `AlgHom.mem_range_of_splits` and
  `AlgHom.bijective_comp_of_splits` (`ToMathlib/FieldTheory/Extension.lean`) and
  `Polynomial.coeff_prod_X_sub_C_mem_pow` (`ToMathlib/RingTheory/Polynomial/Vieta.lean`).
  Mathlib's `AlgHom.card_of_splits` already takes the "all minimal polynomials split"
  hypothesis, so no counting lemma was needed.
  **Hanselka's Corollary 4.2 is done** (`records/20260917_180012`, eleventh part), as
  `ms:hv-classgroup`, **from his Theorem 4.1 as an explicit hypothesis** — the 2-divisibility of
  the class group of the complexified curve, which needs Jacobians and is the one input of the
  chain Mathlib cannot support. `HeltonVinnikov/ClassGroup.lean`:
  `exists_spanSingleton_mul_sq_eq_codifferent` gives `Δ = c I²` with `c` a sum of squares, from
  `hdiv : ∀ C : ClassGroup (ComplexNormalization f), ∃ D, D ^ 2 = C`, where
  `ComplexCurveField f = AdjoinRoot (X² + 1)` over `L` and `ComplexNormalization f` is the
  integral closure of `B` in it. Supporting, in the same file: `not_isSquare_neg_one` (`L` is
  formally real — it embeds into the ordered field `ℝ⸨x⸩` by `ms:hv-laurentsplit`), hence
  `irreducible_X_sq_add_one`; `exists_algebraMap_X_sub_C_mem` (a prime whose residue field has
  no square root of `-1` lies over a real point, since over an irreducible quadratic the residue
  field contains `ℂ`); and `count_codifferent_eq_zero` (there `Δ` has order 0, by
  `ms:hv-unramified`). **The search for a concrete substitute for Theorem 4.1 failed and should
  not be repeated**: even when the curve is smooth, so that `Δ = (1/f'(t̄))` is principal, the
  question is whether `f'(t̄)` is a sum of squares times a square, and it is not — `f'`
  alternates in sign along the `n` branches over a real point — so what is missing is exactly
  the correction by a divisor class. **The literature search is finished too and must not be
  repeated**: Frey 1979 (*On the structure of the class group of a function field*, Arch. Math.
  33, 33–40; the paper Hanselka cites, in the repository as `papers/On the structure of the class
  group of a function field.pdf`) was read in full — its Theorem 2 is exactly the divisibility
  and its proof avoids the Picard scheme, but it needs the zeta function of a function field over
  `𝔽_q`, global class field theory, Lamprecht's reduction map on divisors and good reduction
  through nodal plane models, four developments Mathlib does not have in place of one; and the
  weaker "the codifferent class is a square" (Hanselka's thesis Theorem 2.11) was traced to
  Knebusch, *On algebraic curves over real closed fields I*, Math. Z. 150 (1976) 49–70, Theorem
  (5.2), whose proof of the injectivity it needs reads "on the other hand `J = 2J` [Mumford,
  p. 42]", and to Gross–Harris, *Real algebraic curves*, Ann. Sci. ÉNS 14 (1981), Cor. 4.3, which
  is topological and likewise Jacobian-based. Every accessible route funnels into `J = 2J`. The
  one proof of a statement of this shape that is not Jacobian-based is Hecke's number-field
  theorem (thesis Theorem 2.12, by trace forms, Scharlau Ch. VI Thm 7.3), and nothing suggests it
  transfers — Knebusch, who proved the geometric analogue, did not transfer it. All of this is
  written up for the reader in the book, `papers/chapter-15/section-1/subsection-3.tex`
  (`ssec:outlook-hv`), which is the project's own open question. Corollary 4.2 itself is in `ToMathlib/`
  (`FractionalIdeal.IsNarrowSquare`, `isNarrowSquare_of_forall_even` in
  `RingTheory/DedekindDomain/NarrowClassGroup.lean`, with `RingTheory/Norm/Quadratic.lean` for
  the extension `R[i]` and `Algebra/Ring/SumsOfSquares.lean`); its "real prime" is *`-1` is not
  a square* in the residue field, which is what the proof gives and agrees with Hanselka's
  notion over a finitely generated `ℝ`-algebra, and its converse is deliberately not formalized.
  **The assembly is done too** (`records/20260917_180012`, twelfth part), as `ms:hv-main`, in
  `HeltonVinnikov/Main.lean`: `hanselka_of_isClassGroupDivisible` proves Hanselka's theorem from
  `IsClassGroupDivisible` (his Theorem 4.1, quantified over `f` and the two `Fact` instances, for
  the concrete rings — the general "every Dedekind domain finitely generated over `ℂ`" form would
  need `Algebra ℂ (ComplexNormalization f)` and `Algebra.FiniteType` built, and buys nothing).
  Its two steps with content: `nonneg_eval_scaledTraceForm`, the positivity of the scaled trace
  form at the real point `0`, and `exists_isSymm_charpoly_eq_of_basis`, the matrix. **The
  positivity is not proved by clearing denominators** — an element of `I` is a quotient of
  elements of `B`, and a sum of squares does not survive a common denominator — **but by
  carrying the form to the ordered field `Lex ℝ⸨x⸩`**, where the induction over `IsSumSq` is
  three lines: `Tr(c y y) = ∑ Tr((cᵢ y)(cᵢ y)) ≥ 0`, by
  `AdjoinRoot.nonneg_toLex_trace_mul_self` (`ms:hv-laurentsplit`) and `AdjoinRoot.map_trace_mk`
  for the base change `ℝ(x) → ℝ⸨x⸩`; a polynomial nonnegative in `ℝ⸨x⸩` has a nonnegative
  constant coefficient (`LaurentSeries.nonneg_coeff_zero_of_nonneg_toLex`, in `ToMathlib/`).
  The matrix is `LinearMap.toMatrix b b T` for `T` multiplication by `t̄`; symmetric by
  `scaledTraceForm_smul_left` and `LinearMap.BilinForm.repr_eq_apply` (in `ToMathlib/`: in a
  basis orthonormal for a bilinear form the coordinates are the values of the form), with
  characteristic polynomial `f` because `Basis.ofIsLocalizedModule` promotes an `ℝ[x]`-basis of
  the lattice `I` to an `ℝ(x)`-basis of `L`, where `charpoly_leftMulMatrix_root` applies.
  **`Hanselka.lean` now sits at the top of the subproject's import graph**: it imports
  `Main.lean`, holds the `sorry` and proves `hanselka` from it, so that the package's single
  `sorry` names the missing classical theorem. The chain is complete. Since the last part of
  the same record the `sorry` is `classGroup_exists_pow_eq`, Hanselka's Theorem 4.1 for an
  arbitrary Dedekind domain finitely generated over an algebraically closed field of
  characteristic zero — no object of this package occurs in it, so what is assumed can be
  checked against the literature without unfolding anything, and `IsClassGroupDivisible` (the
  instance the chain consumes) is **proved** from it, through the real form
  `classGroup_exists_pow_eq_of_isSquare_neg_one` and the `Complexification` section of
  `Hanselka.lean`. **Do not turn that real form back into a direct `ℂ` application**: giving a
  concrete ring a `ℂ`-algebra structure when it already has an `ℝ`-algebra one makes Mathlib's
  `Algebra.complexToReal` (priority 900) displace `Subalgebra.algebra'` (priority 500), after
  which `IsScalarTower ℝ ℝ[X] _` is no longer found; over a *variable* ring the `Algebra ℝ R`
  binder is a local instance and outranks it.
  **A second, *Hermitian* chain is under way** (`records/20260921_131407`, spec'd as H1–H7 there
  after the user chose the "Hermitian pencil" direction): Hanselka's thesis (Konstanz 2015)
  Theorem 2.4 says that for `k = ℂ` the involution `*` is *nontrivial*, so `h = 1 + *` pairs `P`
  with `P*` and merely halves the order at the `*`-fixed primes — **a `*`-invariant divisor even
  at the fixed primes is `h(E)` on the nose, with no class group**, and Theorem 4.1 is never
  needed. It does not remove the `sorry` (`heltonVinnikov` is the *real symmetric* statement and
  is stated once by the subproject rule), but it makes `defect_nonneg` and `defect_eq_zero_iff`
  — and with them chapters 6, 8 and 11 — unconditional. Done so far: **H1**,
  `FractionalIdeal.exists_ringEquivOfRingEquiv_mul_eq` and its `_iff` in
  `ToMathlib/RingTheory/DedekindDomain/HermitianSquare.lean` with the three transport modules
  under it (pure ideal theory: a nonzero `σ`-invariant fractional ideal of a Dedekind domain,
  even at the `σ`-fixed primes, is `σ(I)·I`); and **H2**, `HeltonVinnikov/HermitianSquare.lean`
  — the conjugation `conj` of `B[i]` over `B` (a plain `RingEquiv`, *not* a `Star` instance, for
  the `Algebra.complexToReal` reason just given), `sqrtNegOne`, `complexCodifferent` (`Δ·B[i]`,
  via Mathlib's `FractionalIdeal.extendedHom`), the dichotomy
  `not_isSquare_neg_one_of_map_conj_eq` (**the `*`-fixed primes are exactly the primes over real
  points**: if `-1 ≡ c²` below `V` then one of `i ∓ c` lies in `V`, and `x - x* = 2i` is a unit)
  and `exists_conj_mul_eq_complexCodifferent`. **All of H1 and H2 is unconditional** — `#print
  axioms` gives `[propext, Classical.choice, Quot.sound]`. The module is named for what it proves,
  not `HermitianClassGroup.lean` as the plan had it, because no class group occurs in it. What H2
  does *not* prove is that `Δ·B[i]` is the codifferent of `B[i] | ℂ[x]`. **H3 closes that gap
  and proves Hermitian Bender's lemma**, in two modules plus one `ToMathlib/` one.
  `ToMathlib/FieldTheory/RatFunc/Complex.lean` is the complex line over the real one: the
  instances `Algebra ℝ[X] ℂ[X]` and `Algebra (RatFunc ℝ) (RatFunc ℂ)` (Mathlib has neither, and
  no generic `Algebra R[X] S[X]`, since for `S = R` it would clash with `Algebra.id`), the
  coefficientwise conjugations, the basis `1, i` — everything follows from the one decomposition
  `p = a + i b` with `a, b` real, an induction over monomials — and
  `Polynomial.differentIdeal_real_complex_eq_top`, `ℂ[x] | ℝ[x]` being unramified because the
  derivative of `X² + 1` at `i` is the unit `2i`.
  `HeltonVinnikov/ComplexCodifferent.lean` puts `ℂ[x]` and `ℂ(x)` inside `L(i)` through
  `Complex.liftAux` (`ℂ[x] → L(i)` is injective because `p·p̄` is a nonzero *real* polynomial),
  gets `[L(i) : ℂ(x)] = deg_t f`, the AKLB instances for `(ℂ[x], ℂ(x), L(i), B[i])`, the same
  unramifiedness for `B[i] | B`, and then **`complexCodifferent_eq_dual`**: `Δ·B[i]` is the
  codifferent of `B[i] | ℂ[x]`, by transitivity of the *codifferent*
  (`FractionalIdeal.dual_eq_dual_mul_dual`, which avoids the `FractionRing` separability
  instances that `differentIdeal_eq_differentIdeal_mul_differentIdeal` would need) along the two
  towers `ℝ[x] ⊆ B ⊆ B[i]` and `ℝ[x] ⊆ ℂ[x] ⊆ B[i]`.
  `HeltonVinnikov/HermitianCodifferent.lean` is the milestone itself: the conjugation of `L(i)`
  restricts to coefficientwise conjugation of `ℂ`, `ℂ[x]` and `ℂ(x)` and commutes with the trace;
  `dual_eq_conjIdeal` (`I` is its own Hermitian dual, one line of ideal arithmetic);
  `hermTraceForm` with its defining equation `algebraMap (h a b) = Tr(a* b)`, Hermitian
  (`complexConj_hermTraceForm`), conjugate-linear on the left, `ℂ[x]`-linear on the right, and
  self-adjoint for multiplication by a conjugation-fixed point of `B[i]` — that is, by an element
  of `B`, `t̄` included; `bijective_hermTraceFormToDual`, **the form is unimodular on `I`**; and
  `finrank_complexLattice`, `I` free of rank `deg_t f` over `ℂ[x]`. **All of H1, H2 and H3 is
  unconditional.**
  **H4 is the Hermitian Harder–Djoković theorem**, and it turned out to need no new theory
  either: Mathlib's `LinearMap.IsSymm` is stated for a *sesquilinear* `B : M →ₛₗ[σ] M →ₗ[R] R`
  and reads `σ (B x y) = B y x`, which is the Hermitian condition, so the four modules of
  Djoković's reduction were **moved from `ToMathlib/LinearAlgebra/BilinearForm/` to
  `ToMathlib/LinearAlgebra/SesquilinearForm/` and generalized in place** rather than copied.
  `LinearMap.exists_basis_isOrthoᵢ_isUnit` is the theorem for any ring endomorphism `σ` of
  `K[X]` with `∀ p, (σ p).degree = p.degree` (the one hypothesis the degree bookkeeping of
  `IsDominant.snoc` needs, and one that every ring *automorphism* of `K[X]` satisfies);
  `LinearMap.BilinForm.exists_basis_iIsOrtho_isUnit` is its `σ = RingHom.id` case, with the name
  and the content `ms:hv-harder` already quoted, so `HeltonVinnikov/Harder.lean` compiles with
  both of its proofs unchanged. One spelling in it did have to move: **`B.iIsOrtho b` no longer
  elaborates**, because `BilinForm` is an `abbrev` for `BilinMap R M R` and dot notation then
  looks for `LinearMap.iIsOrtho`, so the conclusion is written `LinearMap.BilinForm.iIsOrtho B b`
  and the book's displayed statement tracks that.
  `HeltonVinnikov/HermitianHarder.lean` instantiates it at `Polynomial.complexConjEnd`: `hermForm`
  bundles H3's Hermitian trace form as `I →ₛₗ[conj] I →ₗ[ℂ[x]] ℂ[x]` (`hermTraceForm_add_left`
  is the one law H3 left unstated), and then
  `exists_basis_hermTraceForm_eq_ite_C` gives an orthogonal `ℂ[x]`-basis of `I` of size `deg_t f`
  whose diagonal entries are **real** constants — real because a diagonal entry is fixed by the
  conjugation —, `exists_basis_hermTraceForm_eq_ite_sign` normalizes them to `±1` (the
  *pseudo-Euclidean* form; `σ(u) u = |u|²` ranges over the positive reals, so only the sign of a
  diagonal entry is an invariant — **not** a point where this chain differs from the real one,
  as this paragraph first claimed and the code review of H5 corrected: over `ℝ[x]` the units are
  `ℝ*`, so the symmetric diagonal is pinned to its sign too, and `HeltonVinnikov/Harder.lean`
  rescales by `(√d)⁻¹` in exactly the same way; the square-class obstruction is real only over a
  base whose squares are a proper subgroup of its units),
  and `exists_basis_hermTraceForm_eq_ite_one` pins every sign to `+1` from nonnegativity at one
  real point, `∀ x, 0 ≤ ((hermTraceForm h x x).eval (a : ℂ)).re`. That last hypothesis is what
  H5 has to supply, as `ms:hv-main` supplies its real analogue. **All of H1 to H4 is
  unconditional.** What H4 deliberately does *not* build is a Hermitian `Curve/Pencil.lean` or a
  Gram-matrix lemma: the sesquilinear analogue of `LinearMap.BilinForm.repr_eq_apply`
  (`ToMathlib/LinearAlgebra/Basis/Bilinear.lean`) is H5's first line, and its variance —
  `b.repr x i = B (b i) x`, the *linear* slot second — should be fixed there, not guessed here.
  **H5 is the assembly**, `HeltonVinnikov/HermitianMain.lean`, and it closes the Hermitian
  chain: `hanselka_hermitian` says that a monic real rooted family `f ∈ ℝ[x][t]` of degree `n` is
  the characteristic polynomial of a Hermitian `n × n` matrix over `ℂ[x]`, and **it is
  unconditional** — `#print axioms` gives `[propext, Classical.choice, Quot.sound]`, with no
  `sorryAx`, so the Hermitian theorem does not use Hanselka's Theorem 4.1 anywhere.
  "Hermitian" is written `Mᵀ.map Polynomial.complexConjEnd = M`, which is
  `Matrix.conjTranspose`'s own definition with `star` replaced, because Mathlib still has no
  `Star` instance on `Polynomial`; do not install one, and do not invent a predicate for it —
  the block-sum lemmas of `ToMathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean` were generalized
  to `Mᵀ.map σ = M` for a ring endomorphism `σ` instead, which covers `Matrix.IsSymm`
  (`σ = RingHom.id`) and `Matrix.IsHermitian` (`σ = star`) at once, exactly as H4's
  sesquilinear generalization covers both Harder theorems. The three steps with content:
  **the positivity** `nonneg_eval_hermTraceForm` — `Tr(x̄ x)` is conjugation-fixed, hence a
  *real* polynomial, and writing `x = u + i v` with `u, v ∈ L` (`exists_eq_add_root_mul`, from
  the new `AdjoinRoot.exists_eq_add_root_mul` in `ToMathlib/`) and applying `Tr_{ℂ(x)|ℝ(x)}` to
  the defining equation turns it into `Tr_{L|ℝ(x)}(u²) + Tr_{L|ℝ(x)}(v²)`, each summand
  nonnegative over `ℝ⸨x⸩` by the *real* `nonneg_toLex_trace_mul_self`; **the generation**
  `adjoin_complexRoot_eq_top` — `ℂ(x)[t̄] = L(i)`, whence `minpoly_complexRoot` and the
  characteristic polynomial; and **the matrix** `exists_transpose_map_charpoly_eq_of_basis`,
  which is `ms:hv-main`'s last step with `LinearMap.repr_eq_apply` (the sesquilinear
  `repr_eq_apply`, added to `ToMathlib/LinearAlgebra/Basis/Bilinear.lean` with the variance H4
  predicted, the bilinear one now a corollary through `B.flip`) and
  `hermTraceForm_smul_conj_eq` in place of their symmetric analogues. **No Hermitian analogue of
  Sylvester's theorem is needed** — the positivity is the real one in disguise — and no
  Hermitian reduction to the irreducible case either: `hanselka_of_irreducible`'s induction was
  generalized in place to `reduction_to_irreducible`, a statement `P n f` about monic real
  rooted families that holds for `1`, multiplies, and holds for the irreducible ones, so both
  chains use one induction. Three declarations moved down to the lowest layer that has them,
  each of which the Hermitian chain needed and the real assembly had kept to itself:
  `nonneg_toLex_trace_mul_self` to `HeltonVinnikov/Unramified.lean` (which is where
  `ms:hv-laurentsplit` lives), and `isIntegral_root` with the new `eval₂_algebraMap_root` to
  `HeltonVinnikov/Codifferent.lean`.
  **H6 closes the chain into the main library**, and it is the milestone that changes
  `#print axioms` there: after it, `exists_symm_pencil` and its packaging
  `exists_represents_and_eigenbasis` — paper eq. (9), the assertion that a *real symmetric*
  pencil exists — are the **only** declarations of the whole library reaching `sorryAx`.
  Its four parts. (i) `HeltonVinnikov/HermitianDegree.lean`, the degree bound over `ℂ[x]`:
  `∑ᵢⱼ Mᵢⱼ M̄ᵢⱼ = c₁² - 2c₂` and the linearity of the entries. Its two halves are shared with
  the real chain — the identity is `trace_mul_self_eq_charpoly_coeff`, which `Degree.lean` now
  states for a Hermitian matrix over any `RCLike` field (`Matrix.IsHermitian.charpoly_eq`
  exhibits the charpoly as `P_γ` for the real eigenvalues in both cases), and the `n ≤ 1` case
  is `natDegree_le_one_of_lt_two`, which assumes nothing about the matrix. **Evaluation is at
  the *real* points only**: `M.map (evalRingHom z)` is Hermitian only for real `z` (for a
  general `z` its conjugate transpose is `M.map (evalRingHom z̄)`), so the passage from `ℂ` to
  `ℂ[x]` is `Polynomial.eq_of_infinite_eval_eq` over `Set.range ofReal`, not
  `Polynomial.funext`. The degree lemma it needs is
  `Polynomial.natDegree_sum_mul_complexConj`, the Hermitian analogue of
  `natDegree_sum_sq`: the coefficient of `X^(2d)` in `∑ pᵢ p̄ᵢ` is `∑ ‖(pᵢ)_d‖²`.
  (ii) `RepresentsOver R A B h`, in `Curve/TernaryForm.lean`:
  `(y • A + t • B).charpoly = (h y t).map (algebraMap ℝ R)` with `(y, t)` **real** and only the
  matrices over `R`. Its case `R = ℝ` is `Represents` (`representsOver_real_iff`), so
  rehomogenisation is one lemma for both chains (`representsOver_of_forall_charpoly`, over any
  `ℝ`-algebra that is a domain) and `exists_bivariate` is untouched.
  (iii) `HeltonVinnikov/HermitianStatement.lean`, `heltonVinnikovHermitian`. (iv) `Curve/` —
  `Pencil.lean` and `Defect.lean` generalized in place from real symmetric to **Hermitian over
  an `RCLike` field**, with the paper's real statements kept under their own names as the case
  `𝕜 = ℝ`. `offDiagEnergy` is now `∑ᵢ ∑_{j≠i} ‖(Uᴴ B U)ᵢⱼ‖²`, one definition for both.
  The velocity theorem is the piece that had to change shape: the family whose roots are sorted
  is a *real* family `P` and only its complexification is the pencil's charpoly, so the
  hypothesis is `∀ t, (P t).map (algebraMap ℝ 𝕜) = (A + t • B).charpoly` and the conclusion is
  `RCLike.re ((Uᴴ B U) i i)`. With that shape the real case is the same theorem with
  `P t = (A + t • B).charpoly`. **The doubling trick is not a route**: `[[A,-B],[B,A]]` is real
  symmetric but represents `f²`, whose roots are doubled, so the perturbation theory — which
  needs `StrictMono γ` — does not apply.
  **H7 is the book, and the chain is closed.** `papers/chapter-14/section-3/subsection-5.tex`
  (`ssec:hv-herm-chain`) holds the five milestone boxes `ms:hv-herm-ideal`, `ms:hv-herm-square`,
  `ms:hv-herm-bender`, `ms:hv-herm-harder` and `ms:hv-herm-main`, and `ms:hv-hermitian` (§14.2.4)
  depends on the last of them; the Appendix A.1.3 rows for the Hermitian modules were retagged
  from `ms:hv-hermitian` to the milestone that actually owns each one. Three older claims of the
  book were **false after H6 and are now corrected**: §14.3.2 said the Hermitian route "does not
  help here, because the off-diagonal energy is computed in a real orthonormal eigenbasis" (it
  does help — that is the whole of H6); Appendix A.2.1 still said eighty-six `ToMathlib` modules
  in its prose against ninety-two in its table; and the chapter-2 census said "thirteen under
  `Analysis/`" after H6 had made it fourteen. The `sorry` is untouched and the count of
  declarations reaching `sorryAx` is still two.
