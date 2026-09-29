# Session 20260922_013530 — removing the package's `sorry`: the programme to prove Hanselka's Theorem 4.1

## Prompt

> Let's remove the sorry from Theorem 1.1 so that `Comparator.theorem_1_1_eq_9_symmetric` can be
> proved without `sorryAx`.

Followed, after the survey below, by a decision between four ways of getting there. The user
chose: **prove Hanselka's Theorem 4.1**. The three alternatives — threading the assumption as an
explicit hypothesis (with or without deleting the `sorry`), and dropping the symmetric statement
from the Comparator — were declined.

## What the target actually is

`Comparator.theorem_1_1_eq_9_symmetric` (`comparator/Challenge.lean:71`) is paper eq. (9) with a
real symmetric pencil. It is proved by `FiniteFree.exists_symm_pencil`, and that is one of the
two declarations of the whole library reaching `sorryAx`; the chain is

```
classGroup_exists_pow_eq   (HeltonVinnikov/Hanselka.lean:95, the sorry)
  → classGroupDivisible → hanselka → heltonVinnikov → exists_symm_pencil
  → Comparator.theorem_1_1_eq_9_symmetric
```

Two things were established before planning, and neither should be re-checked:

* **The Hermitian half is already done and is not what the prompt is about.**
  `Comparator.theorem_1_1_eq_9_hermitian` is in `comparator/config.json` and is unconditional
  (H6, `records/20260921_131407`). So "restate eq. (9) in Hermitian form" is not an available
  move: it is already in the repository.
* **No route to the real symmetric statement avoids the Jacobian.** Two web searches, both
  confirming what `papers/chapter-15/section-1/subsection-3.tex` already records:
  Plaumann–Vinzant, *Determinantal representations of hyperbolic plane curves: an elementary
  approach* (arXiv:1207.7047, JSC 57 (2013)) replaces the Riemann theta functions by plane
  intersection theory, but its conclusion is a **Hermitian** representation — exactly the case
  this package already proves unconditionally. The real symmetric statement is exactly the part
  that in every published proof (Helton–Vinnikov's theta functions, Hanselka's class groups)
  goes through the Jacobian of the curve. The gap between the two is not an artefact of the
  formalization: a Hermitian pencil with `A = diag γ` is determined by the principal minors of
  `B`, and those fix the moduli `|B_ij|` and the *real parts* of the cyclic products
  `B_12 B_23 B_31`; a real symmetric `B` with the same minors exists only when the cyclic
  products are already real, which is the "the divisor class is a square, not merely a norm"
  condition. So the Hermitian chain (H1–H6) cannot be reused to produce the symmetric statement.

## The route chosen: the Jacobian is not needed as a variety

The plan is in `~/.claude/plans/let-s-remove-the-sorry-expressive-dongarra.md`. Its one piece of
mathematics worth repeating here, because it is what makes the programme plannable, is that the
textbook proof ("build `Jac(X)`, note that `[n]` has differential `n·id`, hence is dominant, and
is proper, hence surjective") can be replaced by a count on symmetric powers, which are concrete
projective varieties:

> Let `X` be a smooth projective irreducible curve of genus `g` over `k = k̄`, `n ≥ 2`, and
> `W = {(B, D) ∈ Sym^g X × Sym^{ng} X : D ∼ nB}`. Every fibre of `pr₁ : W → Sym^g X` is the
> linear system `|nB| ≅ ℙ^{ng-g}`, of *constant* dimension, because `deg nB = ng ≥ 2g-1` puts
> Riemann–Roch out of the special range. So `W` is irreducible projective of dimension
> `ng = dim Sym^{ng} X`, and `pr₂` is proper with closed image. If **one** fibre of `pr₂` is
> non-empty and finite, the image has local dimension `ng` there, hence is everything: every
> effective divisor of degree `ng` is `∼ nB`. A class of degree `0` becomes such a divisor after
> adding `ng·P₀` (effective by Riemann–Roch), so it is `n` times a class. That is divisibility.

The Jacobian therefore enters only through the finiteness of one fibre — equivalently through
`Pic⁰(X)[n]` being finite, which is strictly weaker than the Picard variety and has its own
classical proof (an `n`-torsion class is a Kummer datum, giving an *unramified* cyclic cover, and
finite étale covers of a fixed curve do not deform). The milestones are M1 (the generator
reduction), M2 (places, divisors and the two-chart projective model), M3 (Riemann–Roch), M4
(symmetric powers and the dimension count), M5 (assembly, at which point the package's `sorry`
becomes the finiteness statement), M6 (discharging it), M7 (bookkeeping).

A dimension count that was tried and *rejected* on paper: continuing from `w = 0`, where
`h_0 = ∏(x - γ_i y)` has the explicit pencil `A = diag γ`, `B = 0`. That curve is `n` concurrent
lines, the most singular point of the hyperbolic cone, and the representation variety is
degenerate there, so nothing can be continued out of it.

## What Mathlib v4.33.1 has, for M2–M6

Checked directly in `.lake/packages/mathlib`, since the answer decides the plan:

* **Has**: `AlgebraicGeometry/Morphisms/Proper.lean`; `AlgebraicGeometry/AlgebraicCycle/Basic.lean`
  (cycles as locally-finsupp functions on a scheme, new); `AlgebraicGeometry/OrderOfVanishing.lean`
  (`Scheme.ordHom` at a codimension-one point); `AlgebraicGeometry/Group/{Abelian,Affine,Smooth}.lean`
  — but `Abelian.lean` is 149 lines and its one result is
  `isCommMonObj_of_isProper_of_isIntegral_tensorObj_of_isAlgClosed`, that a proper geometrically
  integral group scheme over a field is commutative; `ProjectiveSpectrum/`, `Birational/`,
  `Normalization.lean`, `ZariskisMainTheorem.lean`, `Morphisms/Etale.lean`, `Morphisms/Descent.lean`,
  `AlgebraicGeometry/FunctionField.lean`; `EllipticCurve/DivisionPolynomial/`.
* **Lacks**: any Picard group or divisor class group **of a scheme** (`Mathlib/RingTheory/PicardGroup.lean`
  is `CommRing.Pic`, for rings); genus; Riemann–Roch (no occurrence of the string anywhere);
  symmetric powers of a scheme; quotients by a finite group; the Jacobian; abelian varieties.
  A search for "picard scheme", "picard variety", "abelian variety", "jacobian variety" and
  "riemann-roch" over all of `Mathlib/` returns nothing.

## M1 — done

`ToMathlib/RingTheory/ClassGroup/Basic.lean`, three theorems, built with `lake build` (so with
the Mathlib linter set, which `lake env lean` does not apply):

* `ClassGroup.mk0_mem_of_forall_prime` — a subgroup of `ClassGroup R` containing the class of
  every nonzero prime contains the class of every nonzero ideal. Proof: `induction J using
  UniqueFactorizationMonoid.induction_on_prime` on the underlying ideal, with the motive
  `∀ hJ : J ∈ (Ideal R)⁰, mk0 ⟨J, hJ⟩ ∈ S` so that the membership proof is generalized; the `0`
  case is vacuous, the unit case is `Ideal.isUnit_iff` plus `Ideal.one_eq_top`, and the
  `p * a` case is `map_mul` — `ClassGroup.mk0` is a `MonoidHom`, which is the whole trick.
* `ClassGroup.eq_top_of_forall_prime` — such a subgroup is `⊤`, by `ClassGroup.mk0_surjective`.
* `ClassGroup.exists_pow_eq_of_forall_prime` — `n`-divisibility need only be checked on the
  classes of the nonzero primes, the `n`-th powers being `(powMonoidHom n).range`.

Destination `Mathlib/RingTheory/ClassGroup/Basic.lean` and the **merge costs nothing**: the only
other input, `Ideal.uniqueFactorizationMonoid`, lives in
`Mathlib/RingTheory/DedekindDomain/Ideal/Basic.lean`, which that file already imports. That is
also why the hypotheses say `Prime (P : Ideal R)` and not `P.IsPrime`: `Ideal.prime_iff_isPrime`
is in `DedekindDomain/Ideal/Lemmas.lean`, which imports `Ideal/Basic.lean` and so is *not*
reachable from `ClassGroup/Basic.lean`. The bridge a consumer needs was checked in a scratch
file and is one line:
`(Ideal.prime_iff_isPrime (mem_nonZeroDivisors_iff_ne_zero.mp P.2)).mp hP`.

**The degenerate case needed nothing.** The plan had budgeted Zariski's lemma for "`R` a field
⟹ `R = k` ⟹ trivial class group". Unnecessary twice over: the class group of a field is already
`Subsingleton` by instance search alone (`Field → EuclideanDomain → IsPrincipalIdealRing → UFD →
UniqueFactorizationMonoid.subsingleton_classGroup`, `Mathlib/RingTheory/UniqueFactorizationDomain/ClassGroup.lean:121`),
and `R = k` is not what is wanted, only the triviality. Verified in a scratch file:
`example (R : Type) [Field R] : Subsingleton (ClassGroup R) := inferInstance`.

M1 deliberately does **not** touch the `sorry`: the prime-wise statement is *equivalent* to the
original, not weaker, so reshaping `classGroup_exists_pow_eq` now would buy nothing. The
assumption first genuinely shrinks at M2.

## Open `sorry`s

One, unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:95`).
Two declarations still reach `sorryAx`: `FiniteFree.exists_symm_pencil` and
`FiniteFree.exists_represents_and_eigenbasis`. (`comparator/Challenge.lean` is `sorry`
throughout by design and does not count.)

## Mathlib names used, and traps

Found and used: `ClassGroup.mk0` (a `MonoidHom`, `RingTheory/ClassGroup/Basic.lean:256`),
`ClassGroup.mk0_surjective` (:348), `Ideal.uniqueFactorizationMonoid`
(`DedekindDomain/Ideal/Basic.lean:432`), `UniqueFactorizationMonoid.induction_on_prime`
(`UniqueFactorizationDomain/Defs.lean:164`, cases `h₁ h₂ h₃`), `Ideal.prime_iff_isPrime`
(`DedekindDomain/Ideal/Lemmas.lean:120`), `powMonoidHom` (`Algebra/Group/Hom/Basic.lean:38`),
`mem_nonZeroDivisors_iff_ne_zero`, `Subgroup.eq_top_iff'`, `Ideal.isUnit_iff`,
`Ideal.one_eq_top`, `Nontrivial (Ideal α)` (an instance, `RingTheory/Ideal/Maximal.lean:97`).

Traps met, all previously recorded in `.claude/mathlib-pitfalls.md` or new here:

* **`(Ideal R)⁰` is scoped notation**: a file using it needs `open scoped nonZeroDivisors`, and
  without it the error is a bare `expected token` at the `⁰`, naming nothing.
* **`[IsDomain R]` beside `[IsDedekindDomain R]` is now a linter error** ("Overlapping instance
  parameters", `linter.overlappingInstances`): at this version `IsDedekindDomain` implies
  `IsDomain`, and the `IsDomain` binder must be dropped. This fires under `lake env lean` too.
* `hS ▸ Subgroup.mem_top C` does not close `∃ D, D ^ n = C` from
  `hS : (powMonoidHom n).range = ⊤` — the `▸` elaborator cannot see the goal on either side of
  the equation. `obtain ⟨D, hD⟩ : C ∈ (powMonoidHom n).range := by rw [hS]; exact Subgroup.mem_top C`
  works, and `powMonoidHom n D = C` is then defeq to `D ^ n = C`.
* `letI` on a `Prop` goal is linted (use `let`), as already recorded.

## Book and bookkeeping

* `papers/chapter-A/section-1/subsection-3.tex`: the file-table row for
  `ToMathlib/RingTheory/ClassGroup/Basic.lean`, tagged `\ms{ms:hv-hanselka}` — the milestone this
  programme exists to discharge. **No new milestone box was written**: the shape of M2–M6 should
  be settled by M2 before chapter 14 gains boxes for them.
* `papers/chapter-2/section-1/subsection-4.tex` and `papers/chapter-A/section-2/subsection-1.tex`:
  the census, ninety-three → ninety-four modules and three hundred and twenty-five → three
  hundred and twenty-eight lemmas (recomputed mechanically, `^theorem` or `^lemma`, as the rule
  says; the definition count is unchanged at twenty-two).
* `.claude/library-rules.md`: the same counts and a `RingTheory/ClassGroup/` entry in the
  directory census.
* `make` in `papers/` is clean, all four guards pass, and pages 32 and 212 — the two the session
  changed — were rendered at 400 dpi and checked, with the text layer grepped for the new
  sentences as the cheap discriminator for dropped characters.

## Not done

M2 onwards. The honest sizing, repeated from the plan: M2 is a few sessions, M3 (Riemann–Roch)
is a Mathlib-scale project of its own, M4 needs symmetric powers of schemes and a
fibre-dimension theorem that Mathlib does not have, and M6 has no substrate at all. The
programme can stall at M4 or M6 with the `sorry` still present — weaker, but present.

---

## Follow-up prompt — M2, part 1: the places of a function field

> Now let's work on M2. Please take special care of the correctness of definitions and theorems
> along with code quality as the codebase is getting large.

### What M2 is, and what this part of it delivers

The plan's M2 is: build the smooth projective model as two affine charts, define divisors,
degree, `div(f)`, `Pic` and `Pic⁰`, and reduce the `sorry` to the `n`-divisibility of `Pic⁰`.
That is several sessions. This one delivers the **first half**: the places themselves, the two
affine charts, and the identification of the places with the points of the charts. The `sorry`
is untouched and the package still has exactly one.

### The design question, and how it was settled

The plan said to define the places of `F/k` as
`HeightOneSpectrum R ⊎ (HeightOneSpectrum R' \ those of R)` for two chosen charts `R`, `R'`.
That was **not** followed, and should not be: it makes the place set depend on a choice, and it
makes `deg div f = 0` (which wants a *third* chart, the one cut out by `f` itself) awkward.
Instead a place is defined intrinsically, as Stichtenoth defines it —

```lean
structure Place (k F : Type*) [Field k] [Field F] [Algebra k F] where
  asValuationSubring : ValuationSubring F
  algebraMap_mem : ∀ a : k, algebraMap k F a ∈ asValuationSubring
  ne_top : asValuationSubring ≠ ⊤
```

— and the charts are used only to *prove* things about it. Stichtenoth asks for `k ⊊ O ⊊ F`;
the strictness on the left is automatic, since for `x ∈ F` outside `k` and transcendental
neither `x` nor `x⁻¹` is in `k`, so `k` is not a valuation subring of a larger `F`.

Two further design decisions, both recorded in `.claude/helton-vinnikov.md` so they are not
undone:

* **No new "is a function field" class, and Mathlib's `FunctionField` is not used either.** The
  theorems carry exactly the two instance hypotheses their proofs use, `FiniteDimensional ↥k⟮t⟯ F`
  and `Algebra.IsSeparable ↥k⟮t⟯ F`. Mathlib's `FunctionField F K` is a `Prop` *relative to a
  chosen* `Algebra (RatFunc F) K`, so using it would have forced that data instance on every
  caller; and a caller who has it gets the first hypothesis for every transcendental `t` from
  `FunctionField.finiteDimensional_of_adjoin_transcendental`.
* **The chart is canonical, so no `RatFunc` plumbing appears anywhere.** The first draft of the
  plan for this piece was to install `Algebra k[X] F := (aeval t).toAlgebra` and
  `Algebra (RatFunc k) F` by `IsFractionRing.lift` — the pattern `ms:hv-codifferent` uses — and
  then transport `FiniteDimensional` along `RatFunc.algEquivOfTranscendental`. That was dropped
  once `IntermediateField.algebraAdjoinAdjoin` turned up: it provides, as **scoped** instances,
  `Algebra (Algebra.adjoin F S) ↥(adjoin F S)`, the two `IsScalarTower`s and
  `IsFractionRing (Algebra.adjoin F S) ↥(adjoin F S)`. So the AKLB tower is literally
  `Algebra.adjoin k {t} ⊆ k⟮t⟯ ⊆ F`, with `Algebra.adjoin k {t}` a PID by transport of
  `IsPrincipalIdealRing` along `Polynomial.algEquivOfTranscendental`, and the chart is
  `integralClosure (Algebra.adjoin k {t}) F` with no choices in it.

### What was built (six `ToMathlib/` modules, all unconditional)

1. **`ToMathlib/RingTheory/DedekindDomain/AdicValuation.lean`** — the load-bearing statement,
   and pure ideal theory. For `R` Dedekind with fraction field `K`, the valuation subrings of
   `K` containing `R` and different from `K` are **exactly** the localizations
   `v.valuationSubringAtPrime K` at the height-one primes:
   `exists_valuationSubringAtPrime_eq`, `valuationSubringAtPrime_injective`, and the packaged
   `valuationSubringAtPrimeEquiv :
   HeightOneSpectrum R ≃ {O : ValuationSubring K // (∀ r, algebraMap R K r ∈ O) ∧ O ≠ ⊤}`.
   Also `mem_valuationSubringAtPrime_iff`, `algebraMap_mem_valuationSubringAtPrime`,
   `valuationSubringAtPrime_ne_top`, and an `IsDiscreteValuationRing` instance Mathlib lacks.
   Merge cost zero (the destination file is where `valuationSubringAtPrime` is defined).

   The existence proof: contract the maximal ideal of `O` along `R →+* O` (built with
   `RingHom.codRestrict`); the contraction `p` is nonzero, since otherwise every nonzero `b : R`
   has `(algebraMap R K b)⁻¹ ∈ O` and `IsFractionRing.div_surjective` makes `O = ⊤`; then
   `exists_primeCompl_mul_eq_of_integer` puts `v.valuationSubringAtPrime K ≤ O`, and
   `ValuationSubring.eq_of_le_of_ne_top` — which holds because `valuationSubringAtPrime` carries
   a `Ring.KrullDimLE 1` instance — makes it an equality.

2. **`ToMathlib/NumberTheory/FunctionField/Chart.lean`** — `FunctionField.chart k t`, the
   elements of `F` integral over `k[t]`, as a `Subalgebra k F`; `mem_chart`, `self_mem_chart`,
   `adjoin_le_chart`, `chart_le` (an integrally closed `k`-subalgebra containing `t` contains
   the chart), `isPrincipalIdealRing_adjoin_singleton`, `isFractionRing_chart` (which needs
   **no** transcendence hypothesis) and `isDedekindDomain_chart`.

3. **`ToMathlib/NumberTheory/FunctionField/Place.lean`** — `Place`, its `SetLike` instance,
   `toSubalgebra`, `mem_of_isIntegral`, `exists_valuationSubringAtPrime_eq` (the bridge to 1),
   `ofHeightOneSpectrum` with `equivHeightOneSpectrum :
   HeightOneSpectrum B ≃ {p : Place k F // B ≤ p.toSubalgebra}`, the two-chart cover
   `chart_le_or_chart_inv_le`, and the two theorems that need `t` transcendental,
   `exists_isDedekindDomain_le` and `isDiscreteValuationRing`.

4–6. Three small modules for what those proofs needed and nothing more:
   `ToMathlib/RingTheory/IntegralClosure/IsIntegral/Basic.lean`
   (`IsIntegral.of_algebraMap_comp_eq`, `IsIntegral.mono`),
   `ToMathlib/RingTheory/Algebraic/Basic.lean` (`Transcendental.inv_iff`) and
   `ToMathlib/FieldTheory/IntermediateField/Adjoin/Defs.lean`
   (`IntermediateField.adjoin_simple_inv : F⟮x⁻¹⟯ = F⟮x⟯`, which is why every statement here
   carries hypotheses on `t` only and none on `t⁻¹`).

### What compiled, and what was checked

`lake build` completes (3957 jobs) with the single expected warning
`HeltonVinnikov/Hanselka.lean:95:8: declaration uses 'sorry'`. `#print axioms` on each of
`exists_valuationSubringAtPrime_eq`, `valuationSubringAtPrimeEquiv`, `isDedekindDomain_chart`,
`isFractionRing_chart`, `Place.exists_isDedekindDomain_le` and `Place.isDiscreteValuationRing`
gives `[propext, Classical.choice, Quot.sound]`.

Beyond the axiom audit the hypotheses were checked to be **satisfiable**, which a pile of
instance arguments otherwise might not be: over `RatFunc K` for a generic `[Field K] [CharZero K]`
with `t = RatFunc.X`, `Transcendental K X` is `RatFunc.transcendental_X`, `K⟮X⟯ = ⊤` is
`RatFunc.adjoin_X`, and then `isDedekindDomain_chart`, `isFractionRing_chart` and
`∀ p : Place K (RatFunc K), IsDiscreteValuationRing p.asValuationSubring` all elaborate. (The
same check over `ℚ` fails on an instance diamond, see the traps below.)

### Open `sorry`s

One, unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` in `HeltonVinnikov/Hanselka.lean`.
Nothing this session touches the chain that consumes it.

### Dead ends and rejected routes

* **Do not encode the place set as a disjoint union of two `HeightOneSpectrum`s** (the plan's
  own wording). It is choice-dependent, and the degree-zero theorem needs the chart cut out by
  the function `f` under consideration, not by a fixed coordinate.
* **Do not prove the chart is Dedekind through `k[X]` and `RatFunc k`.** Drafted, then dropped
  for the `algebraAdjoinAdjoin` route above; the `k[X]` route needs two non-canonical `Algebra`
  instances on `F`, a transport of `FiniteDimensional` and an identification of carriers.
* A Lefschetz-principle route to Theorem 4.1 itself (descend to a countable algebraically
  closed subfield, embed in `ℂ`, use `Pic⁰ ≅ ℂ^g/Λ`) was considered and rejected on paper: it
  needs base change of class groups along field extensions in both directions and the whole
  analytic theory of Riemann surfaces, which is far worse than Riemann–Roch.
* `exact?` confirmed Mathlib has no monotonicity of `IsIntegral` in a subalgebra base, and
  `infer_instance` confirmed it has no `IsDiscreteValuationRing` instance on
  `valuationSubringAtPrime`; both are now in `ToMathlib/`.

### Mathlib names searched for

**Found and used** (none of it rebuilt): `IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime`
with its `IsDedekindDomain`/`Ring.KrullDimLE 1`/`IsLocalization` instances,
`valuationSubringAtPrime_eq_valuationSubring`, `exists_primeCompl_mul_eq_of_integer`,
`eq_of_valuation_isEquiv_valuation`; `ValuationSubring.eq_of_le_of_ne_top`, `mem_or_inv_mem`,
`mem_nonunits_iff_or`, `coe_mem_nonunits_iff`; `IsIntegrallyClosed V` for a valuation subring
and `IsIntegrallyClosed.isIntegral_iff`; `IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain`;
`IsFractionRing.div_surjective`; `RingHom.codRestrict`; `IsIntegral.map_of_comp_eq`;
`Subalgebra.inclusion`; `Polynomial.algEquivOfTranscendental`; `IsPrincipalIdealRing.of_surjective`
and `IsPrincipalIdealRing.isDedekindDomain`; the scoped instances of
`IntermediateField.algebraAdjoinAdjoin`; `integralClosure.isDedekindDomain` and
`integralClosure.isFractionRing_of_finite_extension`; `IsAlgebraic.inv_iff`;
`adjoin_simple_le_iff`, `mem_adjoin_simple_self`; `RatFunc.transcendental_X`, `RatFunc.adjoin_X`,
`Module.Finite.top_left`; and, for the next part, `Ideal.sum_ramification_inertia`.

**Found and *not* needed**, recorded so they are not chased again:
`RatFunc.algEquivOfTranscendental`, `Valuation.transcendental_of_ne_one` (the route that would
have needed them was dropped), `LocalSubring.exists_le_valuationSubring`,
`ValuationSubring.primeSpectrumEquiv`.

**Missing**: Riemann–Roch, genus, the Picard group of a scheme, symmetric powers of a scheme,
Jacobians, abelian varieties; `Transcendental.inv_iff`, `IntermediateField.adjoin_simple_inv`,
monotonicity of `IsIntegral` in the base, the `IsDiscreteValuationRing` instance on
`valuationSubringAtPrime`, and the identification of the valuation subrings over a Dedekind
domain with its height-one primes (the last five now in `ToMathlib/`).

### Traps met (all added to `.claude/mathlib-pitfalls.md`)

`SetLike`'s field is `coe_injective`, not the deprecated `coe_injective'`, and its
strict-implicit binders defeat `rintro` where a term-level `fun p q h ↦ …` works;
`IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain` takes the base ring
explicitly and first; a `def` mentioning `valuationSubringAtPrime` must be `noncomputable`;
`inv_inv x ▸ h` rewrote inside the goal's `F⟮x⁻¹⟯` (the motive hazard in `▸` form — `simpa` is
the fix); `Algebra ℚ (RatFunc ℚ)` resolves to `DivisionRing.toRatAlgebra` rather than
`RatFunc.instAlgebraOfPolynomial`, so a sanity check must be run over a generic field; a scratch
file importing only `ToMathlib` does not see `RatFunc.adjoin_X`.

### Book and bookkeeping

`papers/chapter-A/section-1/subsection-3.tex` gained six rows (all tagged `ms:hv-hanselka`);
`papers/chapter-2/section-1/subsection-4.tex`'s census paragraph was extended and rewrapped, and
`records/20260922_013530` added to `ms:tomathlib`'s session list, which had been missed;
`papers/chapter-A/section-2/subsection-1.tex` went to one hundred modules, three hundred and
fifty-two lemmas and twenty-five definitions; and `papers/chapter-15/section-1/subsection-3.tex`
(`ssec:outlook-hv`), which already named this as the useful intermediate target, gained a
paragraph "What has been built towards it". `make` passes all four guards; pages 32, 195,
213, 214 and 217 were rendered at 400 dpi and read. `.claude/library-rules.md` (counts, the
counting convention for definitions, and the new directory entries),
`.claude/helton-vinnikov.md` (a new "M2, part 1" section with the design decisions to keep) and
`.claude/mathlib-pitfalls.md` were updated.

**No milestone box was added to chapter 14.** The programme M1–M7 is still in flux — M2 alone is
at least two sessions — and a box is owed only when the shape of the chain is settled.

### Not done

The rest of M2: the order function `ord_p : F → ℤ` of a place, the divisor group, the degree,
the finiteness of the pole set of an `f` (the poles are the height-one primes of
`chart k f⁻¹` containing `f⁻¹`, hence finite), `deg div f = 0` by
`Ideal.sum_ramification_inertia` on the charts of `f` and `f⁻¹`, and then `Pic`, `Pic⁰` and
`ClassGroup R ≅ Pic(X)/⟨S⟩`. Nothing yet connects this development to the ring `R` of
`classGroup_exists_pow_eq`; that connection needs `F = FractionRing R` to be a function field
of one variable, which is Noether normalization for a one-dimensional finitely generated
`k`-algebra.

## Follow-up prompt — M2, part 2: the order function and divisors

> Please continue the next work.

(Sent after the conversation was compacted, so this is the same session; the previous section's
"Not done" list is the agenda.)

### What this part delivers

The order function `ord_p : F → ℤ` of a place, the finiteness of the set of zeros and poles of a
function, the divisor group, the divisor of a function, the principal divisors, the degree of a
place and the degree of a divisor. What is left of M2 is `deg (divisor x) = 0` and then `Pic`,
`Pic⁰` and the comparison with `ClassGroup R`. The `sorry` is untouched; the package still has
exactly one.

### The two design questions, and how they were settled

**1. A class, after part 1 said no.** Part 1 recorded the decision *not* to introduce an "is a
function field" class, on the ground that the theorems could carry `Transcendental k t`,
`FiniteDimensional ↥k⟮t⟯ F` and `Algebra.IsSeparable ↥k⟮t⟯ F` for an explicit `t`. That is right
for theorems and wrong for *definitions*: `ord`, `divisor`, `Divisor.deg`, `Pic` are attached to
the function field as a whole, and a `t` in their binders would make them depend on a choice
(two `t`'s would give two provably-but-not-definitionally equal `ord`s, and `Divisor` itself
would carry `t`). The alternatives were a junk-value `dif` on
`IsDiscreteValuationRing ↥p.asValuationSubring` — which pushes the discharge into every
statement — or a class. The class is
`Algebra.IsFunctionField k F : ∃ t, Transcendental k t ∧ FiniteDimensional ↥k⟮t⟯ F ∧
Algebra.IsSeparable ↥k⟮t⟯ F`, a `Prop`, so the derived
`IsDiscreteValuationRing ↥p.asValuationSubring` instance carries no data and no diamond.
Mathlib's `FunctionField` is still not used, for part 1's reason: it is an `abbrev` for
`FiniteDimensional F⟮X⟯ K` and presupposes a chosen `Algebra F⟮X⟯ K`.
Separability is *in* the class because Mathlib has no Krull–Akizuki, so
`integralClosure.isDedekindDomain` — which wants `Algebra.IsSeparable` — is the only route to a
Dedekind chart. `Algebra.IsFunctionField k (RatFunc k)` is registered as an instance, so the
class is demonstrably non-vacuous inside the build rather than in a scratch file.

**2. The order function is Mathlib's, not a new one.** The first draft defined
`IsDiscreteValuationRing.ord A (x : K) : ℤ` as
`FractionalIdeal.count K (IsDiscreteValuationRing.maximalIdeal A) (spanSingleton A⁰ x)`, with a
full API, and it compiled. It was then **deleted**, because a grep for
`IsDiscreteValuationRing.maximalIdeal` outside its own file turned up
`Mathlib/RingTheory/OrderOfVanishing/`, which already has the order of vanishing:
`Ring.ord R x = Module.length R (R⧸(x))` in `ℕ∞`, `Ring.ordFrac R : K →*₀ ℤᵐ⁰` on the fraction
field, and `AlgebraicGeometry.Scheme.ord`, the `ℤ`-valued order on a scheme, which is `ordFrac`
of a stalk read through `WithZero.unzeroD`. A `count`-based `ord` would have been a fourth
presentation of one notion. `Ring.ordFracInt` performs Mathlib's own unwrapping at the ring
level, so `AlgebraicGeometry.Scheme.ord` is its special case. The rewrite was also shorter:
`ordFrac_eq_valuation_inv` plus `IsDiscreteValuationRing.exists_lift_of_le_one` prove
`0 ≤ ordFracInt R x ↔ x ∈ (algebraMap R K).range` in four lines, where the `count` version
needed `count_mono`, `count_self` and a unit argument.

### What was built (four new `ToMathlib/` modules, two extended)

- **`ToMathlib/NumberTheory/FunctionField/Defs.lean`** — the class `Algebra.IsFunctionField`,
  its constructor `of_transcendental`, and the instance for `RatFunc k`.
- **`ToMathlib/RingTheory/OrderOfVanishing/Noetherian.lean`** — `Ring.ordFracInt R (x : K) : ℤ`
  for a discrete valuation ring `R` with fraction field `K`, with `ordFracInt_eq_iff`,
  `le_ordFracInt_iff`, `ordFracInt_zero/one/mul/inv`, `ordFracInt_nonneg_iff`, `_neg_iff`,
  `_pos_iff`, `_eq_zero_iff` and `ordFracInt_algebraMap_eq_one` for a uniformizer. Destination
  `Mathlib/RingTheory/OrderOfVanishing/Noetherian.lean`; merge cost zero.
- **`ToMathlib/FieldTheory/SeparableDegree.lean`** — the instance
  `Algebra.IsSeparable ↥(⊤ : IntermediateField F E) E`, which Mathlib lacks; it is what the
  `RatFunc` instance needs after `RatFunc.adjoin_X`. Merge cost zero.
- **`ToMathlib/NumberTheory/FunctionField/Divisor.lean`** —
  `Place.mem_asIdeal_of_div_notMem`, `Place.finite_setOf_le_and_ord_ne_zero`,
  `Place.finite_setOf_ord_ne_zero`, `Divisor := Place k F →₀ ℤ`, `divisor k (x : F)` with
  `divisor_apply/zero/one/mul/inv/algebraMap`, `principalDivisors` as an `AddSubgroup`, and
  `Divisor.deg : Divisor k F →+ ℤ` via `Finsupp.liftAddHom`.
- **`Place.lean` extended** — the `Algebra k ↥p.asValuationSubring` and
  `IsScalarTower k ↥p.asValuationSubring F` instances, `mem_range_algebraMap_iff`,
  `Place.degree` (the residue degree over the constants), the `IsDiscreteValuationRing` instance
  under the class, `Place.ord` and its API. The two `ht`-parametrized theorems were renamed
  `exists_isDedekindDomain_le_of_transcendental` and
  `isDiscreteValuationRing_of_transcendental`, and class-based versions took their names.
- **`AdicValuation.lean` extended** — `inv_algebraMap_mem_valuationSubringAtPrime_iff`: for
  `r ≠ 0`, `(algebraMap R K r)⁻¹` lies in the localization at `v` exactly when `r ∉ v.asIdeal`.

The finiteness proof is worth recording because it **needs no comparison of `ord` with an ideal
multiplicity**. The useful form of the order is the pair `ord p x < 0 ↔ x ∉ p` and
`0 < ord p x ↔ x⁻¹ ∉ p`. Over a Dedekind chart `B` write `x = a / b`; if `x ∉ O_v` then
`b ∈ v.asIdeal`, since otherwise `b` is a unit of `O_v` and `x = a · b⁻¹ ∈ O_v`; symmetrically
`x⁻¹ ∉ O_v` forces `a ∈ v.asIdeal`. So the support of `divisor x` lies in the primes dividing
`(a)` or `(b)`, finite by `Ideal.finite_factors`, and the two charts of a separating element
cover the places.

### What compiled, and what was checked

`lake build` — 3969 jobs, successful, with the single expected warning
`HeltonVinnikov/Hanselka.lean:95:8: declaration uses 'sorry'`. `#print axioms` on
`Place.ord`, `Place.degree`, `Place.finite_setOf_ord_ne_zero`, `divisor`, `divisor_mul`,
`principalDivisors`, `Divisor.deg`, `Ring.ordFracInt_nonneg_iff`,
`IntermediateField.isSeparable_top_left` and
`HeightOneSpectrum.inv_algebraMap_mem_valuationSubringAtPrime_iff` gives
`[propext, Classical.choice, Quot.sound]` for every one. Satisfiability was checked as in part 1,
over `RatFunc K` for a generic `[Field K]`: `Algebra.IsFunctionField K (RatFunc K)` is found by
`infer_instance`, and `p.ord x`, `divisor K x` and `Divisor.deg (divisor K x)` all elaborate,
with `divisor K x p = p.ord x` closed by `simp`. `make` in `papers/` passes all four guards;
pages 32, 33, 196, 214, 215, 217 and 219 were rendered at 400 dpi and read.

### Open `sorry`s

One, unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` in `HeltonVinnikov/Hanselka.lean`.

### Dead ends and rejected routes

- **The `FractionalIdeal.count` definition of the order function** (above). It worked; it was
  deleted as a duplicate of `Ring.ordFrac`. The lesson is the one already in the rules: grep for
  the *notion*, not only for the name — the search that found it was for
  `IsDiscreteValuationRing.maximalIdeal`, not for "order of vanishing".
- **Defining the order with a junk `dif` on the DVR hypothesis**, to avoid a class. Rejected:
  every lemma would carry the discharge, and `divisor` could not be built as a `Finsupp` at all
  without the finiteness theorem, which needs the hypothesis anyway.
- **Threading `t` through the definitions.** Rejected: `Divisor` and `ord` would depend on a
  choice.
- **Proving `deg (divisor x) = 0` this session.** Not attempted past the point where the
  missing lemma became clear: it needs `Place.ord (ofHeightOneSpectrum v) y` to be the
  multiplicity of `v` in `(y)`, i.e. that localization does not change a multiplicity, which
  Mathlib does not have in any form (nor the alternative route, "two equivalent discrete
  valuations are equal": `Valuation.isEquiv_iff_valuationSubring` gets to equivalence and
  `eq_of_valuation_isEquiv_valuation` compares only two primes of one ring).

### Mathlib names searched for

Found and used: `Ring.ord`, `Ring.ordFrac`, `Ring.ordFrac_eq_valuation_inv`,
`Ring.ordFrac_irreducible`, `AlgebraicGeometry.Scheme.ord` (as the model),
`IsDiscreteValuationRing.maximalIdeal`, `IsDiscreteValuationRing.exists_lift_of_le_one`,
`IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring`,
`WithZero.toAdd_unzero_eq_iff`, `WithZero.le_unzero_iff`, `WithZero.unzeroD_eq_unzero`,
`toAdd_ofAdd`, `Multiplicative.toAdd_le`, `one_le_inv₀`, `Valuation.pos_iff`,
`IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem`, `valuation_le_one`,
`Ideal.finite_factors`, `Ideal.dvd_span_singleton`, `IsFractionRing.div_surjective`,
`Finsupp.ofSupportFinite`, `Finsupp.liftAddHom`, `AddMonoidHom.mulRight`,
`IsLocalRing.ResidueField.algebra`, `Algebra.IsSeparable.of_equiv_equiv`,
`IntermediateField.topEquiv`, `RatFunc.adjoin_X`, `RatFunc.transcendental_X`,
`Module.Finite.top_left`, `ValuationRing.isInteger_or_isInteger`, `IsUnit.exists_right_inv`.
Searched for and **missing**: Krull–Akizuki; localization-invariance of a multiplicity;
uniqueness of a normalized discrete valuation with a given valuation subring; a
`ℤ`-valued order of vanishing at the ring level (now `Ring.ordFracInt`); an
`Algebra.IsSeparable ↥⊤ E` instance; a "function field of one variable" property that does not
presuppose a chosen rational subfield.

### Traps met (all added to `.claude/mathlib-pitfalls.md`)

`ℤᵐ⁰` is scoped to `WithZero`; `(Multiplicative.ofAdd n : ℤᵐ⁰)` mis-elaborates `n`; `haveI` on
a `Prop` goal is now linted in favour of `have`; `Algebra.IsSeparable ↥k⟮t⟯ F` is not found from
`CharZero k` alone; `K⟮X⟯` inside `namespace RatFunc` means `RatFunc K`, not an intermediate
field; the implicit-argument metavariable trap again, in the form
`lemma v hb (by …)` with the numerator implicit; `Set.mem_setOf_eq` deprecated for
`Set.mem_ofPred_eq`; `Factorization.lean` does not import `AdicValuation.lean`.
One non-Mathlib trap, worth repeating: a Python `str.replace` that does not match is a **silent
no-op**, and one such edit went unnoticed until the build failed with "Unknown identifier" at
the use sites. Every scripted edit in this session asserts before writing.

### Book and bookkeeping

Appendix A.1.3 gained four rows and the `Place.lean` row was extended; the `ms:tomathlib` census
in chapter 2 and the A.2.1 census were rewritten; `ssec:outlook-hv` gained a paragraph on the
third session, ending with exactly which lemma is missing before the `sorry` can be restated.
The census was **recomputed from scratch** rather than incremented, and came out four lemmas and
two definitions above what the previous section had recorded; the counting convention and the
instruction to recompute are now spelled out in `.claude/library-rules.md`. Current figures: one
hundred and four modules, three hundred and eighty-eight lemmas, thirty-three definitions.

### Not done

`deg (divisor x) = 0`; `Pic`, `Pic⁰`; `ClassGroup R ≅ Pic(X)/⟨S⟩`; and the connection to the
ring `R` of `classGroup_exists_pow_eq`, which still needs `Frac R` to be a function field of one
variable — Noether normalization for a one-dimensional finitely generated `k`-algebra, not yet
searched for in Mathlib. No milestone box was added to chapter 14: M2 is not finished.

---

## Code review of the three parts

A `/code-review --fix` pass over the whole uncommitted diff. No correctness defect was found in
the Lean: `lake build` is clean (3969 jobs, the one expected `sorry` warning), every new
statement was re-derived by hand and is faithful, and `make` in `papers/` passes all four
guards. What it did change:

* **Reuse.** The three-line transport `k⟮t⁻¹⟯ = k⟮t⟯ ⟹ FiniteDimensional/IsSeparable` was
  duplicated in `Place.exists_isDedekindDomain_le_of_transcendental` and in
  `Place.finite_setOf_ord_ne_zero`. It is now done once, in `Chart.lean`, as
  `FunctionField.isFractionRing_chart_inv` and `FunctionField.isDedekindDomain_chart_inv`
  (which is also the pair every consumer of the two-chart cover actually wants);
  `Chart.lean` gained the two `ToMathlib` imports that move with them and `Place.lean` lost
  them. Lemma count: three hundred and eighty-eight → **three hundred and ninety**.
* **Simplification.** `Place.isDiscreteValuationRing` re-obtained the separating element instead
  of calling `Place.exists_isDedekindDomain_le`; the two were swapped so that it does, and the
  otherwise unexplained `have := hfin; have := hsep` idiom (which resets the local instance
  cache after `obtain`) now carries a comment. `Divisor.lean`'s `open IntermediateField` became
  dead with the refactor and was removed.
* **Bookkeeping that had been missed.** `README.md` still said `ToMathlib/`, **93 modules**; it
  is 104. (The book and `.claude/library-rules.md` were correct.)
* **Docstrings corrected.** `AdicValuation.lean` gave its merge insertion point as "just after
  `valuationSubringAtPrime_eq_valuationSubring`", which is *above*
  `exists_primeCompl_mul_eq_of_integer` (line 523 of the destination), the lemma
  `exists_valuationSubringAtPrime_eq` uses. `OrderOfVanishing/Noetherian.lean` said
  `AlgebraicGeometry.Scheme.ord` "is its special case"; it is the same unwrapping but is built
  from `Scheme.ordHom` with a `dif` on `coheight z = 1`, and nothing identifies the two — that
  is now stated as the merge-time opportunity it is. `FunctionField/Defs.lean` called itself
  "below `Chart.lean`"; they are siblings.
* **`.claude/` corrections.** `helton-vinnikov.md`'s "M2, part 1 — **design decisions to keep**"
  still listed "(ii) no new *is a function field* class", which part 2 reverses; a session
  reading top-down would have undone `Algebra.IsFunctionField`, so (ii) is now marked
  superseded. `library-rules.md` attributed the stale "352 lemmas / 25 definitions" figure to
  the second follow-up; it was the first's. `mathlib-pitfalls.md` stated
  `FunctionField.finiteDimensional_of_adjoin_transcendental` as
  `FiniteDimensional K⟮y⟯ K`; it is `FiniteDimensional F⟮y⟯ K`, constants first.
* **Book.** `ssec:outlook-hv` said "three sessions have landed"; they are three steps of one
  session, and a reader would have looked for two records that do not exist.

The review left two findings open; both were then settled.

* **`Place.mem_asIdeal_of_div_notMem`'s `hb : b ≠ 0` was removed.** The review reported it as
  removable but skipped it, on the ground that both call sites have the proof. The project rule
  is explicit — "before adding a hypothesis, check whether the statement is in fact true
  without it" (`.claude/mathematics.md`) — and it is not: at `b = 0` the quotient is `0`, which
  lies in every place, so `h` is already false. Three lines, and the statement is strictly more
  general.
* **`@[simp]` on `mem_valuationSubringAtPrime_iff` was kept, and the reason is on the record so
  that it is not raised again.** Mathlib marks the exactly analogous
  `Valuation.mem_valuationSubring_iff (x : K) : x ∈ v.valuationSubring ↔ v x ≤ 1` `@[simp]`
  (`Mathlib/RingTheory/Valuation/ValuationSubring.lean:447`), so "membership becomes a
  valuation inequality" *is* the chosen normal form upstream, and a `ToMathlib/` lemma destined
  for that theory should match it. The non-confluence with `Place.mem_asValuationSubring` is
  real but harmless: `Place` is this library's own wrapper, and if it ever bites, the attribute
  to reconsider is the one on the wrapper, not the one that agrees with Mathlib.

## Follow-up prompt — M2, part 3: the degree of a principal divisor, and M3 begun

> Now let's work on M3. Please take special care of the correctness of definitions and theorems
> along with code quality as the codebase is getting large.

M3 is Riemann–Roch. It cannot start until the theory of divisors is closed, and the previous
part had left `deg (divisor x) = 0` open, blocked on one missing Mathlib fact. So this part
proves that theorem — which finishes M2's mathematics — and then opens M3 with the definition
Riemann–Roch is about, the Riemann–Roch space of a divisor. `lake build` is clean (3977 jobs)
with the package's single `sorry` untouched, and `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for every new declaration.

### The blocker, and why it was not what the previous part thought

The previous part named the missing lemma as *the order function of a place, at a height-one
prime `v` of a chart, is the multiplicity of `v`* — "localization does not change a
multiplicity" — and recorded two untried routes, `Associates.count` on both sides and
`Module.length`. **Neither was needed, and neither is the right shape.** Unwinding the two
sides, both are `-log` of a valuation:

* `Ring.ordFracInt ↥O y` is `-log` of `(IsDiscreteValuationRing.maximalIdeal ↥O).valuation K y`,
  by Mathlib's `Ring.ordFrac_eq_valuation_inv`;
* the multiplicity of `v` in `(y)` is `-log` of `v.valuation K y`, by
  `HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity`.

So the statement is an *equality of two valuations of `K`*, not a comparison of two
multiplicities, and the two valuations have the same valuation subring — one by
`valuationSubringAtPrime_eq_valuationSubring`, the other by
`IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring`. Mathlib's
`Valuation.isEquiv_iff_valuationSubring` turns that into `Valuation.IsEquiv`, and what is
missing — and what is genuinely worth upstreaming — is the *normalization*:

> **`Valuation.eq_of_valuationSubring_eq`.** A surjective `ℤᵐ⁰`-valued valuation on a field is
> determined by its valuation subring, not merely up to equivalence.

Read additively through `WithZero.log`, the hypothesis says the two have the same nonnegative
cone; dividing by a power of a `w₁`-uniformizer shows `log ∘ w₂ = c · (log ∘ w₁)` for an
integer `c ≤ 0`; and surjectivity of `w₂` forces `c = -1`. Twenty lines, in
`ToMathlib/RingTheory/Valuation/Discrete/Basic.lean`, and it compiles against
`Mathlib.RingTheory.Valuation.Discrete.Basic` alone, so the merge costs nothing.

The consequence, `valuation_maximalIdeal_valuationSubringAtPrime`, **cannot go beside
`valuationSubringAtPrime` in `Mathlib/RingTheory/DedekindDomain/AdicValuation.lean`**: it
mentions `IsDiscreteValuationRing.maximalIdeal`, which is defined in
`Mathlib/RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean`, the file *above* it. It is
therefore in `ToMathlib/RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean`, and the
module docstring says why the path is not the one the statement would suggest.

### A code-quality find: `Ring.ordFracInt` should have been `WithZero.log`

`ℤᵐ⁰` has `WithZero.log` and `WithZero.exp` with a full API (`log_exp`, `exp_log`, `log_mul`,
`log_inv`, `log_zpow`, `exp_le_exp`, `log_le_log`, `le_log_iff_exp_le`, `log_le_iff_le_exp`),
and `WithZero.log` *is* the `unzeroD 1`-then-`toAdd` unwrapping that the previous part wrote by
hand, following `AlgebraicGeometry.Scheme.ord`. `ToMathlib/RingTheory/OrderOfVanishing/Noetherian.lean`
was rewritten onto it: `ordFracInt R x := (ordFrac R x).log`, with `ordFracInt_def` as the
defining equation and `ordFracInt_eq_neg_log_valuation` as the bridge to the adic valuation.
Every lemma in the file got shorter, `ordFracInt_inv` became unconditional, and
`ordFracInt_eq_unzero` — which existed only to perform the unwrapping — is gone. Two lemmas
were added: `ordFracInt_add`, the ultrametric inequality (from Mathlib's `ordFrac_add`), and
`ordFracInt_valuationSubringAtPrime`, the comparison above.

### `deg (divisor x) = 0`

The plan and the previous part both named `Ideal.sum_ramification_inertia` as the tool. The
theorem actually used is **`Ideal.sum_ramification_inertia_eq_finrank`**
(`Mathlib/RingTheory/RamificationInertia/Basic.lean`), which is stated for *any* finite flat
extension of a domain and already says `∑_q e_q f_q = finrank R S` — exactly the count wanted,
with no Dedekind bookkeeping. With `A = k[t] = Algebra.adjoin k {t}`, `B = chart k t` and
`p = (t)`:

* `finrank A B = [F : k(t)]` is `IsIntegralClosure.rank`, `A` being a principal ideal ring;
* `e_q` is the order of vanishing, by `IsDedekindDomain.ramificationIdx_eq_multiplicity` and
  the new `Place.ord_ofHeightOneSpectrum_algebraMap`;
* `f_q` is `Place.degree`, by `Ideal.inertiaDeg_eq_of_isMaximal`, the new
  `Place.degree_ofHeightOneSpectrum` (the residue field of a localization is the residue field
  of the prime, `IsLocalization.AtPrime.equivQuotMaximalIdeal`) and the tower
  `finrank k (B ⧸ q) = finrank k (A ⧸ p) · finrank (A ⧸ p) (B ⧸ q)` with
  `finrank k (A ⧸ p) = 1`;
* the index set is matched by `Finset.sum_bij`: a place with `ord_p t > 0` contains `t`, hence
  contains the whole chart (`chart_le`), hence is one of its primes, and that prime lies over
  `(t)` because `(t)` is maximal and the contraction is a proper ideal containing it.

The poles of `t` are the zeros of `t⁻¹`, and `k⟮t⁻¹⟯ = k⟮t⟯`, so the same number comes out and
the two halves cancel. **Stichtenoth's separate proof that the pole divisor has degree
`[F : k(x)]` (I.4.11) is not needed**, nor is his order of development: the degree theorem comes
before `ℓ(D)`, not after it.

`deg_divisor_of_transcendental` carries `FiniteDimensional ↥k⟮x⟯ F` and
`Algebra.IsSeparable ↥k⟮x⟯ F` as instance hypotheses; `divisor_eq_zero_of_isAlgebraic` handles
the constants (an algebraic element and its inverse are integral over `k`, so they lie in every
place); `deg_divisor` combines them under `[CharZero k]`.

### Removing the hypothesis the previous part expected to keep

The previous part recorded that for an arbitrary `x` the chart of `x` needs
`FiniteDimensional ↥k⟮x⟯ F`, which the class supplies only for its own separating element. That
is now proved in general:

> **`FiniteDimensional.adjoin_of_transcendental`.** If `F` is finite over `k⟮x⟯` for one
> transcendental `x`, it is finite over `k⟮y⟯` for every transcendental `y`.

This is Mathlib's own `FunctionField.finiteDimensional_of_adjoin_transcendental` with the chosen
copy of the rational function field removed from the statement; Mathlib's proof — `y` is
algebraic over `k⟮x⟯`, so `x` is algebraic over `k⟮y⟯` (`IsAlgebraic.adjoin_singleton`), so
`k⟮y⟯⟮x⟯` is finite over `k⟮y⟯` and `F` over it (`adjoin_simple_comm`) — goes through verbatim.
It is in `ToMathlib/NumberTheory/FunctionField.lean`, compiles against
`Mathlib.NumberTheory.FunctionField` alone, and makes Mathlib's lemma the case `x = X`.
`Algebra.IsFunctionField.finiteDimensional_adjoin` and `.isSeparable_adjoin` are the class-level
corollaries; the second is what `[CharZero k]` buys, and it is the only place characteristic
zero is used, because Mathlib has neither F. K. Schmidt's theorem nor Krull–Akizuki.

### M3, first step: the Riemann–Roch space

`ToMathlib/NumberTheory/FunctionField/RiemannRoch.lean` defines `riemannRochSpace k D` as a
`Submodule k F`, following Stichtenoth I.4.4: `x = 0 ∨ ∀ p, 0 ≤ ord_p x + D p`. **The `x = 0`
disjunct is not decoration** — the inequality fails at `x = 0` wherever `D` is negative, so a
plain `∀` would not contain `0` and would not be a subspace. Closure under addition is the
ultrametric inequality `Place.ord_add`; under scalars it is `ord_algebraMap`. With it:
`riemannRochSpace_mono`, and `riemannRochSpace_eq_bot_of_deg_neg`, the first consumer of
`deg_divisor`.

### What was built

Four new `ToMathlib/` modules and five extended:

* new `RingTheory/Valuation/Discrete/Basic.lean` — `Valuation.eq_of_forall_le_one_iff`,
  `eq_of_valuationSubring_eq`;
* new `RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean` —
  `IsDiscreteValuationRing.valuationSubring_valuation_maximalIdeal`,
  `HeightOneSpectrum.valuation_maximalIdeal_valuationSubringAtPrime`;
* new `NumberTheory/FunctionField.lean` — `FiniteDimensional.adjoin_of_transcendental`;
* new `NumberTheory/FunctionField/RiemannRoch.lean` — `riemannRochSpace` and its three lemmas;
* `RingTheory/OrderOfVanishing/Noetherian.lean` — rewritten onto `WithZero.log`, plus
  `ordFracInt_add` and `ordFracInt_valuationSubringAtPrime`;
* `RingTheory/DedekindDomain/AdicValuation.lean` — `residueFieldEquivQuotient`;
* `NumberTheory/FunctionField/Defs.lean` — `IsFunctionField.finiteDimensional_adjoin`,
  `.isSeparable_adjoin`;
* `NumberTheory/FunctionField/Chart.lean` — the AKLB structure of a chart over `k[t]` (the
  `Algebra`, `IsScalarTower`, `IsIntegralClosure`, `Algebra.IsIntegral` and `FaithfulSMul`
  instances, which instance search does not find through the definition of `chart`), the
  origin `adjoinOrigin k t = (t)` with `irreducible_adjoinGen`, `isMaximal_adjoinOrigin`,
  `finrank_quotient_adjoinOrigin` and `ne_bot_of_mem_primesOver`, and
  `module_finite_chart`, `isTorsionFree_chart`, `module_free_chart`, `finrank_chart`;
* `NumberTheory/FunctionField/Place.lean` — `ord_add`, `ord_ofHeightOneSpectrum`,
  `ord_ofHeightOneSpectrum_algebraMap`, `ord_pos_iff_mem_asIdeal`,
  `degree_ofHeightOneSpectrum`;
* `NumberTheory/FunctionField/Divisor.lean` — `heightOneSpectrumOfPrimesOver`,
  `sum_ord_mul_degree_eq_finrank`, `deg_divisor_of_transcendental`,
  `divisor_eq_zero_of_isAlgebraic`, `deg_divisor`.

### What compiled, and what was checked

* `lake build`: "Build completed successfully (3977 jobs)", one warning, the package's
  documented `sorry` at `HeltonVinnikov/Hanselka.lean:95`.
* `#print axioms` on `deg_divisor`, `deg_divisor_of_transcendental`,
  `sum_ord_mul_degree_eq_finrank`, `divisor_eq_zero_of_isAlgebraic`,
  `Valuation.eq_of_valuationSubring_eq`, `valuation_maximalIdeal_valuationSubringAtPrime`,
  `Ring.ordFracInt_valuationSubringAtPrime`, `FiniteDimensional.adjoin_of_transcendental` and
  `Algebra.IsFunctionField.finiteDimensional_adjoin`: `[propext, Classical.choice, Quot.sound]`
  for all nine.
* **Merge costs verified mechanically**, not asserted: each new module was compiled against
  exactly the Mathlib file its docstring names as the destination (and, where it has one, the
  `ToMathlib/` file whose own destination the target imports). `Valuation/Discrete/Basic.lean`
  against `Mathlib.RingTheory.Valuation.Discrete.Basic`, `NumberTheory/FunctionField.lean`
  against `Mathlib.NumberTheory.FunctionField`, the `residueFieldEquivQuotient` block against
  `Mathlib.RingTheory.DedekindDomain.AdicValuation`. Three other candidate destinations were
  tried and rejected for `adjoin_of_transcendental`
  (`RingTheory.AlgebraicIndependent.AlgebraicClosure`,
  `FieldTheory.IntermediateField.Adjoin.Algebra`, `RingTheory.Adjoin.Polynomial.Bivariate`):
  each is missing one of the two halves of the proof.
* Census recomputed mechanically (not incremented): 108 modules, 426 lemmas, 39 definitions;
  36 `ToMathlib` modules imported by `FiniteFreeCurves/`, unchanged.
* `make` in `papers/`: all four guards pass; pages 25, 188, 189, 207, 210 and 211 rendered at
  400 dpi and read.

### Open `sorry`s

One, unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:95`).

### Dead ends and traps

* **`Algebra.finrank_eq_of_equiv_equiv` fixes its target ring from the equivalence, not from
  the goal.** Written as `(… ).symm` it searched for `Algebra k (ResidueField ↥(v.valuationSubringAtPrime F))`,
  which does not exist — the only such instance is `Place.instAlgebra`, at the
  `p.asValuationSubring` spelling. `change` to the goal's spelling, then `symm`, then `exact`,
  and the defeq is checked instead of searched for.
* **`rw [show t = algebraMap ↥(chart k t) F (chartGen k t) from rfl]`** rewrites the `t` inside
  `chart k t` (the recorded motive hazard) and, at these rings, makes `isDefEq` diverge at two
  hundred thousand heartbeats. Rewriting the *lemma* instead
  (`rw [algebraMap_chartGen] at hord`) is instant.
* A first attempt at `finrank_quotient_adjoinOrigin` went through `k[X] ⧸ (X) ≃ₐ[k] k`; there
  is no such lemma in Mathlib, and the direct route — every element of `k[t]` is congruent to a
  constant modulo `t`, by `Polynomial.X_dvd_sub_C` — is shorter than transporting one.
* `lia` cannot prove `a = -b * c` from `a + b * c = 0`: the product of two atoms is nonlinear.
  `eq_neg_of_add_eq_zero_left` with `neg_mul` needs no tactic at all, and unlike
  `linear_combination` it is available in the low `Valuation` files.
* `positivity` appeared to prove `0 ≤ (divisor k x + D) p * ↑p.degree` from a hypothesis about
  `p.ord x + D p`; since the two are only *definitionally* equal and the first factor is not
  nonnegative in general, the step was replaced by an explicit
  `mul_nonneg ?_ (Int.natCast_nonneg _)` rather than left to depend on how `positivity` scrapes
  the context.
* The two quotient rings make instance search slow enough to need
  `set_option synthInstance.maxHeartbeats 400000` and
  `attribute [local instance] Ideal.Quotient.field`, exactly as Mathlib's own
  `Ideal.inertiaDeg_eq_of_isMaximal` does.

All of these are in `.claude/mathlib-pitfalls.md`.

### Book and bookkeeping

* `papers/chapter-A/section-1/subsection-3.tex`: four new rows (the two `Valuation/Discrete/`
  modules, `NumberTheory/FunctionField.lean`, `RiemannRoch.lean`) and four rows extended.
* `papers/chapter-2/section-1/subsection-4.tex`: the `ms:tomathlib` census paragraph gained the
  fourth step and the new figures.
* `papers/chapter-A/section-2/subsection-1.tex`: prose and table row.
* `papers/chapter-15/section-1/subsection-3.tex` (`ssec:outlook-hv`): the fourth step written
  up for the reader — why the comparison turned out to be a statement about valuations, and
  what Riemann–Roch still needs.
* `README.md`: 104 → 108 modules.
* `.claude/library-rules.md` (census and directory census), `.claude/helton-vinnikov.md` (M2
  part 3 and M3), `.claude/mathlib-pitfalls.md` (a new segment).
* One rendering defect found and fixed by reading the page: `\lean{}` is `\path`, so the
  underscores in `\lean{Ideal.sum\_ramification\_inertia\_eq\_finrank}` printed literally.

### Not done

* No milestone box in chapter 14 yet: M2 is complete but the `sorry` has not moved, and the box
  is for the statement that replaces it.
* `ℓ(D) = finrank k (riemannRochSpace k D)` and its finiteness; Riemann's inequality; the genus;
  duality. That is the rest of M3, and it is the largest single deliverable of the programme.
* `L(0) = ` the constants. It needs "a transcendental element has a pole", which is now cheap —
  apply `sum_ord_mul_degree_eq_finrank` to `x⁻¹` and note `[F : k(x)] ≠ 0` — but the statement
  wants the field of constants, i.e. the algebraic closure of `k` in `F`, and the clean
  hypothesis for Riemann–Roch is that `k` be algebraically closed in `F`. That design decision
  is deliberately left for the session that needs it.
* `deg_divisor` outside characteristic zero. It needs a separating element at an arbitrary `x`
  (F. K. Schmidt) or Krull–Akizuki; neither is in Mathlib, and the general-hypothesis form
  `deg_divisor_of_transcendental` is available meanwhile.

---

## Follow-up prompt — M3, part 2: `ℓ(D)` and its finiteness

> Please continue with M3.

### What was asked, and what this part delivers

M3 is Riemann–Roch. The previous part had left it with a definition only. This part proves the
two statements that make the definition usable, Stichtenoth I.4.8 and I.4.9:

- **every Riemann–Roch space is finite-dimensional**, and
- **`ℓ(D') ≤ ℓ(D) + deg D' − deg D` whenever `D ≤ D'`**,

together with the two facts they rest on and which are theorems in their own right: **a place
has finite (and positive) degree**, and **`L(0)` is the field of constants, which is finite over
`k`**. It adds **no new module**: everything landed in five existing files.

`lake build` is clean (3977 jobs) with the single expected warning
`HeltonVinnikov/Hanselka.lean:95:8: declaration uses 'sorry'`, and `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for every new declaration.

### The shape of the argument

The classical route is: `L(D+P)/L(D)` embeds in the residue field of `P`, so `ℓ` grows by at
most `deg P` per place; `L(0)` is the constants; induct. Three things have to be supplied
before any of that is meaningful in Lean, and the first was the one the plan had not
anticipated.

**1. A place has finite degree, and the tool is Zariski's lemma, which Mathlib has.**
`Place.degree` is `Module.finrank k (ResidueField ↥p.asValuationSubring)`, which is `0` when the
extension is infinite, so "the degree is finite" is not vacuous bookkeeping — the whole
induction needs `0 < p.degree`. The proof: every place contains one of the two charts of the
separating element (`Place.chart_le_or_chart_inv_le`), so it is `ofHeightOneSpectrum v` for a
height-one prime `v` of that chart; the residue field is then `B ⧸ v.asIdeal`; and `B` is a
finitely generated `k`-algebra, because it is a finite module over `k[t]`
(`module_finite_chart`) and `k[t]` is generated by one element
(`Algebra.FiniteType.adjoin_of_finite`). A field that is a finitely generated algebra over a
field is finite over it — that is Zariski's lemma, and it is
`finite_of_finite_type_of_isJacobsonRing` in `Mathlib/RingTheory/Jacobson/Ring.lean`, tagged
`@[stacks 0CY7]`, with a field Jacobson through `IsArtinianRing`.

The *same* lemma, in its subfield form `finite_of_algHom_finiteType_of_isJacobsonRing`, gives
`FunctionField.finiteDimensional_algebraicClosure`: the elements of `F` algebraic over `k` lie
in every chart (`algebraicClosure_le_chart`, one application of `IsIntegral.tower_top`), so the
field of constants is a subfield of a finitely generated `k`-algebra, hence finite over `k`.

A first plan for the residue field went the other way — `finrank k (B/v) = finrank k (k[t]/m) ·
finrank (k[t]/m) (B/v)` — and was abandoned: it needs the prime to lie over a *known* maximal
ideal of `k[t]`, which is true only for the primes over the origin, and it does not give the
field of constants at all.

**2. `L(0)` is the field of constants** (`riemannRochSpace_zero`), stated with Mathlib's
relative algebraic closure `algebraicClosure k F : IntermediateField k F`. One inclusion is
`Place.ord_eq_zero_of_isAlgebraic`, moved down from `Divisor.lean` where it had been inlined.
The other is `isAlgebraic_of_forall_ord_nonneg`, "a function with no poles is a constant", and
it is the only statement of this part that carries `[CharZero k]`: it goes through
`exists_ord_neg_of_transcendental`, which gets a pole of `x` as a zero of `x⁻¹` from
`sum_ord_mul_degree_eq_finrank` (the zeros of `x⁻¹` are counted by `[F : k(x⁻¹)] = [F : k(x)]`,
which is nonzero), and that needs the chart of `x⁻¹` to be a Dedekind domain, i.e. `x`
separating. This is exactly the hypothesis `deg_divisor` carries and for exactly the same
reason; outside characteristic zero it needs F. K. Schmidt's theorem, which Mathlib has not.
As a by-product, `Nonempty (Place k F)` is now an instance — the separating element has a zero.

**3. Adding one place costs at most its degree**
(`finiteDimensional_and_riemannRochDim_le_add_single`). Pick `u` with `ord_p u = D p + 1`
(`Place.exists_ord_eq`, the powers of a uniformizer, from the new `Ring.exists_ordFracInt_eq`).
Then `x ↦ residue_p (u · x)` is a `k`-linear map `L(D + p) → k(p)`; its kernel is `L(D)`,
because `residue_p y = 0` says `y = 0` or `ord_p y > 0` (`Place.residue_eq_zero_iff`, from the
new `Ring.ordFracInt_algebraMap_pos_iff`), and the conditions at the other places are unchanged.
Finite-dimensionality of the *source* is then not an assumption but a conclusion:
`LinearMap.quotKerEquivRange` plus `Module.Finite.of_submodule_quotient` builds it out of
`FiniteDimensional k ↥(ker φ) = FiniteDimensional k ↥(L(D))` (transported by
`Submodule.comapSubtypeEquivOfLe`) and the finiteness of the residue field. The bound is then
rank–nullity, `LinearMap.finrank_range_add_finrank_ker`.

**4. The induction is on `deg (D' − D)`, not on a `Finsupp` size.** This is the simplification
worth keeping. The obvious measure, `∑ ((D' − D) q).toNat`, needs a `Finsupp`-level lemma
("removing one place drops the measure by one") with `Finset.sum_of_support_subset` and
`Finset.add_sum_erase` — a dozen lines of bookkeeping in a file that should not contain it.
But *every place has positive degree*, so `deg (D' − D)` is itself a nonnegative integer that
drops by `deg p ≥ 1` at each step. Two divisor-level lemmas make that work, and both belong in
`Divisor.lean` anyway: `Divisor.deg_nonneg` (an effective divisor has nonnegative degree) and
`Divisor.eq_zero_of_nonneg_of_deg_nonpos` (an effective divisor of degree `≤ 0` is zero, by
`Finset.single_le_sum` against a single positive term). Ordinary induction on
`(deg (E − D)).toNat ≤ n` finishes it. The general case reduces to the effective one through
the positive part `D.mapRange (fun n ↦ max n 0)`.

### The instance that had to change

`Place.instAlgebra` was `((algebraMap k F).codRestrict p.asValuationSubring _).toAlgebra`, whose
`smul` is `algebraMap c * x`. That is *equal* to the restriction of the action of `k` on `F`
but not *definitionally* equal to it, and the whole of step 3 needs the two to coincide: the map
is built as `LinearMap.restrict` into `Subalgebra.toSubmodule p.toSubalgebra` and then composed
with a map out of `↥p.asValuationSubring`, and the composite does not typecheck when the module
structures differ. The failure is opaque — Lean prints two `LinearMap` types identical except
for their `AddCommMonoid` and `Module` arguments — and a type ascription does not repair it.
The instance is now `inferInstanceAs (Algebra k ↥p.toSubalgebra)`, the canonical subalgebra one,
whose `smul` *is* the restriction; every earlier proof in `Place.lean` and `Divisor.lean` went
through unchanged, and `Place.residueFieldAlgEquiv` (below) now works by `rfl`.

### What landed where

- `ToMathlib/RingTheory/OrderOfVanishing/Noetherian.lean`: `ordFracInt_zpow`,
  `exists_ordFracInt_eq` (the order is onto `ℤ`), `ordFracInt_algebraMap_eq_zero_iff` (order
  zero iff a unit, via Mathlib's `isUnit_iff_ordFrac_one_of_isDiscreteValuationRing`) and
  `ordFracInt_algebraMap_pos_iff` (positive iff in the maximal ideal).
- `ToMathlib/NumberTheory/FunctionField/Chart.lean`: `algebraicClosure_le_chart`,
  `finiteType_chart`, `finiteType_chart_inv`,
  `finiteDimensional_algebraicClosure_of_transcendental`.
- `ToMathlib/NumberTheory/FunctionField/Place.lean`: the new `instAlgebra`;
  `residueFieldAlgEquiv` (the residue field of a place of a height-one prime *is* the residue
  field of the prime, as a `k`-algebra — `degree_ofHeightOneSpectrum` is now one line from it,
  replacing an `Algebra.finrank_eq_of_equiv_equiv` with a `change`/`symm` dance);
  `finiteDimensional_residueField_ofHeightOneSpectrum`, `finiteDimensional_residueField`,
  `degree_pos`, `degree_ne_zero`; `ord_eq_zero_of_isAlgebraic`, `exists_ord_eq`,
  `residue_eq_zero_iff`. `exists_isDedekindDomain_le(_of_transcendental)` now also delivers
  `Algebra.FiniteType k B`, which is what the two-chart cover has to carry for Zariski's lemma.
- `ToMathlib/NumberTheory/FunctionField/Divisor.lean`: `Divisor.deg_single`,
  `exists_ord_pos_of_transcendental`, `exists_ord_neg_of_transcendental`,
  `isAlgebraic_of_forall_ord_nonneg`, `instance : Nonempty (Place k F)`, `Divisor.deg_nonneg`,
  `Divisor.eq_zero_of_nonneg_of_deg_nonpos`; `divisor_eq_zero_of_isAlgebraic` is now two lines
  over `Place.ord_eq_zero_of_isAlgebraic`.
- `ToMathlib/NumberTheory/FunctionField/RiemannRoch.lean`: `riemannRochDim` and
  `riemannRochDim_def`; `finiteDimensional_algebraicClosure`, `riemannRochSpace_zero`,
  `finiteDimensional_riemannRochSpace_zero`;
  `finiteDimensional_and_riemannRochDim_le_add_single`,
  `finiteDimensional_and_riemannRochDim_le_of_le`; and the user-facing
  `finiteDimensional_riemannRochSpace` (an instance), `riemannRochDim_le_of_le`,
  `riemannRochDim_mono`, `riemannRochDim_eq_zero_of_deg_neg`, `riemannRochDim_zero`,
  `riemannRochDim_zero_eq_one` (the `IsAlgClosed k` case).

### Mathlib names found, and traps

Found and used, none of them rebuilt: `finite_of_finite_type_of_isJacobsonRing` and
`finite_of_algHom_finiteType_of_isJacobsonRing` (Zariski's lemma and its subfield form),
`Algebra.FiniteType.adjoin_of_finite`, `Algebra.FiniteType.trans`,
`Algebra.FiniteType.of_surjective`, `algebraicClosure` with `mem_algebraicClosure_iff'`,
`IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic`, `IntermediateField.finrank_bot`,
`Module.Finite.of_submodule_quotient`, `Module.Finite.of_exact`, `Module.Finite.equiv`,
`Submodule.comapSubtypeEquivOfLe`, `LinearMap.quotKerEquivRange`,
`LinearMap.finrank_range_add_finrank_ker`, `Submodule.finrank_le`, `Submodule.finrank_mono`,
`Submodule.finiteDimensional_of_le`, `Module.finrank_pos`, `LinearMap.mulLeft`,
`LinearMap.restrict`, `Ideal.Quotient.mkₐ`, `IsLocalRing.residue_eq_zero_iff`,
`IsDiscreteValuationRing.exists_irreducible`, `Ring.isUnit_iff_ordFrac_one_of_isDiscreteValuationRing`,
`WithZero.log_zpow`, `Finsupp.le_def`, `Finsupp.support_nonempty_iff`,
`Finset.filter_false_of_mem`, `Finset.single_le_sum`, `Int.toNat_eq_zero`.

Traps paid for, all now in `.claude/mathlib-pitfalls.md`:

- `finite_of_finite_type_of_isJacobsonRing k _` with the ring left as `_` reports an instance
  mismatch (`Field`-derived versus `CommRing`-derived `Semiring`) instead of unifying; name the
  ring, and bring the `Field` in with `attribute [local instance] Ideal.Quotient.field in`
  rather than a `have`, which forgets the body that makes the defeq work.
- the `codRestrict` algebra instance, above.
- `ring` does not work on a `Finsupp`; `abel` does.
- `zsmul_eq_mul` leaves `↑n * …`, needing `Int.cast_id`.
- `(D + Finsupp.single p 1) p` does not elaborate without ascribing the sum to `Divisor k F`
  ("Function expected at `D + Finsupp.single p 1`").
- `push Not` turns `¬ 0 < x` straight into `x ≤ 0`, so a following `le_of_not_gt` mismatches.
- `simp` reduces the goal `0 ≤ max (D q) 0` to `0 ≤ D q`; use `le_max_right`.
- `Finsupp.mapRange (fun n ↦ max n 0) (max_self 0)` fails on the numeral; write
  `(fun n : ℤ ↦ max n 0)` and bind the proof to a `have` so both occurrences agree.
- `Place.ext hv` needs its expected type supplied.
- `simpa using p.asValuationSubring.zero_mem` simplifies the *hypothesis* to `True` and leaves
  the goal open; `rw [mul_zero]; exact …` is what works.

### Dead ends

- **The `Finsupp`-size measure for the induction.** Drafted, then dropped for the degree
  measure (see above). Nothing was lost: `Divisor.deg_nonneg` and
  `Divisor.eq_zero_of_nonneg_of_deg_nonpos` are useful on their own and the degree measure needs
  no `Finsupp` lemma at all.
- **The `finrank_mul_finrank` route to the residue field.** Dropped for Zariski's lemma.
- **Putting the constants lemma in `Defs.lean`.** It would have made `Defs.lean` import
  `Chart.lean`, which the two files' docstrings say they do not; the chart-level statement is in
  `Chart.lean` and the `IsFunctionField` corollary is in `RiemannRoch.lean`, where `ℓ(0)` is.

### Open `sorry`s

Unchanged: one, `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:95`).
Nothing in this part touches it.

### Book and bookkeeping

Census recomputed, not incremented: **108 modules, 457 lemmas, 41 definitions** (was
108/426/39; no new module this time). Updated in `.claude/library-rules.md`,
`papers/chapter-2/section-1/subsection-4.tex` and `papers/chapter-A/section-2/subsection-1.tex`;
`README.md` needed no change. The five changed file-table rows of
`papers/chapter-A/section-1/subsection-3.tex` were extended, the `ms:tomathlib` paragraph of
chapter 2 gained the fifth step, and `ssec:outlook-hv`
(`papers/chapter-15/section-1/subsection-3.tex`) now states the three facts the finiteness rests
on and what Riemann–Roch still needs. `.claude/helton-vinnikov.md` gained an "M3, part 2"
section and `.claude/mathlib-pitfalls.md` a new paragraph. `make` in `papers/` passes all four
guards; pages 25, 189, 208 and 212 of the PDF were rendered at 400 dpi and read, with no
defect found.

### What M3 still needs

Riemann's inequality and the genus, then duality far enough for `ℓ(D) = deg D + 1 − g` when
`deg D ≥ 2g − 1`, which is the form M4's dimension count uses. The standard route to Riemann's
inequality fixes a transcendental `x`, takes `B` its pole divisor (of degree `[F : k(x)]`),
bounds `ℓ(rB)` below using a `k(x)`-basis of `F` chosen inside a chart, and then dominates an
arbitrary divisor by one of the form `rB − A` with `A` effective.

## Follow-up prompt — M3, part 3: Riemann's inequality, the genus and Riemann's theorem

> Please continue with M3.

### What was asked, and what was delivered

The sixth step of the programme. `FunctionField.genus k F` now exists, Riemann's inequality
`ℓ(D) ≥ deg D + 1 − g` holds for every divisor, and Riemann's theorem gives equality once
`deg D` is large (Stichtenoth I.4.14–I.4.17). The full build is clean (3980 jobs, only the
expected `sorry` warning from `HeltonVinnikov/Hanselka.lean:95`), and `#print axioms` on the
thirty-two new definitions and theorems gives `[propext, Classical.choice, Quot.sound]`.

### One new module

`ToMathlib/RingTheory/Algebraic/LinearIndependent.lean` —
`Transcendental.linearIndependent_pow`: the powers of a transcendental element are linearly
independent over the base. Mathlib's `linearIndependent_pow` is about the powers below the
degree of a *minimal polynomial*, which for a transcendental element is `0`, so it says nothing
here. The proof is two lines: `Polynomial.aeval x` is injective
(`transcendental_iff_injective`) and the monomials are a basis (`Polynomial.basisMonomials`),
so `LinearIndependent.map'` applies. Destined for
`Mathlib/RingTheory/Algebraic/LinearIndependent.lean`, whose subject is exactly this; the merge
would cost that file two imports (`Algebra/Polynomial/Basis.lean` and
`RingTheory/Algebraic/Basic.lean`), checked transitively.

### `Divisor.lean`: the positive and negative parts, and the pole divisor

`Divisor.posPart`/`negPart` (by `Finsupp.mapRange (fun n : ℤ ↦ max n 0)`; **`Finsupp` has no
lattice instance at this version**, so `D ⊔ 0` is not available), with `posPart_nonneg`,
`le_posPart`, `neg_negPart_le` and `posPart_sub_negPart`. Then `zeroDivisor k x` and
`poleDivisor k x` as the two parts of `divisor k x`, with
`poleDivisor_eq_zeroDivisor_inv : poleDivisor k x = zeroDivisor k x⁻¹` and

* `deg_zeroDivisor_of_transcendental : Divisor.deg (zeroDivisor k t) = finrank k⟮t⟯ F` — this is
  M2's `sum_ord_mul_degree_eq_finrank` repackaged, the only work being
  `Finsupp.sum_mapRange_index` and a split of the support into the places where `ord > 0` and
  the rest;
* `deg_poleDivisor_of_transcendental` and its `[CharZero k]` form `deg_poleDivisor`, by
  `k⟮t⁻¹⟯ = k⟮t⟯`.

So **the pole divisor needs no separate treatment**, which is what Stichtenoth's I.4.11 spends
its length on — the same observation that made `deg_divisor` short in part 3.

### `RiemannRoch.lean`: linear equivalence, the bound, the genus

1. `mul_mem_riemannRochSpace_iff` and `riemannRochDim_add_divisor` — multiplication by `z ≠ 0`
   is a `k`-automorphism of `F` (`DistribMulAction.toLinearEquiv k F (Units.mk0 z hz)`) carrying
   `L(D + div z)` onto `L(D)`, so `ℓ` is a linear-equivalence invariant. This is what makes
   `deg − ℓ` a function of the divisor *class*, and it is used twice.
2. `deg_sub_riemannRochDim_mono` — `deg D − ℓ(D)` is monotone, a rearrangement of part 2's
   `riemannRochDim_le_of_le`.
3. `exists_ne_zero_mem_riemannRochSpace` — `0 < ℓ(D)` gives a `z ≠ 0` with `div z + D ≥ 0`.
4. `exists_nonneg_and_forall_le_riemannRochDim` — **the one piece of real work**. For a
   transcendental `x` with pole divisor `B` there is an effective `C` with
   `ℓ(rB + C) ≥ (r+1)·[F : k(x)]` for every `r`. Take `u : Basis (Fin m) ↥k⟮x⟯ F` from
   `Module.finBasis` and `C = ∑ i, poleDivisor k (u i)`; the `(r+1)m` functions `x^j u_i` lie in
   `L(rB + C)` (because `j·ord_p x + r·B p = j·(ord_p x + B p) + (r−j)·B p ≥ 0`, which is
   *nonlinear* and so is fed to `lia` as two `mul_nonneg`s and a `ring` identity) and are
   independent over `k` by **`linearIndependent_smul`**
   (`Mathlib/RingTheory/AlgebraTower.lean`: independent over `R` in `S` times independent over
   `S` in `A`), applied to `Transcendental.linearIndependent_pow` and `u`. Then
   `finrank_span_eq_card` and `Submodule.finrank_mono`.
5. `exists_forall_deg_sub_riemannRochDim_le` — **Riemann's inequality**, `deg D − ℓ(D) ≤ deg C − m`
   for every `D`. Given `A`, put `r = (deg A⁺).toNat`; then `ℓ(rB + C − A⁺) ≥ (r+1)m − r > 0`, so
   `A ≤ A⁺ ≤ rB + C + div z` for some `z ≠ 0`, and monotonicity plus invariance carry the bound
   from `rB + C` to `A`.
6. `genus k F := sSup {deg D + 1 − ℓ(D)}`, with `bddAbove_setOf_deg_add_one_sub_riemannRochDim`,
   `le_genus`, `riemann` (`ℓ(D) ≥ deg D + 1 − g`),
   `exists_deg_add_one_sub_riemannRochDim_eq_genus` (the supremum is *attained*, by
   `Int.csSup_mem`) and `genus_nonneg` under `[IsAlgClosed k]` (from `ℓ(0) = 1`).
7. `exists_forall_riemannRochDim_eq` — **Riemann's theorem**: with `A₀` attaining the supremum
   and `c = deg A₀ + g`, every `D` of degree at least `c` has `ℓ(D) = deg D + 1 − g` exactly.
   `L(D − A₀)` is nonzero by Riemann's inequality, so `A₀ ≤ D + div z`, and `deg − ℓ` is
   squeezed between its value at `A₀` and the supremum. **No duality is needed for this.**

### Open `sorry`s

Still exactly one: `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:99`).
Every other `sorry` in a `*.lean` file outside `.lake/` and `comparator/Challenge.lean` is a
docstring or prose mention.

### Mathlib names used, and traps

Found and used: `linearIndependent_smul` (root namespace), `Module.Basis.smulTower`,
`Polynomial.basisMonomials` with `coe_basisMonomials`, `transcendental_iff_injective`,
`transcendental_algebraMap_iff`, `LinearIndependent.map'`, `LinearIndependent.comp`,
`finrank_span_eq_card`, `Submodule.finrank_mono` (which takes `[Module.Finite R t]` on the
*larger* submodule, so it works inside an infinite-dimensional space),
`Submodule.equivMapOfInjective`, `Submodule.ne_bot_iff`, `DistribMulAction.toLinearEquiv`,
`Module.finBasis`, `Finsupp.sum_mapRange_index`, `Finsupp.finsetSum_apply`,
`Finset.single_le_sum`, `Int.csSup_mem`, `Int.toNat_of_nonneg`, `Nat.le_mul_of_pos_right`.

Missing, hence the new module: linear independence of the powers of a transcendental element.

Traps, all now in `.claude/mathlib-pitfalls.md`:

* **`Mathlib/Data/Int/ConditionallyCompleteOrder.lean` is not reachable** from the function-field
  files. Without it `sSup` on a `Set ℤ` has no `SupSet ℤ`; the symptom is one failed instance at
  the *definition* of `genus` and then "Function expected at `genus`" at all eleven use sites.
  Read the first error.
* `Int.csSup_mem`'s set is implicit and the anonymous constructor for nonemptiness does not
  determine it — pass `(s := …)`.
* `transcendental_algebraMap_iff` needs the injectivity spelled with the source named:
  `(algebraMap (↥k⟮x⟯) F).injective`, since `(algebraMap _ F).injective` leaves a metavariable
  and the error blames `RingHom.injective ?m`.
* `map_zsmul` then `zsmul_eq_mul` leaves `↑↑r * ↑m`, wanting `Int.cast_id` — the trap already
  recorded for `ordFracInt_zpow`.
* a `simpa` finish turned `(↑r : ℤ) • B` into the `ℕ`-smul `r • B` and stopped matching the goal;
  `rw [Fintype.card_prod, Fintype.card_fin] at h; exact h` is the fix.
* `⟮⟯` is `IntermediateField` scoped notation, so `deg_poleDivisor` — which sits outside
  `Divisor.lean`'s `section Degree` — needs `open IntermediateField in`; the error is a bare
  "expected token".
* `Finsupp.finset_sum_apply` is deprecated for `Finsupp.finsetSum_apply`.
* `Finsupp` has no lattice instance, so the positive part is a `mapRange`, not `D ⊔ 0`.

### Book and bookkeeping

Census recomputed, not incremented: **109 modules, 488 lemmas, 46 definitions** (was
108/457/41). Updated in `.claude/library-rules.md`, `README.md`,
`papers/chapter-2/section-1/subsection-4.tex` and `papers/chapter-A/section-2/subsection-1.tex`.
`papers/chapter-A/section-1/subsection-3.tex` gained a row for the new module and two extended
rows (`Divisor.lean`, `RiemannRoch.lean`); `ssec:outlook-hv`
(`papers/chapter-15/section-1/subsection-3.tex`) now describes the third piece — Riemann's
inequality, the genus and Riemann's theorem — says that six steps have landed rather than four,
and states precisely why the *sharp* constant `2g − 1`, and not Riemann's unspecified one, is
what M4 needs. `.claude/helton-vinnikov.md` gained an "M3, part 3" section and
`.claude/mathlib-pitfalls.md` a new paragraph. `make` in `papers/` passes all four guards (224
pages); pages 25, 188, 189, 190, 208, 209 and 212 of the PDF were rendered at 400 dpi and read,
with no defect found.

### What M3 still needs

Only the sharp form: `ℓ(D) = deg D + 1 − g` whenever `deg D ≥ 2g − 1`. M4's dimension count
needs exactly that, because what makes the fibres of `pr₁` equidimensional is
`deg nB = ng ≥ 2g − 1` for `n ≥ 2`, and Riemann's theorem's unspecified constant will not do —
`g` is not known in advance. The route is Weil differentials (Stichtenoth I.5) or Serre duality:
the canonical divisor, `deg K = 2g − 2`, and `ℓ(D) = deg D + 1 − g + ℓ(K − D)`. Mathlib has
neither; the adele-theoretic construction (`A_F/(A_F(D) + F)` and its dual) is the standard one
and is the next piece of work.

## Code review of parts 3–5 (`/code-review xhigh --fix`)

Run after M3 part 3. **No correctness bug in the Lean**; thirteen findings, nine applied as
fixes, four judgement calls. The mathematics of `deg_divisor`, Riemann's inequality and
Riemann's theorem was re-derived and checked out, every merge-cost docstring was verified
against Mathlib's *transitive* import graph, and the `ToMathlib/` per-directory census in
`.claude/library-rules.md` was confirmed against the tree.

### Fixed

* **A docstring claim that was false.** `Chart.lean`'s header said the transport
  `k⟮t⁻¹⟯ = k⟮t⟯` is "done once here and not at each call site", but the three-line
  `have hinv := adjoin_simple_inv t; have : FiniteDimensional …; have : Algebra.IsSeparable …`
  block was copy-pasted at five sites. `FunctionField.finiteDimensional_adjoin_inv` and
  `isSeparable_adjoin_inv` now exist in `Chart.lean` and all five sites use them. **Both take
  `k` and `t` explicitly**: leaving `k` implicit reproduces the recorded "typeclass instance
  problem is stuck" metavariable trap.
* **`finiteDimensional_riemannRochSpace` re-implemented `Divisor.posPart` inline** — nine lines
  of `Finsupp.mapRange`/`le_max_*` bookkeeping, although `posPart`, `posPart_nonneg` and
  `le_posPart` are in `Divisor.lean` and are used in their proper form 170 lines later in the
  same file. Now two lines. (This is the artifact of part 2 having been written before part 3
  introduced the positive part.)
* **Two docstrings said "over the field of constants" where the definition is over `k`** —
  `Place.degree` and `riemannRochDim`. Those differ by the factor
  `[algebraicClosure k F : k]` exactly when `k` is not algebraically closed in `F`, which this
  development explicitly allows (`riemannRochDim_zero`), so a reader taking them at face value
  would get Stichtenoth's normalization and mis-state `deg_divisor`, `deg_poleDivisor` and
  `genus`. Both corrected and the discrepancy named.
* `genus_nonneg`'s docstring said "when `k` is algebraically closed in `F`" but the hypothesis
  is the stronger `[IsAlgClosed k]`; corrected, with the weaker sufficient condition
  (`riemannRochDim k 0 = 1`) named.
* **`heightOneSpectrumOfPrimesOver` carried two instance binders it does not use.** Its
  `have := isDedekindDomain_chart ht` is dead — `HeightOneSpectrum` needs only `[CommRing R]` —
  and its only effect was to drag `[FiniteDimensional ↥k⟮t⟯ F]` and `[Algebra.IsSeparable …]`
  into the signature, against the repository's "keep hypotheses minimal" rule. Removed; the
  companion simp lemma's `omit` was widened to match.
* **`attribute [local instance] Ideal.Quotient.field` was section-wide** in `Divisor.lean`'s
  `section Degree`, although only `sum_ord_mul_degree_eq_finrank` needs it — and that is the one
  theorem already forced to `maxHeartbeats 1000000` / `synthInstance.maxHeartbeats 400000` by
  quotient-ring instance search. `Place.lean` already used the narrow `attribute … in` form, so
  the two files disagreed. Narrowed; **the `attribute … in` line goes after the two
  `set_option … in` lines**, or `linter.style.setOption` reports the `maxHeartbeats` as
  unscoped.
* `ToMathlib.lean` had lost its root-module header comment (the only deletion in the whole
  diff, an accident of regenerating the import list). Restored — the other four library roots
  still carry it, and it states the invariant CLAUDE.md enforces.
* Two further items fixed after the review: `Divisor.lean`'s module docstring now lists
  `posPart`/`negPart`, `zeroDivisor`/`poleDivisor` and the two degree theorems, so that it and
  the Appendix A.1.3 row for the file agree as CLAUDE.md requires; and
  `riemannRochSpace`'s `add_mem'` no longer ends in `rw [he] at *` — the three hypotheses are
  named and the rewrite targets one of them, so an unrelated `have` in the context can no longer
  break it.

### Judgement calls, recorded rather than churned

* **`@[simp]` on `mem_riemannRochSpace_iff` is kept.** The review notes that it unfolds every
  `x ∈ L(D)` into the raw disjunction, so a downstream `simp` through `Submodule.mem_map` or
  `mem_comap` tears the membership open. That is a mild nuisance, not a confluence failure;
  Mathlib marks `mem_…_iff` simp routinely for a `Submodule` built from a `setOf`, and four
  proofs in the file rely on it (`riemannRochSpace_mono`, `mul_mem_riemannRochSpace_iff`,
  `exists_ne_zero_mem_riemannRochSpace` and `riemannRochSpace_eq_bot_of_deg_neg`). Revisit only
  if it actually bites.
* **`@[simp]` on `adjoin_simple_inv` is kept.** It is terminating and it is the normal form this
  whole development wants (the chart at infinity is `chart k t⁻¹` but its intermediate field is
  `k⟮t⟯`). A Mathlib reviewer may decide otherwise when the file is upstreamed; that is the right
  place for the decision.
* **The five-fold `exists_separatingElement` idiom is left as is.** Tidying it needs an
  eliminator `(H : ∀ t, Transcendental k t → [FiniteDimensional ↥k⟮t⟯ F] →
  [Algebra.IsSeparable ↥k⟮t⟯ F] → P) : P`, whose call sites (`fun t ht _ _ ↦ …`) are no shorter
  and less readable than the three `have`s they replace.

### Bookkeeping

The two new `Chart.lean` lemmas move the census to **109 modules, 490 lemmas, 46 definitions**
(modules and definitions unchanged); recomputed mechanically and updated in
`.claude/library-rules.md`, `papers/chapter-2/section-1/subsection-4.tex` and
`papers/chapter-A/section-2/subsection-1.tex`. `lake build` clean (3980 jobs, the one expected
`sorry` warning), `#print axioms` unchanged on the touched declarations, `make` in `papers/`
passes all four guards (224 pages), and pages 25 and 212 were re-rendered at 400 dpi and read.

## Follow-up prompt — M3, part 4: the adeles and the Riemann–Roch theorem

> Please continue with M3.

**M3 is done.** `FunctionField.riemannRochDim_eq_of_le_deg` is the sharp form of Riemann–Roch:

```lean
theorem riemannRochDim_eq_of_le_deg {D : Divisor k F} (h : 2 * genus k F - 1 ≤ Divisor.deg D) :
    (riemannRochDim k D : ℤ) = Divisor.deg D + 1 - genus k F
```

which is exactly what M4's dimension count needs (`deg nB = ng ≥ 2g - 1` for `n ≥ 2`, so the
fibres of `pr₁` are equidimensional and an unspecified constant would not do). Everything is
unconditional: `#print axioms` on all eighty-one new declarations gives
`[propext, Classical.choice, Quot.sound]`.

### The route, and how much of the textbook it skips

The plan and the previous part both said this needed "Weil differentials (Stichtenoth I.5) or
Serre duality: the canonical divisor, `deg K = 2g - 2`, and `ℓ(D) = deg D + 1 - g + ℓ(K - D)`".
**That over-estimates it.** What is needed is only:

1. the **index of speciality** `i(D) := dim_k A_F/(A_F(D) + F) = ℓ(D) - deg D - 1 + g`
   (Stichtenoth I.5.4), and
2. **if `i(D) > 0` then `deg D ≤ 2g - 2`.**

For (2) the textbook route is: pick `0 ≠ ω ∈ Ω(D)`, show the Weil differentials are a
one-dimensional `F`-vector space, take the *largest* divisor `W` bounding `ω`, prove
`Ω(E) ≅ L(W - E)` for every `E`, and read off `deg W = 2g - 2`. But the argument only ever uses
the **injection** `L(W - E) ↪ Ω(E)`, `x ↦ xω`, and for that `W` need not be maximal: `D` itself
bounds `ω`. So

* `x ∈ L(D - E)` with `x ≠ 0` means `E ≤ D + div x`, and `xω ∈ Ω(D + div x) ⊆ Ω(E)` since `Ω` is
  antitone;
* `x ↦ xω` is `k`-linear and injective (multiplication by `x` is invertible on adeles), so
  `ℓ(D - E) ≤ dim Ω(E) = i(E)` for **every** `E`;
* take `E = -p` for a place `p`: then `deg E < 0`, so `ℓ(E) = 0` and `i(E) = g - 1 - deg E`,
  while Riemann's inequality gives `ℓ(D - E) ≥ deg D - deg E + 1 - g`. The two leave
  `deg D ≤ 2g - 2` on the nose.

**So there is no canonical divisor in this library, no one-dimensionality of `Ω_F`, and no
`ℓ(D) = deg D + 1 - g + ℓ(K - D)`** — none of it was built, and the module docstring of
`Differential.lean` says so explicitly, so that a later reader does not think it was forgotten.
Should M4 or M6 ever need the canonical class, that is a separate piece of work.

### The three new modules

**`ToMathlib/LinearAlgebra/Isomorphisms.lean`** (new). One declaration, and it is the general
fact the whole adele computation turns on:

```lean
noncomputable def LinearMap.rangeEquivQuotientMapKer (f : M →ₗ[R] N) (g : M →ₗ[R] P)
    (hf : Function.Surjective f) (h : ker f ≤ ker g) :
    ↥(range g) ≃ₗ[R] (N ⧸ (ker g).map f)
```

*if `f` is onto and `ker f ≤ ker g`, the image of `g` is the target of `f` modulo the image of
`ker g`.* Three lines: `((ker g).map f).mkQ ∘ₗ f` is onto and has kernel `ker g` by
`Submodule.comap_map_eq`, then `quotKerEquivRange`, `quotEquivOfEq` and
`quotKerEquivOfSurjective`. Destined for `Mathlib/LinearAlgebra/Isomorphisms.lean`, where the
other two live; the merge costs no import (verified transitively).

**`ToMathlib/NumberTheory/FunctionField/Adele.lean`** (new).

* `adeleSpace k F : Subalgebra F (∀ _ : Place k F, F)` — **Weil's repartitions**: a family of
  elements of `F` *itself*, one per place, with `∀ᶠ p in Filter.cofinite, α p ∈ p`. No
  completion, no topology, no restricted-product API. Mathlib's
  `IsDedekindDomain.FiniteAdeleRing` is built from the height-one spectrum of *one* Dedekind
  domain and from completions, so it is not what the places of `F/k` give and it is not used.
* `coordMap p`, `diagMap k F`, `principalAdeles k F` — the components, the diagonal embedding of
  `F`, and its image.
* `adeleSubspace D := ⨅ p, (p.poleSpace (D p)).comap (coordMap p)` — `A_F(D)` as an infimum of
  comaps, so no `Submodule` has to be built by hand; `adeleSubspaceSup k F D` is `A_F(D) + F`
  and `speciality k F D` is `i(D)`.
* `exists_mem_adeleSubspace` — every adele is bounded by *some* divisor; that is the whole
  content of the restricted product and it is what makes `A_F(D) + F` eventually everything.
* `adeleResidueMap D p hu0 hu : ↥(adeleSubspace (D + single p 1)) →ₗ[k] ResidueField p`, onto,
  with kernel `A_F(D)`; `adeleStepMap D p : ↥(adeleSubspace (D + single p 1)) →ₗ[k]
  (A_F ⧸ (A_F(D) + F))`, whose range is the kernel of `A_F/(A(D)+F) → A_F/(A(D+p)+F)`.
* `finrank_range_adeleStepMap` — **the one step**: that range has dimension
  `deg p - (ℓ(D + p) - ℓ(D))`. Proof: `ker (adeleResidueMap) = A_F(D) ≤ ker (adeleStepMap)`, so
  `rangeEquivQuotientMapKer` gives `range (adeleStepMap) ≃ ResidueField p ⧸ M` with
  `M = adeleResidueMap '' (ker adeleStepMap)`; and `M = range (riemannRochResidueMap)` because
  the kernel of the step map is `A_F(D)` (killed by the residue) together with the principal
  adeles of `L(D + p)`. Rank–nullity in the finite-dimensional residue field finishes it.
* `adeleSubspaceSup_add_single_eq`, `adeleSubspaceSup_eq_of_le`,
  `adeleSubspaceSup_eq_top` — once `deg D - ℓ(D)` attains its maximum `g - 1` (which
  `deg_sub_riemannRochDim_eq_of_le` says it then keeps, being monotone and bounded by `g - 1`),
  every further step has dimension zero, so `A_F(D) + F` stops growing; combined with
  "every adele is bounded by some divisor" and `Divisor.sup`, it is all of `A_F`.
* `speciality_eq` — `i(D) = ℓ(D) - deg D - 1 + g`, by descending from such a divisor.

**`ToMathlib/NumberTheory/FunctionField/Differential.lean`** (new).
`differentialSpace D := (adeleSubspaceSup k F D).dualAnnihilator`, with
`finrank_differentialSpace : dim Ω(D) = i(D)` through Mathlib's
`Submodule.dualQuotEquivDualAnnihilator` and `Subspace.dual_finrank_eq`; `mulAdele x` and
`smulDual ω : F →ₗ[k] Module.Dual k ↥(adeleSpace k F)`;
`smulDual_mem_differentialSpace`, `smulDual_injective`, `riemannRochDim_sub_le_speciality`,
`deg_le_two_mul_genus_sub_two_of_speciality_pos`, and `riemannRochDim_eq_of_le_deg`.

### What was refactored in passing (code quality)

* **`FunctionField.Place.poleSpace p n`** — the `k`-subspace of functions with a pole of order at
  most `n` at `p` — and **`FunctionField.Place.residueMap`** — multiply by a `u` of order
  `n + 1` and read the residue, onto the residue field with kernel `poleSpace p n` — are new in
  `Place.lean`. They were extracted from the inline construction inside
  `finiteDimensional_and_riemannRochDim_le_add_single`, which now quotes them
  (`riemannRochResidueMap`, `ker_riemannRochResidueMap`) and is much shorter; the adele version
  is the *same* map composed with the `p`-component, which is why the two computations agree
  without any further lemma.
* **`FunctionField.Divisor.le_induction`** — induction on the divisors above a fixed one, one
  place at a time, with `deg (E - D)` as the measure — replaced three copies of the same
  `Nat`-strong-induction skeleton (`finiteDimensional_and_riemannRochDim_le_of_le` went from
  about fifty lines to twenty). **`Divisor.sup`** (`D + (E - D).posPart`, since `Finsupp` still
  has no lattice) and **`Divisor.le_add_single`** are the two small companions.
* **`SubringClass (Place k F) F`** is now an instance, so `add_mem`/`mul_mem`/`zero_mem`/
  `one_mem` work on a place directly; that is what makes the adele-space closure proofs one line
  each.

### Errors, dead ends and traps (all recorded in `.claude/mathlib-pitfalls.md`)

* A `Subalgebra` whose `carrier` is `{α | ∀ᶠ p in cofinite, α p ∈ p}` does **not** hand its
  structure fields a `Filter.Eventually` goal: they are `x ∈ {α | P α}`, and
  `filter_upwards`/`Filter.Eventually.of_forall` do not unify with that. Bind each hypothesis
  with `have ha' : ∀ᶠ … := ha` and open the goal with `change` (the style linter refuses `show`).
  The whole definition failed with "declaration has metavariables" and every later declaration
  then reported a spurious error — **read the first error**, again.
* `Set.Finite.subset` side goals arrive as `p ∈ {q | ¬ P q}` and need the same treatment;
  `Set.mem_setOf_eq` is deprecated.
* `Pi.single` needs `DecidableEq` on the index: `classical` at the head of the proof.
* The `SubringClass` instance fields must be eta-expanded — `add_mem {p} hx hy :=
  p.asValuationSubring.add_mem hx hy` — because the class binds its elements strict-implicitly
  while `ValuationSubring.add_mem` binds them `∀ x ∈ S`.
* `‹Nonempty (Place k F)›` is `assumption`, not instance search; `(inferInstance : Nonempty _)`.
* Mathlib has no `Module.Finite` from `Subsingleton`: `Module.finite_def.2 ⟨∅, …⟩`.
* `Submodule.finrank_eq_zero` carries `[Module.Finite R S]`, so finiteness must come first.
* `rw [adeleSubspaceSup]` fired on the occurrence inside `mkQ`'s argument rather than the
  intended one; pinned with `rw [show lhs = rhs from rfl]`.
* A lemma whose left side mentions `↑?x` for a subtype element does not `rw` against a goal
  built from a bare variable; `exact (lemma ⟨x, h⟩).symm`.
* The inserted `Place.lean` block first landed before the *first* `section OfHeightOneSpectrum`
  instead of the last, so `variable (p : Place k F)` was out of scope and every new declaration
  reported "Unknown identifier `p.poleSpace`". A `python` splice must match the intended
  occurrence, not the first.
* **Both new modules' merge-cost sentences were wrong on the first writing**: they claimed
  `Mathlib/LinearAlgebra/Isomorphisms.lean` and `Mathlib/LinearAlgebra/Dual/Lemmas.lean` as
  costs, and the transitive closure of `RiemannRoch.lean`'s imports already contains both. The
  recorded rule — compute the closure, never read the header — caught it; the docstrings now say
  the merge costs nothing beyond `RiemannRoch.lean`.

### Mathlib names used (none of them rebuilt)

`Submodule.dualQuotEquivDualAnnihilator`, `Subspace.dual_finrank_eq`,
`Submodule.quotientQuotientEquivQuotient`, `Submodule.Quotient.subsingleton_iff`,
`Submodule.comap_map_eq`, `Submodule.quotEquivOfEq`, `LinearMap.quotKerEquivOfSurjective`,
`LinearMap.quotKerEquivRange`, `Submodule.finrank_quotient_add_finrank`,
`LinearMap.finrank_le_finrank_of_injective`, `Module.finrank_zero_of_subsingleton`,
`Submodule.comapSubtypeEquivOfLe`, `Submodule.le_comap_map`, `Module.Finite.of_submodule_quotient`,
`LinearMap.mulLeft`, `Submodule.mem_dualAnnihilator`, `Filter.eventually_cofinite`,
`Finsupp.onFinset`.

Missing, and now in `ToMathlib/`: the first isomorphism theorem comparing two maps out of one
module (`LinearMap.rangeEquivQuotientMapKer`); adeles as repartitions; everything about
Riemann–Roch.

### Verification

* `lake build` clean, 3983 jobs, the only warning the known
  `HeltonVinnikov/Hanselka.lean:95` `sorry`.
* `#print axioms` on eighty-one declarations (all of `Adele.lean` and `Differential.lean`, the
  new `Place.lean`/`Divisor.lean`/`RiemannRoch.lean` ones and
  `LinearMap.rangeEquivQuotientMapKer`): `[propext, Classical.choice, Quot.sound]` throughout.
* Census recomputed mechanically: **112 modules, 549 lemmas, 64 definitions** (was 109/490/46);
  the count of distinct `ToMathlib` modules that `FiniteFreeCurves/` imports is unchanged at 36.
* `make` in `papers/` passes with all four guards re-run explicitly (179 files for
  `check-listings`; no dropped glyph, no overfull `\vbox`, no overfull `\hbox`); 224 pages.
* Pages 33, 196, 197, 198, 213, 216, 217, 219, 221 rendered at 400 dpi; 33, 197, 198, 216, 217
  read as images, the rest checked through the text layer.
* Nothing committed; `git status --short` shows modifications and untracked files only.

### Open `sorry`s

Unchanged: `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:95`), the
package's only one.

### Where the programme resumes

**M4**: symmetric powers `Sym^d X` of the curve, the incidence variety
`W = {(B, D) : D ∼ nB}`, `pr₁` a `ℙ^{ng-g}`-bundle by the theorem just proved, `pr₂` proper with
closed image, and the fibre-dimension theorem. The plan says to re-cost M4 once M3 lands, and it
has landed. That re-costing is the next thing to do, before any Lean is written: the curve of M2
is *not* a scheme — it is a set of places with a divisor theory — so "symmetric power" and
"proper" have to be given meanings in that language, or the two-chart model has to be upgraded
to a scheme. Mathlib has no symmetric powers of a scheme and no fibre-dimension theorem, so
this is the milestone where the plan is most likely to change shape.

## Follow-up prompt — planning the rest of the programme, and the Picard group

> Let's plan on how to do the rest (to the end, including M4) of the project.

### The plan

`~/.claude/plans/let-s-remove-the-sorry-expressive-dongarra.md` was rewritten. M1–M3 are struck
off as done; the remainder is renumbered **M4** (the bridge to `Pic⁰`), **M5** (bump the Mathlib
pin), **M6** (a feasibility spike), **M7** (the geometry — the old M4 and M6 merged) and **M8**
(bookkeeping). Three user decisions were taken during planning and are binding:

* **the pin moves to the most recent stable Mathlib release**, as its own milestone; this is
  the single authorised exception to the `lake update` ban, now recorded in
  `.claude/commands.md`;
* after M4, the next thing is a **feasibility spike**, not library code;
* **Riemann–Roch is not to be prepared for upstream** now; it stays in `ToMathlib/`.

### What the exploration settled (and what must not be re-explored)

Three parallel searches were run — the consumer of the `sorry`, Mathlib's algebraic geometry,
and the alternative routes. The findings that change the work:

* **Only `n = 2` is ever used.** `two_ne_zero` at `Hanselka.lean:158` is the sole instantiation
  of the exponent; everything downstream is squares. The general `n` in the `sorry` is a
  courtesy and can be dropped at no cost.
* **Only prime classes are needed**, and of a specific kind: the hypothesis is eliminated once,
  at `ToMathlib/RingTheory/DedekindDomain/NarrowClassGroup.lean:222`, on the class of a prime
  `P` of `ComplexNormalization f` lying over a nonreal height-one prime of `Normalization f`.
  `ClassGroup.exists_pow_eq_of_forall_prime` (M1) already bridges prime classes to all classes,
  so this buys nothing logically — but it is the shape a real proof takes.
* **The "only the codifferent class need be a square" shortcut is refuted.** `[Δ]` lives in the
  class group of `Normalization f`, a different group, and never enters the hypothesis; and
  "`[Δ]` is a square in `Cl(B)`" would give `Δ = c I²` with `c` arbitrary, whereas
  `Main.lean:186-188` needs `IsSumSq c`, which is exactly what going up to `B[i]` and back down
  by norms manufactures. Do not revisit.
* **Mathlib v4.33.1 assets**: `IsProper (Proj.toSpecZero 𝒜)` is *proved*
  (`AlgebraicGeometry/ProjectiveSpectrum/Proper.lean:372`); the fundamental theorem of symmetric
  polynomials is proved (`MvPolynomial.esymmAlgEquiv`); Noether normalization,
  `dim k[x₁..xₙ] = n`, Krull's height theorems, going-up, Chevalley constructibility, Zariski's
  main theorem and the valuative criterion all exist.
* **Mathlib v4.33.1 gaps**: no dimension theory past polynomial rings (no `dim = trdeg`, no
  catenary, no `Scheme.dim`, no fibre-dimension theorem, no semicontinuity); no `ℙⁿ` and no
  projective morphisms; no Picard group of a scheme and no quasi-coherent sheaves;
  `AlgebraicCycle/Basic.lean` is 79 lines, so there is no divisor class group of a scheme, no
  rational equivalence, no proper pushforward; no quotient schemes by finite groups; no curves,
  genus, Jacobians or abelian varieties (the elliptic-curve files never mention `Scheme`).
* **Routes closed** (with the evidence, so they are not reopened): the Lefschetz transfer to
  `𝔽̄ₚ` is usable (`FirstOrder.Field.ACF_zero_realize_iff_infinite_ACF_prime_realize`, with
  `FieldTheory/AxGrothendieck.lean` as a template) but encoding class-group divisibility as a
  `Language.ring.Sentence` has no substrate **and characteristic `p` is not easier** —
  divisibility over `𝔽̄ₚ` still needs Tate modules or the zeta function, both absent; Tsen and
  `C₁` fields are absent and `BrauerGroup` is a 99-line quotient *set* with no group instance;
  ideles and class field theory are absent; Kummer theory is complete as field theory but has
  no link to class groups; `CategoryTheory/Galois/` is a complete abstract Galois-category
  theory that is **never connected to schemes**, and there is no finiteness of covers of
  bounded degree.

### The first piece of M4: `ToMathlib/NumberTheory/FunctionField/Picard.lean`

One new module, unconditional (`#print axioms` on all twelve declarations gives
`[propext, Classical.choice, Quot.sound]`):

* `Pic k F = Divisor k F ⧸ principalDivisors k F` with `Pic.mk`, `Pic.mk_surjective`,
  `Pic.mk_eq_mk_iff` (two divisors have the same class iff they differ by a principal divisor —
  note the sign: the witness is `x⁻¹`, `divisor_inv`) and `Pic.mk_divisor`;
* `Pic.deg`, by `QuotientAddGroup.lift` of `Divisor.deg`, well defined by M2's `deg_divisor`;
  `Pic0` is its kernel, and `deg_eq_zero_of_nsmul_eq` says an `n`-th root of a degree-zero class
  automatically has degree zero;
* `Place.degree_eq_one` under `[IsAlgClosed k]`, from
  `IsAlgClosed.algebraMap_bijective_of_isIntegral` on the residue field, which
  `Place.finiteDimensional_residueField` makes integral;
* `IsPicZeroDivisible k F`, the statement the `sorry` is to become.

`Pic` and `Pic.mk` are `abbrev`s, as `Divisor` already is, so that the quotient's instances and
`QuotientAddGroup` lemmas apply without transport; the census counts only `^def `/`^noncomputable
def `, so the three `abbrev`s are outside it, and `.claude/library-rules.md` now says so.

`Pic.mk` needs `noncomputable` (`Finsupp.instAddGroup` is), which an `abbrev` accepts.

**What remains of M4** (next session): `count_spanSingleton` — the order of a principal
fractional ideal at a height-one prime is the order of vanishing, which Mathlib does not state
(it has `count_coe`, `count_mul`, `count_zpow`, `count_finsuppProd` and `count_maximal`, and
this repo has `eq_of_forall_count_eq`, which together make it short); then "R is a chart" by
Noether normalization plus going-up (no dimension theory needed: `s = 0` makes `R` a field and
`s ≥ 2` contradicts `Ring.KrullDimLE 1`); then the comparison `ClassGroup R` ← `Pic⁰`, built on
`Place.equivHeightOneSpectrum` and `Finsupp.comapDomain` along it; then the surgery on
`HeltonVinnikov/Hanselka.lean` that turns `classGroup_exists_pow_eq` into a theorem and moves
the `sorry` onto `IsPicZeroDivisible`.

### Verification

`lake build` clean (3881 jobs; only the known `Hanselka.lean:95` `sorry`); `#print axioms` clean
on all twelve new declarations; census recomputed mechanically to **113 modules, 556 lemmas, 67
definitions** and propagated; `make` in `papers/` with all four guards; nothing committed.

## Follow-up prompt — M4 finished: the class group is a quotient of the Picard group

> Please work on M4's remaining half. Please take special care of the correctness of definitions
> and theorems along with code quality as the codebase is getting large.

**M4 is done.** `HeltonVinnikov.classGroup_exists_pow_eq` — Hanselka's Theorem 4.1 for an
arbitrary Dedekind domain of finite type over an algebraically closed field of characteristic
zero — is now a **theorem**, and the package's single `sorry` is
`HeltonVinnikov.isPicZeroDivisible`, its geometric form: *the degree-zero divisor class group of
an algebraic function field of one variable over an algebraically closed field of characteristic
zero is a divisible group*, that is, the Jacobian of the curve is divisible. Three new
`ToMathlib/` modules, two extended ones, one strengthened lemma, and the surgery on
`HeltonVinnikov/Hanselka.lean`. Everything new is unconditional.

### The shape of the argument

Let `R` be Dedekind, `[Algebra.FiniteType k R]`, not a field, `F = Frac R`, `k` algebraically
closed of characteristic zero. To divide a class `C : ClassGroup R` by `n`:

1. `ClassGroup.exists_pow_eq_of_forall_prime` (M1) reduces to `C = mk0 P` with `P` a nonzero
   prime, that is, to a height-one prime `v` of `R`.
2. `R` is an affine chart: `R ≅ chart k t` for a transcendental `t` with `[F : k(t)] < ∞`.
3. `v` is a place `p = Place.ofHeightOneSpectrum v` of degree one (`Place.degree_eq_one`), and a
   pole `q` of `t` is a place of degree one *outside* `Spec (chart k t)`, so `deg (p - q) = 0`.
4. `IsPicZeroDivisible` gives `E` and `x ≠ 0` with `n • E = (p - q) + divisor k x`.
5. Restricting that equation to the height-one primes of the chart and turning the restriction
   into a fractional ideal gives `J ^ n = v.asIdeal * spanSingleton x` with `J ≠ 0`, and
   `ClassGroup.exists_pow_eq_mk0` reads that as `(mk J) ^ n = mk0 P`.

Nothing in the argument needs `Pic⁰ → ClassGroup R` as a *bundled* surjection, and none was
built: each of steps 3–5 is an equation between divisors pushed through one additive map.

### New and extended modules

**`ToMathlib/RingTheory/DedekindDomain/Factorization.lean` (extended, +10 lemmas, +1 def).**
The dictionary between divisors and fractional ideals.

* `count_coe_eq_multiplicity` and `count_spanSingleton_algebraMap`: the order of an integral
  ideal, and of `(a)` for `a` in the ring, is Mathlib's `multiplicity`. `FractionalIdeal.count`
  is *defined* through `Associates.count`, and Mathlib states the identification with
  `multiplicity` only inside a power of the prime
  (`maxPowDividing_eq_pow_multiset_count`), so the bridge copies that proof's rewrite chain.
* `ofDivisor F d = d.prod (HeightOneSpectrum.asIdeal · ^ ·)`, written to match
  `count_finsuppProd` **syntactically**, so `count_ofDivisor` is that Mathlib lemma verbatim.
  With `ofDivisor_zero`, `ofDivisor_add` (`Finsupp.prod_add_index'`), `ofDivisor_ne_zero`
  (`Finset.prod_ne_zero_iff`), `ofDivisor_single`, `ofDivisor_nsmul` (induction), and
  `ofDivisor_injective`/`exists_ofDivisor_eq`: **the group of nonzero fractional ideals of a
  Dedekind domain is free on its height-one spectrum.**

**`ToMathlib/RingTheory/ClassGroup/Basic.lean` (extended, +1 lemma).**
`ClassGroup.exists_pow_eq_mk0`: if `J ^ n = I * (x)` for some nonzero fractional ideal `J`, then
the class of `I` is an `n`-th power. Proof: `Units.mk0 J _ ^ n = FractionalIdeal.mk0 K I *
Units.mk0 (spanSingleton x) _` by `Units.ext`, then `ClassGroup.mk_mk0` and
`ClassGroup.mk_eq_one_iff`.

**`ToMathlib/RingTheory/KrullDimension/Integral.lean` (new, 1 lemma).**
`Ring.KrullDimLE.one_of_isIntegral`: Krull dimension at most one descends along an injective
integral extension of domains. Four lines: `Ring.krullDimLE_one_iff_of_noZeroDivisors` turns it
into "every nonzero prime is maximal", `Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain`
produces a prime above, it is nonzero because the contraction of `⊥` is the kernel, and
`Ideal.isMaximal_comap_of_isIntegral_of_isMaximal` brings maximality back down. **The general
`n` would need chains** (`Ideal.exists_ltSeries_of_hasGoingUp`) and was not written.

**`ToMathlib/NumberTheory/FunctionField/Affine.lean` (new, 3 lemmas).**

* `exists_algHom_mvPolynomial_fin_one`: a Dedekind domain of finite type over `k` and not a
  field is finite over a polynomial ring in **one** variable. `exists_finite_inj_algHom_of_fg`
  gives `s`; `Ring.KrullDimLE.one_of_isIntegral` plus
  `MvPolynomial.ringKrullDim_of_isNoetherianRing` and `ringKrullDim_eq_zero_of_field` give
  `s ≤ 1`; `isField_of_isIntegral_of_isField'` rules out `s = 0`.
* `exists_chart_eq_range`: the image of `R` in `F` is `chart k t` for `t` the image of the
  variable, which is transcendental and has `[F : k(t)] < ∞`.
* `isFunctionField_of_not_isField`: hence `Algebra.IsFunctionField k F` in characteristic zero.

**`ToMathlib/NumberTheory/FunctionField/ClassGroup.lean` (new, 7 lemmas, 1 def).**

* `count_spanSingleton`: `count F v (spanSingleton B⁰ x) = (ofHeightOneSpectrum v).ord x`, for
  every `x : F` — no hypothesis, both sides vanishing at `0`. The two sides meet at
  `multiplicity`, through `Place.ord_ofHeightOneSpectrum_algebraMap` (M2) and
  `count_spanSingleton_algebraMap` (above), after `x = a/b`.
* `restrictDivisor B : Divisor k F →+ (HeightOneSpectrum B →₀ ℤ)`, which is
  `Finsupp.comapDomain.addMonoidHom Place.ofHeightOneSpectrum_injective`, with its two
  generator computations; `ofDivisor_restrictDivisor_divisor` is its one theorem.
* `FunctionField.exists_pow_eq_of_isPicZeroDivisible` for a chart, and
  `ClassGroup.exists_pow_eq_of_isPicZeroDivisible` (root namespace) for an abstract `R`. The
  chart-level one is deliberately *not* called `FunctionField.ClassGroup.…`: that would open a
  `FunctionField.ClassGroup` namespace and force `_root_.` in front of every Mathlib
  `ClassGroup` lemma used inside `namespace FunctionField`.

**`ToMathlib/NumberTheory/FunctionField/Picard.lean` (strengthened).** `Pic.mk_eq_mk_iff` now
produces a **nonzero** generator: if the witness is `0` take `1`, since `divisor k 0 = 0`. Step 5
needs it, `spanSingleton 0` being `0`.

**`HeltonVinnikov/Hanselka.lean` (surgery).** `isPicZeroDivisible` is the new `sorry`;
`classGroup_exists_pow_eq` is proved from it in six lines, the field case going through
`IsField.toField`, `card_classGroup_eq_one` and `Subsingleton`. The module docstring was
rewritten: it no longer says Mathlib has no Riemann–Roch, since this project now does, and it
says what is left is the geometry.

### Design decisions worth keeping

* **The abstract ring is transported, not generalized.** `Place.ofHeightOneSpectrum` is stated
  for a `B : Subalgebra k F`. Generalizing it to an abstract `B` with `[Algebra B F]
  [IsFractionRing B F]` would ripple through `Divisor.lean` and `RiemannRoch.lean`, all of it
  already verified; instead the final theorem transports `ClassGroup R ≃* ClassGroup ↥(chart k
  t)` along `AlgEquiv.ofInjective` and `ClassGroup.mulEquiv`. Five lines against a refactor.
* **`ofDivisor` is a plain fractional ideal, not a unit and not a bundled hom.** A hom into
  `Additive (FractionalIdeal R⁰ F)ˣ` would make `ofDivisor_nsmul` free but would put an
  `Additive`/`Units` coercion in front of every `count` computation. The three-line induction is
  cheaper, and `Units.mk0` is applied once, at the very end.
* **The field case is handled at the top**, not by a `¬ IsField R` hypothesis on the consumer:
  `classGroup_exists_pow_eq` has exactly the statement it had before, so nothing downstream of
  it changed.
* **Zariski's lemma, a third time.** `[F : k(t)] < ∞` is *not* available from Mathlib's
  `IsFractionRing.finrank_eq` and friends, which compare dimensions but say nothing about
  finiteness. The route is: `Algebra.adjoin k⟮t⟯ (range R)` is integral over a field and a
  domain, hence a field, hence `⊤` (`IntermediateField.adjoin_eq_top_iff_of_isAlgebraic`); it is
  finitely generated because `R` is (`Algebra.adjoin_adjoin_of_tower`); so
  `finite_of_finite_type_of_isJacobsonRing` applies. This is the same lemma that bounds a
  residue field (M3, part 2) and the field of constants.

### Dead ends and things checked and rejected

* **Generalizing `Place.ofHeightOneSpectrum` to an abstract ring** — see above; rejected on
  blast radius, not on merit. If a later milestone needs the places of an abstract Dedekind
  ring, that is the time.
* **Deriving `¬ IsField R` from `[Algebra.IsFunctionField k F]`** instead of assuming it. It is
  true (a field of finite type over `k` is algebraic over `k`, so `F` would have no
  transcendental element) but needs `IsFractionRing R F` with `R` a field to give
  `Algebra.IsAlgebraic k F`, which is a detour; `hR : ¬ IsField R` is one hypothesis discharged
  once, at the top of `classGroup_exists_pow_eq`.
* **Going through `ℙ¹` or any projective model**: not needed anywhere. The pole `q` of the
  chart's coordinate is produced by M2's `exists_ord_neg_of_transcendental`.
* **`multiplicity` versus `Associates.count` versus the valuation.** Three presentations of the
  same integer are in play — `Place.ord` (a `WithZero.log` of the adic valuation),
  `FractionalIdeal.count` (an `Associates.count`) and `multiplicity`. The bridge was built at
  `multiplicity`, because both M2's `Place.lean` and Mathlib's own `Factorization.lean` prefer
  it; routing it through the valuation instead would have cost `Factorization.lean` an import of
  `AdicValuation.lean`, which it does not have.

### Mathlib names used, and traps

New traps are in `.claude/mathlib-pitfalls.md` (the paragraph beginning "More in
`records/20260922_013530` (seventh and eighth follow-ups, M4 …)"). The ones that cost time:

* `FractionalIdeal R⁰ K` is a **`Semifield`** for a Dedekind `R` (`FractionalIdeal.semifield`),
  which is what makes `zpow`, `Units.mk0` and `Finset.prod_ne_zero_iff` available;
  `IsDedekindDomainInv.commGroupWithZero` is an `abbrev`, not an instance, and is a red herring.
* `Finsupp.single_apply` needs a `Decidable` instance the ambient types lack;
  `Finsupp.single_apply_left` (injective reindexing) and `Finsupp.single_eq_of_ne` need none.
* A theorem whose type variable occurs only in its conclusion leaves it a metavariable at the
  call site: `exists_chart_eq_range (F := F) k hR`, `exists_pow_eq_mk0 F (x := x) …`.
* `Place.ord_mul`, `ord_inv`, `ord_neg_iff` take the place as an *explicit* section variable, so
  `Place.ord_neg_iff.1 h` is "Projections cannot be used on functions".
* Root-namespace, not where one would guess: `exists_finite_inj_algHom_of_fg`,
  `card_classGroup_eq_one`. Absent: `RingEquiv.ofInjective`, `Algebra.isIntegral_adjoin`,
  `AlgHom.range_eq_map`, `IntermediateField.adjoin_algebraic_toSubalgebra`,
  `Module.finite_iff_rank_lt_aleph0`.
* `ringKrullDim_eq_zero_of_field` is in `Mathlib/RingTheory/KrullDimension/Field.lean`, which
  `KrullDimension/Polynomial.lean` does **not** import.

### Open `sorry`s

**One**, and it has moved: `HeltonVinnikov.isPicZeroDivisible`
(`HeltonVinnikov/Hanselka.lean:102`), Hanselka's Theorem 4.1 in its geometric form.
`classGroup_exists_pow_eq` is no longer a `sorry`.

`#print axioms` is unchanged where it matters: `FiniteFree.exists_symm_pencil` and
`FiniteFree.exists_represents_and_eigenbasis` are still the only two declarations of the main
library reaching `sorryAx`, and `FiniteFree.heltonVinnikovHermitian`, `defect_nonneg`,
`defect_eq_zero_iff`, `sum_sq_jacobian_eq_iff` are still unconditional. All 25 new `ToMathlib/`
declarations give `[propext, Classical.choice, Quot.sound]`.

### Book and bookkeeping

* `.claude/library-rules.md`: census recomputed mechanically to **116 modules, 578 lemmas, 69
  definitions**; the directory census gained `RingTheory/KrullDimension/` and went from eight to
  ten under `NumberTheory/FunctionField/`.
* `.claude/helton-vinnikov.md`: new section "M4 — **done**: the bridge, and the `sorry` is now
  the Jacobian", six numbered findings; the two older mentions of `classGroup_exists_pow_eq` as
  *the* `sorry` corrected.
* `.claude/mathlib-pitfalls.md`, `.claude/repository-layout.md`, `.claude/mathematics.md`,
  `README.md`, `comparator/README.md`: the name of the `sorry`.
* Book: `papers/chapter-2/section-1/subsection-4.tex` (a ninth step in the milestone box, and
  the census), `papers/chapter-14/section-2/subsection-1.tex` and `…/subsection-3.tex`,
  `papers/chapter-14/section-3/subsection-4.tex` (the milestone box now displays
  `isPicZeroDivisible` and its status line names it; the bridge is three steps),
  `papers/chapter-15/section-1/subsection-3.tex` (the open question restated; two new paragraphs
  on the eighth and ninth steps; "Nine steps have landed"), `papers/chapter-A/section-1/
  subsection-3.tex` (three new rows, 116 in all) and `papers/chapter-A/section-2/
  subsection-1.tex` (census ×2 and the assumption row).
* The comparator's *statements* are untouched: `theorem_1_1_eq_9_symmetric` still rests on the
  assumption and still belongs to `config-assumption.json`.

### Verification

`lake build` clean (3995 jobs; the only warning is the known `sorry` at `Hanselka.lean:102`);
`grep` finds exactly one `sorry` term outside `.lake/` and `comparator/Challenge.lean`;
`#print axioms` as above; `make` in `papers/` builds a **227-page** PDF with all four guards
passing, and pages 34, 164, 171, 196, 199 and 219 were rendered at 400 dpi and read. Nothing
committed.

**M5 is next**: bumping the Mathlib pin to the most recent stable release — the one authorised
exception to the `lake update` ban, with a two-session checkpoint.

## Follow-up prompt — M5: the Mathlib pin moved to v4.34.0

> Please work on M5. Please take special care of the correctness of definitions and theorems
> along with code quality as the codebase is getting large.

M5 of `~/.claude/plans/let-s-remove-the-sorry-expressive-dongarra.md` is the **one authorised
exception** to the `lake update` ban (`.claude/commands.md`): move the pin once, to the most
recent stable Mathlib release. It is done, in one session rather than the two the plan allowed
for, and the exception is now spent — `.claude/commands.md` says so.

### What moved

The newest stable release is **`v4.34.0`** (`5ed2965256430c3649e86755f9576b54eca72435`, tagged
2026-09-15), one minor version up from `v4.33.1`; `v4.35.0-rc2` exists but is a release
candidate. Its toolchain, `leanprover/lean4:v4.34.0`, was already installed. Before touching
anything the working tree (which still holds M1–M4 uncommitted) and the three build-configuration
files were copied to the scratchpad, because `lake update` is not reversible without a second
cache download.

`lakefile.toml` and `lean-toolchain` were edited by hand and then `lake update` run once. It
moved **every** dependency in lockstep with Mathlib — `batteries`, `aesop`, `Qq`, `plausible`,
`proofwidgets`, `importGraph`, `LeanSearchClient`, `Cli` — and left **`loogle` exactly where it
was** (`9f11169`), its master not having advanced since July; loogle is not in `defaultTargets`,
so a plain `lake build` never touches it. `lake exe cache get` fetched 8906 of 8908 oleans.

**The two it did not fetch include `Mathlib.olean` itself**, so a scratch file that says
`import Mathlib` now fails with `failed to read file … incompatible header` against the stale
root left by the previous pin — and `lake exe loogle` with it. Import the specific modules
instead; `lake build Mathlib` is still banned and was not run. See "One regression" below.

### Reading the diff before reading the errors

The Mathlib diff is large — 5318 files, +96077/−62234 — so two mechanical passes were made
*before* building, and both paid for themselves:

* **541 old→new deprecation pairs** were extracted from the diff (743 added `@[deprecated]`
  lines) and intersected with every identifier in the repository. The only true hit was
  `Ideal.comap_ne_bot_of_integral_mem → Ideal.under_ne_bot_of_integral_mem`, which is exactly
  the one deprecation warning the build later produced. The rest were tail-name collisions
  (`add_apply`, `coeff_zero`, …).
* **Every Mathlib path cited in a `ToMathlib/` module docstring** (160 of them) was tested for
  existence. Thirty-one are missing, and thirty of those are the "new file" destinations the
  docstrings declare as such; the thirty-first, `Mathlib/Logic/Nontrivial/Basic.lean`, had
  *moved*. That is the check that caught the module rename, and it is the one to re-run at every
  bump.

A third pass answered the question the prompt actually asks — **did any definition this project's
statements rest on change meaning?** Of the 159 Mathlib modules the repository imports directly,
nine have a changed `def`/`structure`/`class` line in the diff, and all nine are *additions*
(`Polynomial.divByMonicHom`, `PowerBasis.ofAdjoinSimpleEqTop`, `Equiv.Perm.decomposeFin'`,
`AdjoinRoot.compAlgEquiv`, `nontrivialPSumUnique`), an attribute (`@[no_expose]` on
`Infinite.natEmbedding`), a whitespace shift (`MvPolynomial.eval₂AlgHom`) or the deletion of
deprecated aliases (`IsContDiffImplicitAt`). None of `Polynomial.rootMultiplicity`,
`Matrix.IsSymm`, `Matrix.IsHermitian`, `Matrix.diagonal`, `Module.finrank`, `Fintype.balance`,
`Finset.univ` — the Mathlib constants the comparator's statements mention — is touched anywhere
in the diff. **No statement of this repository changed meaning in the move**, and the comparator
run below re-certifies the fifteen unconditional ones from the text export.

### The eight compile failures

They surfaced in **four waves**, each unblocked by the previous one, which is the practical
lesson: a bump is not finished when the first clean build appears.

1. `ToMathlib/Logic/Nontrivial/Basic.lean` → **`ToMathlib/Basic/Nontrivial/Basic.lean`**.
   Mathlib grew a top-level `Mathlib/Basic/` folder (#39703) and `Logic/Nontrivial/{Basic,Defs}`
   moved into it. The rename visited the five places `.claude/library-rules.md` prescribes:
   the file, `ToMathlib.lean` (re-sorted), the one consumer
   (`FiniteFreeCurves/Geometry/EntropyCriterion.lean`), the Appendix A.1.3 row and the directory
   census. The module docstring's merge-cost argument survives verbatim, because
   `Mathlib/Basic/Nontrivial/Basic.lean` still imports `.../Defs.lean` directly.
2. `ToMathlib/RingTheory/KrullDimension/Integral.lean`:
   `Ideal.isMaximal_comap_of_isIntegral_of_isMaximal` has been repurposed for a bare `RingHom`
   plus an `IsIntegral` proof; the algebra form is now
   `Ideal.isMaximal_under_of_isIntegral_of_isMaximal`.
3. `ToMathlib/RingTheory/DedekindDomain/NarrowClassGroup.lean`: the same `comap → under`
   migration, twice — `Ideal.mem_comap.1 (h ▸ hu)` became `(Ideal.mem_under A P).1 (h ▸ hu)`
   (both `A` and `P` are explicit, so the projection form is the recorded "projections cannot be
   used on functions" trap), and a `rw [← RingHom.ker_eq_comap_bot]` needed `Ideal.under_def`
   in front of it. The hypothesis was renamed `hPcomap → hPunder` to match what it now says.
4. `ToMathlib/NumberTheory/FunctionField/RiemannRoch.lean`: `convert this using 2 with q` +
   `simp [hf, Algebra.smul_def]` became **`exact this`** — `linearIndependent_smul` now matches
   on the nose. It must stay a `have … ; exact this` though: collapsing it to a term makes
   elaboration unify the expected type eagerly and time out at `whnf`, so the file now carries a
   comment saying so.
5. `ToMathlib/NumberTheory/FunctionField/Adele.lean`: `↥(adeleSubspace (D + Finsupp.single p 1))`
   stopped elaborating ("cannot coerce to sort"); four occurrences needed the ascription
   `(D + Finsupp.single p 1 : Divisor k F)`, which is what the rest of that file already wrote.
6. `ToMathlib/NumberTheory/FunctionField/Affine.lean`:
   `MvPolynomial.ringKrullDim_of_isNoetherianRing` counts variables with `ENat.card` now, so
   `Nat.card_eq_fintype_card` became `ENat.card_eq_coe_fintype_card`.
7. `FiniteFreeCurves/Geometry/LocalEquation.lean`: `congr 1` on `p.coeff d = q.coeff d` now stops
   at the *function* equality `p.coeff = q.coeff`, so `Polynomial.funext` reported a stuck
   `Infinite ?m`. **Pinning `(R := ℝ)` was the wrong fix** and said so — it produced an honest
   type mismatch naming the real goal — and `congr 2` is the right one.
8. `FiniteFreeCurves/Geometry/Singularities.lean` (fourth wave, unblocked by 7):
   `rw [h0, map_zero, taylor_coeff_zero] at e0` now fires `map_zero` on the *left*-hand
   `(taylor x₀ f).coeff 0`, leaving a stray `ZeroHomClass (ℕ →₀ ℝ) ℕ ℝ` goal and a baffling
   failure of the next rewrite. Putting the `coeff` lemma first —
   `rw [h0, taylor_coeff_zero, map_zero]` — leaves `map_zero` only one place to fire.

### Two mechanical sweeps

* **Lean core renamed the `if`/`dif` lemmas**: `if_pos → ite_eq_left`, `if_neg → ite_eq_right`,
  `dif_pos → dite_eq_left`, `dif_neg → dite_eq_right`, `if_true → ite_true`. All are drop-in and
  none collides with a namespaced Mathlib name, so one word-boundary `sed` did all **122
  occurrences in 26 files**. It lengthens every such line by four or five characters, and **nine
  lines then broke the hundred-column limit** — a warning only `lake build` reports, not
  `lake env lean`. Re-run the column check after any rename of this kind.
* `Mathlib.Data.Real.Basic` is a `deprecated_module` for `Mathlib.Basic.Real.Basic`
  (`FiniteFreeCurves/Polynomial/{RealRooted,Statistics}.lean`). Mathlib has 146 such modules at
  v4.34.0 and this was our only one; the check is one `grep` and belongs in the bump procedure.

### One statement got strictly stronger

The `unusedSectionVars` linter now fires where it did not, and it **cascades**: silencing it on
one theorem with `omit [IsDedekindDomain A] in` makes the next one warn, because the hypothesis
had only been reaching it through the first. Five statements of `NarrowClassGroup.lean` —
`isNarrowSquare_sq`, `isNarrowSquare_spanSingleton`, `isNarrowSquare_one`, `IsNarrowSquare.mul`
and `IsNarrowSquare.pow` — shed `[IsDedekindDomain A]` that way, one round at a time. That is a
strengthening, and the rule "keep hypotheses minimal" wanted it; no consumer changed.

### The comparator's `lean4export`

`lean4export` has to be built with *this project's* Lean. Its revision **`076e8e5`** ("chore:
bump toolchain to v4.34.0") already carries `leanprover/lean4:v4.34.0`, so — unlike the 4.33.1
setup, which had to overwrite a 4.33.0 revision's `lean-toolchain` — **nothing needs overriding
any more**. Its `Export/Parse.lean` is byte-identical (md5 `7e81a1db…`) to the revision
comparator itself pins, which is the condition the export format has to meet; in fact every
revision from `15f6055` to `6cea977` has the same `Export/Parse.lean`. `comparator/README.md`
and `comparator/run.sh` say so now.

### What the bump did *not* bring

The reason the user gave for authorising it was that "the algebraic geometry the remaining
milestones need does not exist at v4.33.1 and is being written upstream". **It still does not
exist.** `Mathlib/AlgebraicGeometry/` holds exactly 140 files at v4.33.1, at v4.34.0 *and* at
v4.35.0-rc2, with **no file added** between them; the 88 that changed total +656/−673 and are
cleanups. Searching the whole v4.34.0 and v4.35.0-rc2 trees finds no `RiemannRoch`, no `genus`,
no `symmetricPower`, no `AbelianVariety`, no Picard group of a scheme, no `ringKrullDim = trdeg`
and no projective space. Quasi-coherent and locally free sheaves of modules
(`Algebra/Category/ModuleCat/Sheaf/LocallyFree.lean`, with `QuasiCoherentData`) and Čech and
Mayer–Vietoris sheaf cohomology (`CategoryTheory/Sites/SheafCohomology/`) do exist — but they
existed at v4.33.1 too, and neither is wired to `Scheme`. **M6 should weigh that**: nothing
upstream moved towards the keystone in six weeks, and moving the pin again in the hope of it is
not a plan.

### One regression, and the one thing this session could not repair

**`Mathlib.olean` — the root aggregator — is not in the v4.34.0 cache.** `lake exe cache get`
fetches 8906 of 8908 files and reports "some files were not found in the cache" for the rest,
both on the first run and on a second; what is left on disk is the stale v4.33.1 root. Two
documented tools are down as a result:

* a scratch file that says `import Mathlib` fails with `failed to read file …, incompatible
  header`. Importing the specific modules works, and is what this session did throughout;
* **`lake exe loogle` fails the same way at run time.** Loogle's own sources compile against
  v4.34.0 without a murmur — `lake build loogle:exe` succeeds in 39 jobs, and `lake update` left
  its revision alone — but the executable loads `Mathlib.olean` to build its search index.

The repair is a single import-only module build: `Mathlib.lean` is 8529 `public import`s and
nothing else, and every one of its dependencies is already cached. But the command for it is
`lake build Mathlib`, which `.claude/commands.md` forbids outright, so **it was not run** and the
decision is the user's. Until then, Mathlib search is `grep -rn` over
`.lake/packages/mathlib/Mathlib` — which that file already calls "often the fastest way" —
together with `exact?`, `apply?`, `rw?` and `#check @Name`.

### Verification

* `lake build` → **`Build completed successfully (4053 jobs)`**, the only warning being the known
  `sorry` at `HeltonVinnikov/Hanselka.lean:102`.
* `grep` over the five libraries finds **exactly one `sorry` term**, `Hanselka.lean:104`, the
  documented stub for `isPicZeroDivisible`; `comparator/Challenge.lean`'s sixteen are the
  challenge half and do not count.
* `#print axioms` on thirty-nine declarations — the nine headline ones, the nineteen this
  session touched and the eleven of M4 — gives `[propext, Classical.choice, Quot.sound]` everywhere
  except `FiniteFree.exists_symm_pencil`, `FiniteFree.exists_represents_and_eigenbasis`,
  `HeltonVinnikov.classGroup_exists_pow_eq` and `HeltonVinnikov.isPicZeroDivisible`. **That is
  the score before the bump, unchanged.**
* **The comparator passes at v4.34.0**, on both configs: `./comparator/run.sh` matches the
  fifteen unconditional statements against the challenge, audits the axioms over the whole
  proof-term closure, replays a fresh text export through the Lean kernel and says *"Your
  solution is okay!"*; `comparator/config-assumption.json` does the same for paper eq. (9)'s real
  symmetric form, permitting `sorryAx`.
* The census is unchanged, recomputed mechanically: **116 modules, 578 lemmas, 69 definitions**,
  and 36 `ToMathlib` modules imported by `FiniteFreeCurves/`. Nothing was added or removed.
* `make` in `papers/` → a **227-page** PDF with all four guards passing; pages 12, 216 and 222 —
  the three the session changed — rendered at 400 dpi and read.
* Nothing committed.

### Files touched

Eight Lean modules fixed, one renamed, twenty-six swept by the `if`/`dif` rename, two import
lines changed; `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`; `CLAUDE.md`,
`README.md`, `.claude/commands.md`, `.claude/mathlib-pitfalls.md`, `.claude/library-rules.md`,
`.claude/helton-vinnikov.md`; `comparator/README.md`, `comparator/run.sh`;
`papers/chapter-1/section-2/subsection-1.tex`, `papers/chapter-A/section-1/subsection-3.tex`,
`papers/chapter-A/section-2/subsection-1.tex`; the plan and the `hanselka-4-1-programme` memory.

**M6 is next**: the feasibility spike, read-only research, with a written go/no-go for M7 — and
with the finding above as its first input.

---

## Tenth follow-up prompt — M6: the feasibility spike on the keystone

> Please work on M6. Please take special care of the correctness of definitions and theorems
> along with code quality as the codebase is getting large.

M6 of `~/.claude/plans/let-s-remove-the-sorry-expressive-dongarra.md` is a **read-only research
session** with one deliverable: a written go/no-go verdict for M7, the keystone
(`Pic⁰` is divisible), after testing three candidate reformulations that might avoid the family
of Riemann–Roch spaces. No Lean was written; nothing in the five libraries changed, and the
build, the axiom score and the one `sorry` are exactly as M5 left them.

**The verdict is NO-GO for M7 as specified.** The reasons are below, and they are stronger than
"the pieces are missing": two of the three candidates were traced to the *same* obstruction
rather than to a different one, and the third was shown to be a dead end on mathematical grounds
that do not depend on Mathlib at all.

### The substrate, audited at v4.34.0

M5's finding was that `Mathlib/AlgebraicGeometry/` holds exactly 140 files at v4.33.1, v4.34.0
and v4.35.0-rc2 with no file added. This session audited *what is in them* against the seven
things M7 needs. `AlgebraicGeometry/` is 49 571 lines in total, so these are absences in a
developed subject, not in an empty one.

| M7 needs | At v4.34.0 |
|---|---|
| properness ⟹ closed image | **present**: `Scheme.Hom.isClosedMap` from `UniversallyClosed`, and `IsProper (Proj.toSpecZero 𝒜)` for `Algebra.FiniteType (𝒜 0) A` |
| `ℙⁿ` | absent; `MvPolynomial.gradedAlgebra` is a deliberate non-instance, so `Proj` of it is mechanical but unwritten |
| the curve as a projective scheme | absent; `Scheme.GlueData` exists but has no binary helper and no worked example anywhere in Mathlib, and nothing identifies a glued object's points with valuation subrings or its generic stalk with `F` |
| dimension of a scheme | **absent outright**. `topologicalKrullDim` exists with ten lemmas; there is no `dim` of a scheme, no `dim = trdeg` (`Algebra.trdeg` exists and is never compared with `ringKrullDim`), no dimension of a product, no invariance under an integral extension |
| fibre dimension, semicontinuity | absent; no occurrence of either idea anywhere in `Mathlib/AlgebraicGeometry/` |
| symmetric powers / quotient by a finite group | absent as schemes — but see "the cheap one" below |
| the family `B ↦ L(nB)` | the **vocabulary** exists and the **theory** does not: `X.Modules = SheafOfModules X.ringCatSheaf` is defined, `SheafOfModules.IsQuasicoherent` and `IsLocallyFree` are defined on an arbitrary site, and `M.tilde : (Spec R).Modules` is constructed — but there is no invertible sheaf, no `Pic` of a scheme, no `O(D)` of a divisor, no cohomology of a coherent sheaf, no `h⁰`, no base change, no relative `Proj` and no `ℙ(E)`. Nothing computes with any of it. |
| finiteness of `Pic⁰[n]` (one finite fibre) | absent; `CategoryTheory/Galois/` is a complete abstract Galois-category theory and is never connected to schemes |

Two entries are worth correcting against what earlier records said. **"Coherent sheaves do not
exist" is too strong** — the definitions do exist, abstractly and for a scheme; what does not
exist is a single theorem computing with them. And `AlgebraicCycle/Basic.lean` is still four
declarations (an `abbrev`, a pushforward and its identity law), so there is no rational
equivalence and no divisor class group of a scheme.

### Candidate 1 — ordinary powers instead of symmetric powers: **does not address the obstruction**

The plan's hope was that `X^g × X^{ng}` avoids quotient schemes, products of schemes being
present. It does, but that is not where the difficulty is.

*Closedness of `W` is untouched by the choice.* `W = {(B, D) : D ∼ nB}` is the locus where
`h⁰(nB - D)` jumps from `0` to `1` — the degree is zero, so those are the only two values — and
"the locus where `h⁰ ≥ 1` is closed" is upper semicontinuity, a statement about a *family* of
divisors. Replacing `Sym` by a product changes the ambient space and not the predicate, so `W'`
is closed for exactly the reasons `W` is, and neither is available. Equivalently:
`W = {(B, D) : D ∈ |nB|}` is the incidence variety of the family of linear systems `B ↦ |nB|`,
which is the family.

*And it costs something.* `X^{ng} → Sym^{ng} X` is the quotient by `S_{ng}`, so the preimage of
an irreducible closed set is `S_{ng}`-stable with its components permuted transitively — it is
equidimensional but usually reducible. (`{p₀ + x : x ∈ X} ⊆ Sym² X` pulls back to
`({p₀} × X) ∪ (X × {p₀})`.) So `W'` is not irreducible and the final step — a closed irreducible
image of full dimension in an irreducible target is the target — has to be redone with a
component argument.

*The cheap one, recorded for any future attempt.* The quotient is in any case the least of the
problems, because **the symmetric power of an affine scheme needs no quotient-scheme theory**:
`Sym^d (Spec A) = Spec ((A^{⊗d})^{S_d})`, an ordinary `Spec` of an invariant subring.
`Algebra.IsInvariant` and `PiTensorProduct` are both in Mathlib; what is missing is only
Noether's finiteness of invariants and the gluing of the affine pieces of `Sym^d X`. So
candidate 1 solves a problem that was not the gating one and can be had more cheaply than it
proposed.

### Candidate 2 — fixed-class linear systems: **a dead end, and now provably so**

The book already warned that this turns the keystone into an intersection number
(`ssec:outlook-hv`, last paragraph). This session confirmed it, sharpened it, and identified the
number.

Fixing the class removes the family, and the statement becomes fully elementary — it can be
written in the M2/M3 vocabulary this repository already has, with no `Pic` quotient and no
scheme:

> for `D` effective of degree `ng`, some `h ≠ 0` in `L(D)` has `div h + D` an `n`-th multiple in
> the monoid of effective divisors.

(From `D ∼ nB` take `h = f⁻¹` where `div f = D - nB`; then `div h + D = nB ≥ 0`, so `h ∈ L(D)`,
and conversely.) By M3's sharp Riemann–Roch `ℓ(D) = ng + 1 - g`, so the complete linear system
`|D|` is a `ℙ^{ng-g}`, of dimension `(n-1)g`, inside `Sym^{ng} X` of dimension `ng`; and the
locus of `n`-th multiples is the image of `Sym^g X`, of dimension `g`. Since
`(n-1)g + g = ng`, the intersection has **expected dimension zero**, which is precisely the case
where non-emptiness is not a dimension statement. Two `g`-dimensional subvarieties of a
`2g`-dimensional variety generically miss each other; what makes these two meet is that the
intersection number is `n^{2g}`, which is `#Pic⁰[n]` — Poincaré's formula, i.e. the cohomology
of the Jacobian. So the hidden input of any "Riemann–Roch only" proof is exactly the object the
programme is trying to avoid. For `n = 2, g = 1` the count is visible: two curves in the surface
`Sym² X` meeting in `2² · 1 = 4` points, which is `#E[2]`.

### Candidate 3 — build the family by hand: **not cheaper than the general theory**

`deg nB = ng ≥ 2g-1` for `n ≥ 2`, so `ℓ(nB)` is *constant*, and the family is a vector bundle of
rank `ng+1-g` rather than a merely coherent sheaf. That is real, and it is M3's contribution to
the keystone. But it does not make the family constructible by hand:

* its base is `Sym^g X`, which does not exist; with candidate 1's `X^g` instead, the base is a
  `g`-fold product of a curve that does not exist as a projective scheme either;
* a rank-`(ng+1-g)` vector bundle on it *is* a locally free sheaf — the notion Mathlib defines
  and about which it proves nothing — and "describing it without a general theory" means
  exhibiting an open cover and transition matrices, then proving that the incidence locus is
  closed, which is the semicontinuity statement again, now by hand and in coordinates;
* and the dimension count that follows still needs the dimension theory that is absent.

### A fourth route, checked because it would have avoided properness: **also blocked**

Everything the application needs is the class group of an *affine* chart (M4 goes
`Pic⁰ → Cl(R)`), and affine varieties need no properness — Chevalley gives a constructible
image, and a constructible dense subset of an irreducible *group* variety generates it in two
steps. That fails here for a structural reason: the target of the map is a class group, not a
variety, and the two-step argument needs to translate a linear system by a *generic* class,
which is a dimension count over the Picard variety. The group structure cannot be used until
`Pic` is a variety, which is the same wall. Recorded so that the affine shortcut is not tried
again.

### Why the plan's `W` escapes the warning, and what the escape costs

This is the finding worth keeping, because it explains the shape of the whole problem. Candidate
2 fails because it fixes `D` and asks a zero-dimensional intersection to be non-empty. The
incidence variety escapes that by **varying `D` as well**: `pr₂ : W → Sym^{ng} X` is then a map
between varieties of the *same* dimension `ng`, and surjectivity follows from properness,
irreducibility and one finite fibre — a dimension argument, with no intersection number. The
price of the escape is exactly that `W` must be closed in the product, i.e. the family. The
trade is sharp: **either fix the class and pay an intersection number, or vary it and pay a
family.** There is no third position, and that is why the three candidates collapse to two
obstructions and then to one.

### Cost, honestly

Seven items, with estimates calibrated against comparable Mathlib subsystems
(`RingTheory/KrullDimension` is 1 118 lines, `RingTheory/DedekindDomain` 6 774,
`AlgebraicGeometry/Morphisms` 9 932):

| piece | estimate |
|---|---|
| `ringKrullDim = trdeg` for f.g. domains, invariance under integral extensions, dimension of a product | 800–1 500 |
| dimension of a scheme, Chevalley's fibre-dimension theorem, semicontinuity, "closed irreducible of full dimension is everything" | 2 000–4 000 |
| `ℙⁿ` as `Proj (MvPolynomial)` with its dimension and integrality | 500–1 000 |
| the curve as an integral projective scheme with function field `F` and points `Place k F` | 2 000–4 000 |
| `Sym^d X` (or `X^d` with component bookkeeping) | 500–3 000 |
| the family `B ↦ L(nB)`, `O(D)`, and `W` closed | 3 000–6 000 |
| finiteness of `Pic⁰[n]`, or generic smoothness | 1 500–4 000 |

That is **10 000–23 500 lines of new general-purpose algebraic geometry** — a quarter to a half
of Mathlib's entire `AlgebraicGeometry/` folder, and a third to two-thirds of this repository's
33 316 lines of Lean, in a subject where the repository currently has no foothold at all. None
of it is specific to this problem; all of it is Mathlib-wide infrastructure that Mathlib itself
is years from. That is the verdict: not "hard", but "a different project".

### What M3 bought, and it was not wasted

One of the keystone's inputs *is* in place, and it is the one that would have been least
obvious: `riemannRochDim_eq_of_le_deg`, the sharp `ℓ(D) = deg D + 1 - g` for `deg D ≥ 2g-1`, is
exactly what makes the fibres of `pr₁` equidimensional (`deg nB = ng ≥ 2g-1` for `n ≥ 2`), and
an unspecified Riemann constant will not do, since `g` is not known in advance. The function-field
development stands on its own: **11 modules, 3 284 lines, 201 lemmas and 42 definitions** —
a third of `ToMathlib`'s lemmas — covering places, divisors, `deg (div x) = 0`, `L(D)`, the
finiteness of `ℓ(D)`, the genus, Riemann's inequality, Weil's adeles, the index of speciality,
Weil differentials, the Riemann–Roch theorem, the Picard group and the comparison with the class
group of an affine chart. **Mathlib has no Riemann–Roch of any kind**, so this is the standing
contribution of the programme regardless of what happens to the `sorry`.

### Recommendation

Take the plan's designated off-ramp. The programme stops at M4's honest `sorry`,
`HeltonVinnikov.isPicZeroDivisible`, which names a classical theorem, mentions no object of this
package, and is reached by exactly two declarations of the main library. M8 (the bookkeeping for
a discharged `sorry`) does not arise. The productive successor to M7 is not more geometry but
**upstreaming `ToMathlib/NumberTheory/FunctionField/`**, which is a Mathlib-shaped contribution
already written, already unconditional, and already mirroring Mathlib's own paths. That is a
recommendation and not a decision: while planning M5 the user ruled that Riemann–Roch is *not*
to be prepared for upstream now and stays in `ToMathlib/`. That ruling was made when a spike,
not library code, was the next thing; the spike has now reported, so the question is the user's
to reopen or to leave closed.

### Verification

* No Lean changed. `lake build` → `Build completed successfully (4053 jobs)`, sole warning
  `HeltonVinnikov/Hanselka.lean:102:8: declaration uses 'sorry'`.
* Exactly **one** `sorry` term, `HeltonVinnikov/Hanselka.lean:104`.
* `#print axioms` re-run on twelve declarations (the two subproject statements, the two that
  carry the assumption, and eight headline results): unchanged. In the **main library** `sorryAx`
  reaches `FiniteFree.exists_symm_pencil` and `FiniteFree.exists_represents_and_eigenbasis` and
  nothing else; in `HeltonVinnikov/` it reaches `isPicZeroDivisible`, which *is* the `sorry`, and
  `classGroup_exists_pow_eq`, which is derived from it. `FiniteFree.RealRooted.conv`,
  `exists_atom_of_two_le_rootMultiplicity_conv`, `heltonVinnikovHermitian`, `defect_nonneg`,
  `defect_eq_zero_iff`, `splitsIntoLines_curvePoly_iff`, `sum_sq_jacobian_eq_iff` and
  `invFisher_eq_iff_entropyPower_eq` are all `[propext, Classical.choice, Quot.sound]`.
* Census unchanged: **116 modules, 578 lemmas, 69 definitions**.
* `make` in `papers/` → a **228-page** PDF (one more than M5's 227, the verdict being the only
  addition) with all four guards passing; pages 197, 200 and 201 — the three the session changed
  — rendered at 400 dpi and read, all clean.
* Nothing committed.

### Files touched

`records/20260922_013530/summary.md` (this section);
`papers/chapter-15/section-1/subsection-3.tex` (the sharpened warning, the escape and its price,
and the verdict — and the divisor of the warning paragraph renamed from `F` to `D`, `F` being the
function field everywhere else in the chapter);
`papers/chapter-A/section-2/subsection-1.tex` (the assumption row of the status table now records
that the question has a verdict);
`.claude/helton-vinnikov.md` (the M6 section); the plan; the `hanselka-4-1-programme` memory and
the `MEMORY.md` hook. **No Lean file was touched.**

---

## Eleventh follow-up prompt — M7 reopened, and G0a: the keystone spike

> Then the we should really discuss on how to achieve that. Let's make a plan to implement them,
> possibly in a neat way.

The user read M6's no-go and **chose to pay the cost**, so M7 is reopened. The plan file now
carries the chain **G0–G7**, rearchitected around three simplifications, and the user chose to
start with **G0a**, the spike on the harder of the two keystones. This section is the plan's
rationale and G0a's verdict.

### The three simplifications (why the rearchitected M7 is smaller than M6's estimate)

1. **The section ring — the curve is already in the library.** `⊕_{m≥0} L(mA)` for
   `deg A ≥ 2g+1` is a finitely generated graded `k`-algebra built out of M3's Riemann–Roch
   spaces, and `X = Proj` of it. No gluing, no `Scheme.GlueData`, no two-chart model, no `ℙⁿ` —
   and Mathlib's `IsProper (Proj.toSpecZero 𝒜)` gives **properness free**, which is the piece
   that classically costs elimination theory.
2. **The fixed-space trick dissolves M6's gating item.** `L(A - E) ⊆ L(A)` *because `E` is
   effective*, so twisting by a fixed `A` of large degree turns the family `B ↦ L(nB)` into a
   family of subspaces of **one** finite-dimensional space, of constant dimension once
   `deg(A-E) ≥ 2g-1`: a map to a Grassmannian, and the incidence variety a determinantal locus.
   Linear algebra and rank conditions in place of quasi-coherence, base change and
   semicontinuity.
3. **Dimension theory can stay at the ring level — and M6's audit was wrong about Chevalley.**
   Mathlib *has* it for rings: `isConstructible_range_comap` for a finitely presented ring map
   (`RingTheory/Spectrum/Prime/Chevalley.lean`; the audit found the file and not its content).
   Every space here is presented by an explicit `k`-algebra, so dimension is `ringKrullDim`, and
   the only missing theorem is `ringKrullDim = trdeg` for finitely generated domains.

### G0a — the verdict is **GO**, and the second keystone evaporates

M6 recorded that the count needs one non-empty **finite** fibre of `pr₂`, i.e. the finiteness of
`Pic⁰[n]`, for which every published proof uses the Jacobian as an abelian variety. **That input
is not needed.** What is needed is that *one* fibre is finite *at one point*, and that is a
**first-order** statement, not a global one — and in characteristic zero it is elementary and
purely local.

**The rigidity computation.** Let `B₀ = p_1 + … + p_g` be reduced effective of degree `g` with
`ℓ(B₀) = 1`, and let `{B_t}` be a family of effective divisors of degree `g` through `B₀` with
`nB_t ∼ nB₀` for every `t`. Choose `f_t` with `div f_t = n(B_t - B₀)`, normalised by `f_{t₀} = 1`;
`f_t` is then determined up to a scalar, and changing the scalar changes what follows by a
constant only.

* `div f_t + nB₀ = nB_t ≥ 0`, so **`f_t ∈ L(nB₀)` for every `t`** — a *fixed* finite-dimensional
  `k`-space — and therefore `u := (d/dt) f_t |_{t₀}` lies in `L(nB₀)` too.
* Locally at `p_i`, with parameter `z` and `p_i(t)` the moving point, `f_t = ((z - a_i(t))/z)^{n}·h_t`
  with `h_t` a unit and `h_{t₀} = 1`. Differentiating at `t₀` (where `a_i = 0`):
  `u = -n α_i / z + (regular)`, with `α_i = a_i'(t₀)`. **So `u` has at worst a *simple* pole at
  each `p_i`, however large `n` is** — the `n` comes out as a factor, not as a pole order.
* Hence `u ∈ L(B₀)`, and `ℓ(B₀) = 1` gives `u ∈ k`. A constant has no principal part, so
  `n α_i = 0`, and in characteristic zero `α_i = 0` for every `i`. The family is stationary.

So the fibre of `pr₂` through `(B₀, [1])` has **zero tangent space**, hence is zero-dimensional
there; upper semicontinuity of fibre dimension then makes the *generic* fibre finite, and
`dim pr₂(W) = dim W = ng` follows. **One good point suffices** — no genericity argument, and no
`Pic⁰[n]`.

Three details checked, because each could have broken it:

* *Non-reduced `B₀`.* If `B₀ = Σ m_i p_i` and the multiplicity-`m_i` point splits into moving
  points `p_{ij}(t)` of multiplicities `m_{ij}`, the same expansion gives
  `u = -n(Σ_j m_{ij} α_{ij})/z + regular` — still a simple pole, but the conclusion is only that a
  *weighted* sum of velocities vanishes. **That is why `B₀` must be taken reduced**, where the
  weighted sum is `α_i` itself.
* *The normalisation.* `f_t` is unique up to `c(t) ∈ k^*`; replacing it changes `u` by the
  constant `c'(t₀)`, which does not move any principal part. So `u` is well defined modulo `k`
  and the argument is independent of the choice.
* *Existence of the good point.* A reduced effective `B₀` of degree `g` with `ℓ(B₀) = 1` exists,
  and the proof is in the library's own vocabulary: `ℓ(B₀) = 1 ⟺ i(B₀) = 0` by Riemann–Roch at
  degree `g`, and building `B₀` one point at a time works because if `Ω(B_j + p) = Ω(B_j)` for
  every `p` outside the support, then any `0 ≠ ω ∈ Ω(B_j)` lies in `Ω(B_j + Σ_{p∈S} p)` for every
  finite `S` — the adeles split over distinct places — and that contradicts `i = 0` in degree
  `≥ 2g-1`. All of `speciality`, `speciality_eq`, `riemannRochDim`, `Ω(D)` and the adelic
  splitting are already in `ToMathlib/NumberTheory/FunctionField/`.

**A fourth consequence, which reverses one of M6's judgements.** M6 rejected candidate 1
(ordinary powers in place of symmetric powers) as addressing the wrong obstruction. It is now
*positively wanted*: a first-order deformation of a point of `X^g` is just `g` pairs (place,
tangent vector), and the tangent vector at a place is `𝔪_p/𝔪_p²` for a discrete valuation ring
the library already has — whereas the same computation on `Sym^g X` needs that variety's local
structure. So the source of the incidence variety should be `X^g`, and only the *target* need be
`Sym^{ng}X`, whose irreducibility is what makes `W` irreducible (the fibres of `pr₁` are the
linear systems `|nB| ≅ ℙ^{(n-1)g}`).

### The three routes that were tested and are **not** needed

* **Riemann–Hurwitz in a pencil.** The lead is real and the bound is correct: in a pencil whose
  base locus is `n`-divisible, an `n`-divisible member is a fibre of `φ : X → ℙ¹` all of whose
  points have `e_p ≥ n`, contributing `≥ d'(1-1/n)` to a total ramification of `2g-2+2d'`, so at
  most `(2g-2+2d')/(d'(1-1/n))` members of the pencil are `n`-divisible — for `n = 2`, at most
  `4 + (4g-4)/d'`. **But it does not promote.** A positive-dimensional family of `n`-divisible
  members meets each line in finitely many points, so no line carries infinitely many and no
  contradiction follows; promoting the bound to a system of dimension `≥ 2` is equivalent to the
  classical finiteness of everywhere-`n`-tangent hyperplanes, which is not elementary. Recorded
  so that it is not tried again.
* **The logarithmic derivative.** `f ↦ df/(nf)` *is* injective on `{f : div f ∈ n·Div}/(F^*)^n`
  in characteristic zero (if `df/f = n·dh/h` then `d(f/h^n) = 0`, so `f/h^n ∈ k^* = (k^*)^n`), and
  it lands in differentials of the third kind with **integer** residues. But the target modulo
  `dlog(F^*)` is an extension of `Pic⁰` by `H⁰(Ω)`, so it is not finite, and the map recovers
  exactly `Pic⁰[n] ⊆ Pic⁰` — no new information. Dead end.
* **Finiteness of `Pic⁰[n]` itself.** Worth recording in its cleanest form, since it is what the
  literature proves: `Pic⁰[n] ≅ {f ∈ F^* : every valuation of f is divisible by n}/(F^*)^n`,
  because `k^* = (k^*)^n` for `k` algebraically closed. **It is no longer on the critical path.**

### Residual risk of the new route

The computation is first-order, so the formalisation needs *some* deformation formalism: the
`k[ε]`-points of `X^g`, and the divisor of a unit of `F ⊗_k k[ε]`. That is the one place where
the route is not already in the library's vocabulary, and it is where G0b and G2 should be
designed to meet it. It is small compared with what it replaces — finiteness of `Pic⁰[n]` would
have required the Jacobian as a projective variety, the theta divisor and its ampleness, and the
theorem of the cube.

### Verification

No Lean changed; the build, the census, the single `sorry` and the axiom score are as the tenth
follow-up left them — `lake build` clean at 4053 jobs with the sole `Hanselka.lean:102` warning,
one `sorry` term, 116 modules / 578 lemmas / 69 definitions. `make` in `papers/` → a **229-page**
PDF with all four guards passing; page 201, the one the session changed, rendered at 400 dpi and
read, and page 202 checked for reflow.

### Files touched

`records/20260922_013530/summary.md` (this section); the plan file (M7 reopened as G0–G7, G0a
marked done, the cost table revised down to 5 800–10 100 lines);
`papers/chapter-15/section-1/subsection-3.tex` (two new paragraphs — the route being taken, and
the first-order argument — plus a clause recording that G0a *partly reverses* the book's own
judgement on ordinary powers: they are still the wrong answer to the closedness of `W`, and they
are the right source for the incidence variety); `.claude/helton-vinnikov.md`; the
`hanselka-4-1-programme` memory. **No Lean file was touched.**

---

## Twelfth follow-up prompt — G0b: the determinantal presentation of `Sym^d X`

> Please work on the next step. Please take special care of the correctness of definitions and
> theorems along with code quality as the codebase is getting large.

The next step, by the sequencing rule written into the plan at the end of the eleventh
follow-up, is **G0b**: settle whether

```
Γ_d = { V ≤ L(NA) : codim V = d ∧ dim (L(A)·V) ≤ ℓ((N+1)A) - d }
```

is exactly `{ L(NA - E) : E ≥ 0, deg E = d }`, so that `Sym^d X` can be presented as a
determinantal locus in a Grassmannian of the *fixed* space `L(NA)`. Like M6 and G0a this is a
**read-only spike**: scratch Lean only, no library code, no Lean file of the repository touched.

### Verdict: the question is **moot**, and the tool it was to be attacked with is the wrong one

Two findings, and the second is the one that matters.

**(i) The Castelnuovo/Hopf bound cannot prove `⊆`, and the slack is exactly `g`.** The bound in
question is the linear Kneser theorem (Hou–Leung–Xiang): for `k` algebraically closed in `F` and
`V, W` finite-dimensional `k`-subspaces of `F`, `dim (V·W) ≥ dim V + dim W - 1`. Applied here,
with everything in the non-special range,

```
dim (L(A)·V) ≥ ℓ(A) + dim V - 1 = (a+1-g) + (Na+1-g-d) - 1 = (N+1)a + 1 - 2g - d,
```

while a contradiction needs `> ℓ((N+1)A) - d = (N+1)a + 1 - g - d`. **The gap is `g`, exactly.**
So the bound is sharp enough precisely when `g = 0` — which is the classical fact that in genus
zero `Γ_d` *is* the catalecticant locus, `Sym^d ℙ¹ = ℙ^d`, and the condition is the equality case
(Vosper) of Kneser's theorem: `V + tV` small iff `V = p·k[t]_{≤N-d}`. For `g > 0` the sharp
statement in the same shape is **Gotzmann persistence**, which is how the Hilbert scheme is cut
out of a Grassmannian — a major piece of commutative algebra, and Macaulay's bound is for
polynomial rings, not for section rings of curves.

**(ii) `Sym^d X` does not have to be cut out by equations at all.** What the chain needs of
`Sym^{ng}X` is that it be **closed, irreducible, and of dimension `ng`** — not that it carry a
determinantal presentation. And it is closed *as an image*:

> `Sym^m X := the image of the morphism` `X^m → Gr(ℓ(M) - m, L(M))`, `q ↦ L(M - Σ qᵢ)`,

for a fixed `M` of large degree. The image of a projective variety under a morphism to a
separated scheme is closed; `X^m` is irreducible (a product of copies of an irreducible curve)
and the map is finite onto its image, because `E` is recovered from `L(M - E)` as its base
divisor — which is **(S1c)** below. So the dimension is `m` and nothing has to be proved about
equations. **G0b's question is therefore not on the critical path, and should not be pursued.**

### The tool that *is* right: the base-point-free pencil trick

The spike's positive finding. If `u₁, u₂ ∈ L(A)` have no common zero, the kernel of
`(f,g) ↦ u₁f + u₂g` on `L(D) ⊕ L(D)` is `L(D - A)`, embedded as `h ↦ (h u₂, -h u₁)`. Hence

```
dim (⟨u₁,u₂⟩ · L(D)) = 2 ℓ(D) - ℓ(D - A) = 2(d+1-g) - (d-a+1-g) = a + d + 1 - g = ℓ(A + D)
```

**on the nose**, provided `deg(D - A) ≥ 2g-1`. So a base-point-free *pencil* already generates,
and three things follow with no vector bundles, no `H¹` vanishing and no Castelnuovo–Mumford
regularity:

* **Projective normality in the range that matters.** `L(A)·L(D) = L(A+D)` as soon as
  `deg D ≥ deg A + 2g - 1` and `L(A)` is base-point-free. The usual proof of this
  (`H¹(M_A ⊗ O(D)) = 0` for the kernel bundle `M_A`) needs vector bundles on curves, Serre
  duality and a boundedness input; the pencil trick replaces all of it by one kernel
  computation. **This is a G2 input, and it was not budgeted for.**
* **The section ring is finitely generated, in degrees 1 and 2.** For `deg A ≥ 2g+1`,
  `L(A)·L(mA) = L((m+1)A)` for every `m ≥ 2` (the hypothesis is `(m-1)a ≥ 2g-1`, free), so
  `R(A) = ⊕_m L(mA)` is generated by `L(A) ⊕ L(2A)`. **Degree two is genuinely out of reach of
  the pencil trick** — `L(A)·L(A) = L(2A)` would need `deg A ≥ deg A + 2g-1`, i.e. `g = 0` — so
  `R(A)` is *not* shown to be generated in degree one, and **G2 must not assume it is**. It does
  not need to: Mathlib's `Proj` is defined for any graded ring, and
  `IsProper (Proj.toSpecZero 𝒜)` asks only for `Algebra.FiniteType (𝒜 0) A`, which the two-degree
  generation gives. Generation in degree one is needed only for an embedding in `ℙⁿ`, and the
  chain never embeds anything.
* **The `d = 1` case of `Γ_d` is true and elementary after all.** Sketched and checked at the
  level of the numerology, not formalized, and recorded because it corrects the first
  impression that the case needs vector bundles. Let `V = ker φ ⊆ L(NA)` be a hyperplane and
  suppose `ψ ≠ 0` kills `L(A)·V`. Then `v ↦ ψ(fv)` kills `V` for each `f ∈ L(A)`, so
  `ψ(fv) = λ(f)φ(v)` with `λ` linear and `λ ≠ 0` (else `ψ` kills `L(A)L(NA) = L((N+1)A)`);
  symmetry of `ψ(ff'v)` in `f, f'` gives `φ(f'v) = λ(f')θ(v)` on `L(A)·L((N-1)A)`. So
  `ker λ · L((N-1)A) ⊆ V`; if `ker λ` were base-point-free it would contain a base-point-free
  pencil (a finite union of proper subspaces does not cover a vector space over an infinite
  field), and that pencil times `L((N-1)A)` is all of `L(NA)` by the trick — contradiction. So
  `ker λ = L(A - p)` and `λ = ev_p`. Then the Koszul relation `f₁(f₂w) = f₂(f₁w)` gives
  `θ(f₁w) = f₁(p)θ'(w)` one degree down, and an induction on `N` (base `L(0) = k`) gives
  `θ = c·ev_p`, whence `φ = c·ev_p` and `V = L(NA - p)`. The inputs are the pencil trick, sharp
  Riemann–Roch, and `L(A)` separating points. **`d ≥ 2` was not settled and is not needed.**

### What was written and proved in Lean

A 180-line scratch file (`lake env lean`, clean — **no errors and no warnings**), holding five
theorems with complete proofs. These are the statements G2, G3 and G4 will actually consume;
none of them is in the library yet, and **no library file was touched**.

* **(S1b)** `exists_ord_eq_neg_of_le_deg` — with `2g ≤ deg D`, no place is a base point of
  `L(D)`: there is `v ∈ L(D)`, `v ≠ 0`, with `ord_p v = -D p`. From sharp Riemann–Roch plus
  `Place.degree_eq_one`, as a strict inclusion `L(D - p) < L(D)` of finite-dimensional spaces.
* **(S1c)** `riemannRochSpace_sub_le_sub_iff` — `L(M - E) ≤ L(M - E') ↔ E' ≤ E`, under
  `2g ≤ deg (M - E)`. **This is the injectivity that makes the Grassmannian picture faithful**,
  and it came out needing *no* effectivity hypothesis on `E` or `E'` (the `0 ≤ E` the statement
  was drafted with is not used — the linter said so).
* **(S2)** `map_mulLeft_riemannRochSpace` — `z • L(D + div z) = L(D)` as a `Submodule.map` along
  `LinearMap.mulLeft k z`. This is the submodule form of the existing
  `riemannRochDim_add_divisor`, **whose proof already contains it as an unnamed `have`**; when
  G2 lands it should be extracted rather than duplicated. It is what makes the fibre
  `ℙ(L(nB)) → Gr`, `[f] ↦ f·L(M - nB) = L(M - div f - nB)`, a morphism given by minors of a map
  that is *linear in `f`*.
* **(S3)** `forall_mul_mem_riemannRochSpace_iff` — the transporter: `{h : h·L(M-B) ⊆ L(M)}` is
  exactly `L(B)`. **This is what realises the varying family `B ↦ L(nB)` inside the fixed
  `Hom(L(M - nB), L(M))`**, with no sheaf, no quasi-coherence and no base change: the family is
  a kernel of constant rank, hence a subbundle.
* **(S4)** `exists_forall_eq_mul_iff` — for `V ≠ ⊥`, a linear `φ : V →ₗ[k] F` is multiplication
  by a field element iff `φ(v)·w = φ(w)·v` for all `v, w ∈ V`. **Multiplicativity is a linear
  condition on `φ`**, so "this subspace of `Hom` is a Riemann–Roch space" is cut out by linear
  equations — the last thing the family needed. Proof: `h := φ(v₀)/v₀`. Needs no
  function-field hypothesis at all (`omit`ted).
* **(S5)** `eq_mul_of_mul_add_mul_eq_zero` — the base-point-free pencil trick itself, in the
  elementary form "`u₁f + u₂g = 0` with `f, g ∈ L(D)` implies `f = h u₂`, `g = -h u₁` for a
  single `h ∈ L(D - A)`". The hypothesis is the divisorial coprimality
  `∀ p, ord_p u₁ + A p = 0 ∨ ord_p u₂ + A p = 0`; **membership of `u₁, u₂` in `L(A)` is not
  used**, nor are `CharZero k` and `IsAlgClosed k` (all three `omit`ted after the linter
  reported them). The proof is order arithmetic: at a `p` where `u₂` does not vanish the
  inequality is immediate, and where it does, `ord u₁ + ord f = ord u₂ + ord g` transfers it to
  `g`.

### Two small gaps in the library, found in passing

* **`FunctionField.Place.ord_neg` does not exist** — `Place.lean` has `ord_one`, `ord_mul`,
  `ord_inv`, `ord_pow`, `ord_algebraMap`, but nothing for `ord (-x) = ord x`, and neither does
  `Ring.ordFracInt` below it. (S5) proves it inline as a `have`, through
  `-x = algebraMap k F (-1) * x`. One line, and it belongs in `Place.lean` (or better, as
  `Ring.ordFracInt_neg`).
* **`riemannRochDim_add_divisor` hides (S2) in its proof.** Extracting it costs nothing and
  removes the duplication that G2 would otherwise create.

### Consequences for the plan

The chain shrinks again, and the change is structural rather than arithmetical.

* **G3 collapses.** `Sym^m X` is the *image* of `X^m → Gr(L(M))`, not a quotient scheme and not
  a determinantal locus; `B ↦ nB` is the composite of the `n`-fold repetition `X^g → X^{ng}`
  with that map, so no addition morphism `Sym^i × Sym^j → Sym^{i+j}` has to be built either.
  What remains of G3 is the morphism `X^m → Gr` itself, which in charts is division with
  remainder by `∏(t - tᵢ)`.
* **G4 shrinks.** The fibre `ℙ(L(nB)) → Gr`, `[f] ↦ f·L(M - nB)`, is a morphism by (S2), given
  by the maximal minors of a matrix linear in `f`; the family `B ↦ L(nB)` is a constant-rank
  kernel by (S3) and (S4). The incidence `W` is the image of the resulting projective bundle,
  hence closed with no separate properness argument.
* **G2 gains a tool and loses an assumption.** The pencil trick gives `R(A)` finitely generated
  in degrees 1 and 2 directly; it does **not** give generation in degree one, and the plan must
  not ask for it.
* **`X^{ng}` cannot replace `Sym^{ng}X` in the target.** This was tested and rejected: with
  `X^{ng}` the *upper* half of the argument is fine, but the lower bound `dim W ≥ ng` needs the
  fibre of `pr₁` parametrized by `ℙ(L(nB))`, and the divisor-of-a-function map lands in
  `Sym^{ng}X`, not in `X^{ng}` — ordering the points of a divisor is not algebraic (monodromy).
  So the target must be the Grassmannian image. **Do not retry the ordinary power in the
  target**; G0a's reversal applies to the *source* `X^g`, where it is a first-order statement
  about `g` pairs (place, tangent vector), and there it stands.

### Verification

No Lean file of the repository was changed. `lake build` clean, the sole warning being
`HeltonVinnikov/Hanselka.lean:102:8: declaration uses 'sorry'`; exactly one `sorry` term,
`HeltonVinnikov/Hanselka.lean:104`; `ToMathlib/` unchanged at 116 modules / 578 lemmas /
69 definitions. The scratch file is `lake env lean`-clean with no warnings.

### The scratch file, in full

Kept here because it is the spike's deliverable and the scratchpad does not survive the
session. It compiles under `lake env lean` with no errors and no warnings.

```lean
@[expose] public section

/-!
# G0b scratch: the fixed-space presentation of effective divisors

Four statements. `M` is a fixed divisor of large degree; every effective `E` of bounded degree
is represented by the subspace `L(M - E)` of the **fixed** space `L(M)`.
-/

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

omit [Algebra.IsFunctionField k F] in
/-- **(S4)** A linear map out of a nonzero subspace of `F` is multiplication by a field element
exactly when it satisfies the bilinear identity `φ v * w = φ w * v`. This is what makes
"the fibre of the tautological family is a Riemann–Roch space" a *linear* condition. -/
theorem exists_forall_eq_mul_iff {V : Submodule k F} (hV : V ≠ ⊥) (φ : ↥V →ₗ[k] F) :
    (∃ h : F, ∀ v : ↥V, φ v = h * (v : F)) ↔ ∀ v w : ↥V, φ v * (w : F) = φ w * (v : F) := by
  constructor
  · rintro ⟨h, hh⟩ v w
    rw [hh v, hh w]; ring
  · intro hsym
    obtain ⟨v₀, hv₀V, hv₀⟩ := (Submodule.ne_bot_iff V).1 hV
    refine ⟨φ ⟨v₀, hv₀V⟩ / v₀, fun v ↦ ?_⟩
    have hv := hsym v ⟨v₀, hv₀V⟩
    rw [div_mul_eq_mul_div, eq_div_iff hv₀]
    exact hv

/-- **(S2)** Multiplication by `z ≠ 0` carries `L(D + div z)` **onto** `L(D)`. This is the
submodule form of `FunctionField.riemannRochDim_add_divisor`, whose proof already contains it
as an unnamed `have`. -/
theorem map_mulLeft_riemannRochSpace {z : F} (hz : z ≠ 0) (D : Divisor k F) :
    (riemannRochSpace k (D + divisor k z)).map (LinearMap.mulLeft k z)
      = riemannRochSpace k D := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
  refine ⟨?_, fun hy ↦ ⟨z⁻¹ * y, ?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact (mul_mem_riemannRochSpace_iff hz D).2 hw
  · refine (mul_mem_riemannRochSpace_iff hz D).1 ?_
    rwa [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  · rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]

variable [CharZero k] [IsAlgClosed k]

/-- **(S1b)** With `deg D ≥ 2g` no place is a base point of `L(D)`: there is a function in
`L(D)` whose order at `p` is exactly `-D p`. -/
theorem exists_ord_eq_neg_of_le_deg {D : Divisor k F}
    (h : 2 * genus k F ≤ Divisor.deg D) (p : Place k F) :
    ∃ v ∈ riemannRochSpace k D, v ≠ 0 ∧ p.ord v = -D p := by
  have hdeg : Divisor.deg (D - Finsupp.single p 1) = Divisor.deg D - 1 := by
    rw [map_sub, Divisor.deg_single, p.degree_eq_one]; ring
  have hle : riemannRochSpace k (D - Finsupp.single p 1) ≤ riemannRochSpace k D :=
    riemannRochSpace_mono (by
      refine Finsupp.le_def.2 fun q ↦ ?_
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Finsupp.sub_apply, Finsupp.single_eq_same]; lia
      · simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne' hpq]; lia)
  have h1 : (riemannRochDim k D : ℤ) = Divisor.deg D + 1 - genus k F :=
    riemannRochDim_eq_of_le_deg (by lia)
  have h2 : (riemannRochDim k (D - Finsupp.single p 1) : ℤ)
      = Divisor.deg D - 1 + 1 - genus k F := by
    rw [riemannRochDim_eq_of_le_deg (by lia), hdeg]
  have hlt : riemannRochSpace k (D - Finsupp.single p 1) < riemannRochSpace k D := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rw [riemannRochDim_def] at h1 h2
    rw [heq] at h2
    lia
  obtain ⟨v, hvD, hvsub⟩ := SetLike.exists_of_lt hlt
  have hv0 : v ≠ 0 := by rintro rfl; exact hvsub (Submodule.zero_mem _)
  refine ⟨v, hvD, hv0, ?_⟩
  rw [mem_riemannRochSpace_iff_of_ne_zero hv0] at hvD
  have hp := hvD p
  rw [mem_riemannRochSpace_iff_of_ne_zero hv0] at hvsub
  push Not at hvsub
  obtain ⟨q, hq⟩ := hvsub
  rcases eq_or_ne p q with rfl | hqp
  · simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at hq
    lia
  · exfalso
    have := hvD q
    simp only [Finsupp.sub_apply, Finsupp.single_eq_of_ne' hqp] at hq
    lia

/-- **(S1c)** The fixed-space embedding is order-reversing and injective: for effective `E`, `E'`
of bounded degree, `L(M - E) ≤ L(M - E')` iff `E' ≤ E`. Hence `E ↦ L(M - E)` is injective on
effective divisors, which is what makes `Sym^d X` a subset of a Grassmannian of `L(M)`. -/
theorem riemannRochSpace_sub_le_sub_iff {M E E' : Divisor k F}
    (hM : 2 * genus k F ≤ Divisor.deg (M - E)) :
    riemannRochSpace k (M - E) ≤ riemannRochSpace k (M - E') ↔ E' ≤ E := by
  refine ⟨fun hsub ↦ Finsupp.le_def.2 fun p ↦ ?_, fun h ↦ riemannRochSpace_mono ?_⟩
  · by_contra hp
    push Not at hp
    obtain ⟨v, hvE, hv0, hord⟩ := exists_ord_eq_neg_of_le_deg hM p
    have := (mem_riemannRochSpace_iff_of_ne_zero hv0).1 (hsub hvE) p
    simp only [Finsupp.sub_apply] at hord this ⊢
    lia
  · refine Finsupp.le_def.2 fun p ↦ ?_
    have := Finsupp.le_def.1 h p
    simp only [Finsupp.sub_apply]
    lia

/-- **(S3)** The transporter: the functions carrying the **fixed** subspace `L(M - B)` into the
**fixed** space `L(M)` are exactly `L(B)`. This is what realises the varying family
`B ↦ L(B)` inside `Hom(L(M - B), L(M))`, with no sheaf and no base change. -/
theorem forall_mul_mem_riemannRochSpace_iff {M B : Divisor k F}
    (hM : 2 * genus k F ≤ Divisor.deg (M - B)) (h : F) :
    (∀ v ∈ riemannRochSpace k (M - B), h * v ∈ riemannRochSpace k M) ↔
      h ∈ riemannRochSpace k B := by
  constructor
  · intro hmul
    rcases eq_or_ne h 0 with rfl | h0
    · exact Submodule.zero_mem _
    refine (mem_riemannRochSpace_iff_of_ne_zero h0).2 fun p ↦ ?_
    obtain ⟨v, hvmem, hv0, hord⟩ := exists_ord_eq_neg_of_le_deg hM p
    have hhv := (mem_riemannRochSpace_iff_of_ne_zero (mul_ne_zero h0 hv0)).1 (hmul v hvmem) p
    rw [p.ord_mul h0 hv0, hord] at hhv
    simp only [Finsupp.sub_apply] at hhv
    lia
  · intro hh v hv
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    refine (mem_riemannRochSpace_iff_of_ne_zero (mul_ne_zero h0 hv0)).2 fun p ↦ ?_
    have h1 := (mem_riemannRochSpace_iff_of_ne_zero h0).1 hh p
    have h2 := (mem_riemannRochSpace_iff_of_ne_zero hv0).1 hv p
    rw [p.ord_mul h0 hv0]
    simp only [Finsupp.sub_apply] at h2
    lia

omit [CharZero k] [IsAlgClosed k] in
/-- **(S5) The base-point-free pencil trick.** If `u₁, u₂ ∈ L(A)` have no common zero then the
kernel of `(f, g) ↦ u₁ f + u₂ g` on `L(D) ⊕ L(D)` is `L(D - A)`, embedded as `h ↦ (h u₂, -h u₁)`.
Hence the image has dimension `2 ℓ(D) - ℓ(D - A)`, which for `deg D ≥ deg A + 2g - 1` is
`ℓ(A + D)` **on the nose** — so a base-point-free pencil already generates. Membership of
`u₁, u₂` in `L(A)` is not used: the hypothesis that carries the proof is `hcop` alone. -/
theorem eq_mul_of_mul_add_mul_eq_zero {A D : Divisor k F} {u₁ u₂ : F} (hu₁ : u₁ ≠ 0)
    (hu₂ : u₂ ≠ 0)
    (hcop : ∀ p : Place k F, p.ord u₁ + A p = 0 ∨ p.ord u₂ + A p = 0)
    {f g : F} (hf : f ∈ riemannRochSpace k D) (hg : g ∈ riemannRochSpace k D)
    (hfg : u₁ * f + u₂ * g = 0) :
    ∃ h ∈ riemannRochSpace k (D - A), f = h * u₂ ∧ g = -(h * u₁) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [mul_zero, zero_add] at hfg
    refine ⟨0, Submodule.zero_mem _, by ring, ?_⟩
    rw [(mul_eq_zero.1 hfg).resolve_left hu₂]
    ring
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [mul_zero, add_zero] at hfg
    exact hf0 ((mul_eq_zero.1 hfg).resolve_left hu₁)
  refine ⟨f / u₂, ?_, by field_simp, ?_⟩
  · refine (mem_riemannRochSpace_iff_of_ne_zero (div_ne_zero hf0 hu₂)).2 fun p ↦ ?_
    have hfp := (mem_riemannRochSpace_iff_of_ne_zero hf0).1 hf p
    have hgp := (mem_riemannRochSpace_iff_of_ne_zero hg0).1 hg p
    have hdiv : p.ord (f / u₂) = p.ord f - p.ord u₂ := by
      rw [div_eq_mul_inv, p.ord_mul hf0 (inv_ne_zero hu₂), p.ord_inv]; ring
    -- `FunctionField.Place.ord_neg` is missing from `Place.lean`; this is it.
    have hneg : ∀ x : F, p.ord (-x) = p.ord x := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      have hx' : (-x) = algebraMap k F (-1) * x := by simp
      rw [hx', p.ord_mul (by simp) hx, p.ord_algebraMap, zero_add]
    have hbal : p.ord u₁ + p.ord f = p.ord u₂ + p.ord g := by
      have hcg := congrArg p.ord (eq_neg_of_add_eq_zero_left hfg)
      rwa [p.ord_mul hu₁ hf0, hneg, p.ord_mul hu₂ hg0] at hcg
    simp only [Finsupp.sub_apply, hdiv]
    rcases hcop p with hc | hc <;> lia
  · rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff hu₂]
    linear_combination hfg

end FunctionField
```

---

## Thirteenth follow-up prompt — G1: dimension theory of finitely generated algebras

> Please work on G1, the next step. Please take special care of the correctness of definitions and
> theorems along with code quality as the codebase is getting large.

### Verdict

**G1 is done, and the plan's estimate (1 200–2 000 lines) was far too high.** Everything the
milestone needs was already in Mathlib at v4.34.0 — including two lemmas that arrived *with* that
pin and that the M6 audit, run against v4.33.1, could not have seen. The milestone is four
`ToMathlib/` modules, all unconditional, and it mentions no curve, no divisor and no function
field: it is upstreamable on its own exactly as the plan promised.

### What was built

**1. `ToMathlib/RingTheory/KrullDimension/Integral.lean` (rewritten).**

```lean
theorem ringKrullDim_le_of_hasGoingUp [Algebra.HasGoingUp R S]
    (h : Function.Surjective (PrimeSpectrum.comap (algebraMap R S))) :
    ringKrullDim R ≤ ringKrullDim S

theorem ringKrullDim_le_of_isIntegral [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R

theorem ringKrullDim_eq_of_isIntegral [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim R = ringKrullDim S
```

The two inequalities are opposite in character and it is worth recording which hypothesis each
one needs. `≥` is **incomparability**: two comparable primes of `S` contract to two *distinct*
comparable primes of `R` (`Ideal.IsIntegral.under_lt_under`), so `PrimeSpectrum.comap` is strictly
monotone and `Order.krullDim_le_of_strictMono` finishes it — **no injectivity is used**. `≤` is
**going up plus lying over**, and it is stated for `Algebra.HasGoingUp` rather than for integral
algebras, because that is all the proof uses and because `Algebra.HasGoingDown` (a flat algebra,
say) gives the same conclusion through the mirror lemma `Ideal.exists_ltSeries_of_hasGoingDown`.

`Order.krullDim_le_of_strictComono_and_surj` looks like it should give `≤` without going up, and
it does not: its hypothesis is that `comap p < comap q` implies `p < q`, and in an integral
extension two *incomparable* primes can perfectly well contract to comparable ones. Going up is
genuinely needed.

This **replaces** the file's earlier `Ring.KrullDimLE.one_of_isIntegral`, which proved the case
`n = 1` for domains by hand because it predated `Ideal.exists_ltSeries_of_hasGoingUp`. The new
statement is an equality, in every dimension, with no hypothesis on zero divisors, so the old
lemma was deleted rather than kept as a corollary; its single consumer,
`ToMathlib/NumberTheory/FunctionField/Affine.lean`, was rewired onto the equality (its `s ≤ 1`
step now reads `ringKrullDim (MvPolynomial (Fin s) k) = ringKrullDim R ≤ 1` directly).

**2. `ToMathlib/RingTheory/KrullDimension/TranscendenceDegree.lean` (new) — the dimension
theorem.**

```lean
theorem ringKrullDim_eq_trdeg : ringKrullDim A = Cardinal.toENat (Algebra.trdeg k A)
```

for `[Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]`. Noether
normalization (`exists_finite_inj_algHom_of_fg`) presents `A` as finite over
`k[x₁,…,x_s]`; the invariance above gives `dim A = dim k[x] = s` through
`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite` and `ringKrullDim_eq_zero_of_field`; and
the images of the variables are a transcendence basis — algebraically independent because the
normalization map is injective (`AlgebraicIndependent.map'`), and `A` is algebraic over their
adjunction because it is integral over it — so `trdeg k A = s` as well. Six corollaries:

* `IsTranscendenceBasis.ringKrullDim_eq` — a finite transcendence basis computes the dimension.
  This is the form in which a dimension actually gets computed.
* `ringKrullDim_eq_trdeg_of_isFractionRing` — the plan's own form of the theorem.
* `ringKrullDim_eq_of_isFractionRing` — **the dimension is a birational invariant.**
* `finiteRingKrullDim` — such a ring has finite Krull dimension.
* `ringKrullDim_le_of_injective` — an injective map of two of them does not lower the dimension.
* `ringKrullDim_eq_add_trdeg` — **`dim B = dim A + trdeg_A B` for `A ⊆ B` finitely generated
  domains over `k`.** This is the fibre-dimension theorem for a dominant morphism: the dimension
  of the total space is that of the base plus that of the generic fibre. It is *free* — the
  additivity of the transcendence degree in a tower (`lift_trdeg_add_eq`) read through the
  dimension theorem at both ends — and it needs **no height theory whatever**, which is the one
  thing about G1 that was not anticipated.

**3. `ToMathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean` (new).**
`Algebra.lift_trdeg_eq_of_isLocalization`, `trdeg_eq_of_isLocalization`,
`trdeg_eq_of_isFractionRing`: inverting elements changes no transcendence degree. It is the case
of `trdeg_add_eq` where the upper step is algebraic, `IsLocalization.isAlgebraic` supplying that.
Destination `Mathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean`, and **the merge
costs nothing** — that file already reaches `Mathlib/RingTheory/Localization/FractionRing.lean`
transitively (checked with a script over the import graph, per the repo rule; 1 851 transitive
imports, `FractionRing` among them).

**4. `ToMathlib/RingTheory/KrullDimension/NonZeroDivisors.lean` (new).**
`ringKrullDim_quotient_succ_le_of_ne_bot`: over a domain, `dim (R ⧸ I) + 1 ≤ dim R` for every
nonzero ideal. Mathlib has only the case `I = (r)` with `r` a non-zero-divisor; a general nonzero
`I` contains such an `r` and `R ⧸ I` is a quotient of `R ⧸ (r)`. Geometrically: a proper closed
subscheme of an integral scheme has strictly smaller dimension. Destination is Mathlib's own
`KrullDimension/NonZeroDivisors.lean`, just after the lemma it uses; merge cost nil.

### Two cross-checks, and they are the reason to trust the statement

Both were run in a scratch file and both pass:

* `ringKrullDim_eq_trdeg` applied to `MvPolynomial (Fin n) k` returns `n`, which Mathlib computes
  independently through Krull's height theorem (`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`).
* `ringKrullDim_eq_add_trdeg` with `B = A[X]` returns `dim A + 1`, which is Mathlib's
  `Polynomial.ringKrullDim_of_isNoetherianRing`, again by an unrelated route.

Plus two smaller ones: a field has dimension zero, and `IsTranscendenceBasis.ringKrullDim_eq`
gives `dim k[X] = 1` from the one-element transcendence basis.

### What G1 deliberately does not contain

The *hard* half of fibre dimension: the dimension formula `height p + dim (A ⧸ p) = dim A` for a
finitely generated domain (i.e. catenarity), and lower bounds on the dimension of a *special*
fibre. Neither follows from `dim = trdeg`; both need height theory. Neither is needed by anything
yet, and **G5 should state which form it needs before any of it is built** — the plan's phrase
"the fibre-dimension inequalities that follow" covers only what does follow, which is the list
above.

### Mathlib: searched for, found

`Algebra.HasGoingUp` with `Ideal.exists_ltSeries_of_hasGoingUp` and the instance `of_isIntegral`
(`Mathlib/RingTheory/Ideal/HasGoingUp.lean`, **new at v4.34.0**, mirrored by
`Algebra.HasGoingDown`); `Ideal.IsIntegral.under_lt_under`; **`Algebra.IsIntegral.comap_surjective`
and `RingHom.IsIntegral.comap_surjective`** — these live in
`Mathlib/RingTheory/Spectrum/Prime/Topology.lean`, *not* in `GoingUp.lean`, so a grep of the
going-up file misses them; a lying-over lemma had already been written and proved in scratch
before the search turned them up, and it was deleted. `Order.krullDim_le_of_strictMono`,
`Order.krullDim_le_of_strictComono_and_surj`, `Order.finiteDimensionalOrder_iff_krullDim_ne_bot_and_top`;
`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite` (the `Nat.card` form) beside the
`ENat.card` one; `Polynomial.ringKrullDim_of_isNoetherianRing`;
`ringKrullDim_quotient_succ_le_of_nonZeroDivisor`; `Ideal.Quotient.factor` with `factor_mk` but
**no** `factor_surjective`; `Cardinal.toENat_lift`, `Cardinal.toENat_eq_top`,
`Nat.cast_card`; `Algebra.FiniteType.isNoetherianRing`;
`Submodule.exists_mem_ne_zero_of_ne_bot`; `isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic`,
`IsTranscendenceBasis.lift_cardinalMk_eq_trdeg`, `AlgebraicIndependent.map'`,
`MvPolynomial.algebraicIndependent_X`, `MvPolynomial.adjoin_range_X`, `AlgHom.codRestrict`;
`lift_trdeg_add_eq`, `lift_trdeg_le_of_injective`, `trdeg_eq_zero`,
`trdeg_lt_aleph0_of_finiteType`, `IsLocalization.isAlgebraic`.

### Mathlib: searched for, missing

No comparison of `ringKrullDim` with `Algebra.trdeg` in any direction; no dimension formula for a
dominant morphism; no catenarity; nothing at all about the dimension of a fibre. The first three
are now in `ToMathlib/RingTheory/KrullDimension/`.

### Errors and fixes

* `lake env lean` on the new `TranscendenceDegree.lean` failed with "object file … does not
  exist" before its `ToMathlib` dependencies had been built — the recorded trap; register the new
  modules in `ToMathlib.lean` and `lake build` them first.
* **Inside `namespace Algebra` a bare `IsAlgebraic A S` resolves to the root-namespace *element*
  predicate**, so `S` lands in a term position and the error is `failed to synthesize
  Ring (Type w)`, which names neither the namespace nor the ambiguity. Fixed by writing
  `Algebra.IsAlgebraic` in full. Conversely `Algebra.trdeg` is the only member of its own API in
  `namespace Algebra`: `trdeg_eq_zero`, `lift_trdeg_add_eq`, `lift_trdeg_le_of_injective` and
  `trdeg_lt_aleph0_of_finiteType` are root-namespace and need `_root_.` there.
* `IsLocalization.isAlgebraic M S` is wrong: the localization is explicit and comes **first**,
  `IsLocalization.isAlgebraic (R := A) S M`.
* `finiteRingKrullDim : FiniteRingKrullDim A` does not mention the section variable `k`, so it did
  not receive it and `k` was an unknown identifier in the proof — the recorded trap, and the fix
  here is **`include k in`**, placed before the docstring.
* `add_le_add_right h 1` produced `1 + a ≤ 1 + b`; the one that adds on the right is
  `add_le_add_left` (already recorded, bit again).
* Casting `ℕ → ℕ∞ → WithBot ℕ∞` left `↑s = ↑↑s` twice, which no `rw` closes; `norm_cast` does.
* `IsTranscendenceBasis.cardinalMk_eq_trdeg` forces the index type into the algebra's universe,
  which `Fin s` is not in; `lift_cardinalMk_eq_trdeg` plus `Cardinal.toENat_lift` is the way.
* A 101-character line (only `lake build` reports it) was split by naming the integrality fact as
  a `have`.

### Verification

* `lake build` clean, 4 057 jobs, sole warning `HeltonVinnikov/Hanselka.lean:102:8: declaration
  uses 'sorry'`; exactly one `sorry` term in the package, unchanged.
* `#print axioms` on all fourteen new declarations and on the two rewired ones
  (`FunctionField.exists_algHom_mvPolynomial_fin_one`, `exists_chart_eq_range`):
  `[propext, Classical.choice, Quot.sound]` throughout.
* The running score is unchanged: `FiniteFree.exists_symm_pencil` still reaches `sorryAx`,
  `FiniteFree.defect_eq_zero_iff` still does not.
* Census recomputed mechanically: **119 modules, 591 lemmas, 69 definitions** (was 116 / 578 / 69;
  +3 modules, +14 new lemmas less the one deleted, no new definitions). Propagated to
  `.claude/library-rules.md`, `README.md`, book chapter 2 and Appendix A.2.1.
* `make` in `papers/` → **230 pages**, `check-listings`, `check-glyphs`, `check-overflow` and
  `check-hbox` all passing; `main.log` has zero `Overfull` and zero `Missing character`.
  Pages 34, 202, 203 and 222 rendered at 400 dpi and read; page 225's number substitution checked
  in the text layer.
* Nothing committed; everything left in the working tree.

### Bookkeeping

`.claude/library-rules.md` (census and the directory census), `.claude/helton-vinnikov.md` (a new
"G1 — done" section, and the count of G0b's scratch theorems corrected from five to six),
`.claude/mathlib-pitfalls.md` (the entries above), `README.md`,
`papers/chapter-2/section-1/subsection-4.tex` (a tenth step in the `ms:tomathlib` milestone),
`papers/chapter-A/section-1/subsection-3.tex` (one row rewritten, three added),
`papers/chapter-A/section-2/subsection-1.tex`, `papers/chapter-15/section-1/subsection-3.tex` (a
new paragraph, "Dimension, at the level of rings"), and
`~/.claude/plans/let-s-remove-the-sorry-expressive-dongarra.md` (G1 marked done, the cost table
row, the same five-to-six correction, and the sequencing rule moved to **G2 next**, with the
remaining estimate cut to 4 100–6 800 lines).

## Fourteenth follow-up prompt — G2: the section ring and the curve as a `Proj`

> Please work on G2, the next step. Please take special care of the correctness of definitions
> and theorems along with code quality as the codebase is getting large.

### Verdict

**The algebra of G2 is done; the second half of one of its four deliverables is not.** G2 asked
for the section ring `R(A) = ⨁ₘ L(mA)`, `X := Proj R(A)`, properness over `k`, the bijection of
its closed points with `Place k F`, and the identification of its function field with `F`. What
is proved: the pencil trick and projective normality, the section ring with its grading,
`R(A)₀ = k`, the dimension of each graded piece, finite generation in degrees one and two, the
function field, `Proj`, properness, and the injection `Place k F ↪ Proj R(A)`. What is **not**
proved, and is a milestone of its own: the converse of that injection — that every point of
`Proj R(A)` other than the generic one is a place.

Five new `ToMathlib/` modules, 967 lines, all unconditional (`#print axioms` gives
`[propext, Classical.choice, Quot.sound]` on all 45 new declarations). Against the plan's
1 500–2 500-line estimate that is the low end for what was delivered, and the remaining half is
outside it.

### The two gaps G0b found, closed first

* **`FunctionField.Place.ord_neg`** (and `Ring.ordFracInt_neg` under it): the order of vanishing
  is unchanged by a sign, `-1` being a unit. The inline `have hneg : ∀ x, p.ord (-x) = p.ord x`
  inside G0b's scratch proof of the pencil trick is gone. `divisor_neg` was added beside
  `divisor_inv` for the same reason.
* **`FunctionField.map_mulLeft_riemannRochSpace`**: the submodule form `z • L(D + div z) = L(D)`
  of `riemannRochDim_add_divisor`, which had it as an unnamed `have`. The dimension statement is
  now two lines on top of it.

### `BasePointFree.lean` — base points, the pencil trick, projective normality

* `notMem_riemannRochSpace_sub_single_iff`: for `v ∈ L(D)`, `v ∉ L(D - p)` iff `v ≠ 0` and
  `ord_p v = -D p`. This is the workhorse — it is what "the section `v` does not vanish at `p`"
  means, and it is used five times below.
* `exists_ord_eq_neg` (`2g - 1 + deg p ≤ deg D`) and its `[IsAlgClosed k]` form
  `exists_ord_eq_neg_of_le_deg` (`2g ≤ deg D`): **no place is a base point in large degree**.
  The proof is `ℓ(D) - ℓ(D - p) = deg p > 0` from the sharp Riemann–Roch at both ends.
* `exists_pencil` (`2g ≤ deg A`): **a base-point-free pencil exists.** One section `u₁` is
  arbitrary; the other has to avoid `L(A - q)` for each of the finitely many zeros `q` of `u₁`,
  and each of those is a *proper* subspace of `L(A)` by the previous item, so Mathlib's
  `Submodule.exists_forall_notMem_of_forall_ne_top` (a vector space over an infinite field is
  not a finite union of proper subspaces) produces `u₂`. The index family is `Option ↥Z.support`
  with `P none = ⊥`, which is what also keeps `u₂ ≠ 0` when `u₁` happens to have no zeros.
* `eq_mul_of_mul_add_mul_eq_zero`: **the pencil trick** (G0b's (S5)), the kernel of
  `(f, g) ↦ u₁ f + u₂ g` on `L(D) ⊕ L(D)` is `L(D - A)` embedded as `h ↦ (h u₂, -h u₁)`. Its
  only hypothesis is the coprimality; `u₁, u₂ ∈ L(A)` is never used.
* `riemannRochSpace_mul_le`: `L(A)·L(D) ≤ L(A + D)`, orders adding. No hypotheses — this is what
  makes `⨁ₘ L(mA)` a ring.
* `riemannRochSpace_mul_eq_of_le_deg`: **projective normality**, `L(A)·L(D) = L(A + D)` for
  `2g ≤ deg A` and `deg A + 2g - 1 ≤ deg D`. The image of `(f, g) ↦ u₁ f + u₂ g` has dimension
  `2ℓ(D) - ℓ(D - A)` (rank–nullity, the kernel being `L(D - A)` by the trick), Riemann–Roch
  turns that into `ℓ(A + D)`, and a chain `range ≤ L(A)·L(D) ≤ L(A+D)` of three spaces of that
  dimension collapses. **The equality is false in small degree** — `L(A)² = L(2A)` here would
  force `g = 0` — which is exactly why the section ring is generated in degrees 1 *and* 2.

(S1c), (S3) and (S4) of G0b were left where the plan puts them, in G3 and G4.

### `SectionRing.lean` — the section ring

**The design decision that carries the file: `R(A)` is realised inside `F[X]`**, as
`{p : F[X] | ∀ m, p.coeff m ∈ L(mA)}`, rather than as an abstract `⨁ₘ L(mA)`. Three things come
free that way: the grading is the decomposition of a polynomial into monomials, the
multiplication is polynomial multiplication, and **`R(A)` is a domain because `F[X]` is one**
(an abstract direct sum would have needed that proved). The cost is one general lemma about
`DirectSum` (below) and a coefficientwise membership criterion, `mem_sectionAlgebra_iff`.

* `sectionSubmodule k A m` is `L(mA)` mapped by `monomial m`, and
  `SetLike.GradedMonoid (sectionSubmodule k A)` is `1 ∈ L(0)` plus `riemannRochSpace_mul_le`.
* `iSupIndep_sectionSubmodule`: monomials of distinct degrees are independent.
* `sectionAlgebra k A` is `(⨆ m, sectionSubmodule k A m).toSubalgebra`, so that
  `Subalgebra.toSubmodule (sectionAlgebra k A) = ⨆ m, sectionSubmodule k A m` holds on the nose
  and the `DirectSum.IsInternal` lemma applies with no transport.
* `DirectSum.Decomposition` and `GradedAlgebra (sectionGrading k A)` are instances.
  **`coe_decompose_sectionGrading` is the lemma that makes them usable**: the decomposition
  comes from `IsInternal.chooseDecomposition` and is therefore opaque, and this says its `m`-th
  component is `monomial m (x.coeff m)`. Everything about homogeneous ideals goes through it.
* `sectionGradingEquiv` / `finrank_sectionGrading`: the `m`-th piece *is* `L(mA)`.
* `sectionSubmodule_zero`, `sectionGrading_zero`, `bijective_algebraMap_sectionGrading_zero`,
  `sectionGradingZeroEquiv`: **`R(A)₀ = k`**.
* `sectionSubmodule_succ_le_mul` and `fg_sectionAlgebra`: **finitely generated in degrees one
  and two.** The induction is `𝒜(m+1) ≤ 𝒜 1 * 𝒜 m` for `m ≥ 2` (projective normality, since
  `(m-1) deg A ≥ deg A ≥ 2g+1 > 2g-1`), with degrees 0, 1, 2 handled directly; the generators
  are finite because `L(A)` and `L(2A)` are finite-dimensional.
* `finiteType_sectionAlgebra`, `finiteType_sectionGrading_zero`: finite type over `k` and over
  `R(A)₀`, the second by the new scalar-tower instance.
* `exists_div_eq_of_deg_pos`: **the function field of `R(A)` is `F`** — for `deg A > 0` every
  `h ∈ F` is `d/c` with `c, d ∈ L(mA)`, taking `c ≠ 0` in `L(mA - (h)∞)` for `m` large.

### `Proj.lean` — the curve, and the point of a place

* `curve k A := Proj (sectionGrading k A)`, `curveToSpec`, and **`isProper_curveToSpec`**: the
  curve is **proper over `k`**. This is Mathlib's `IsProper (Proj.toSpecZero 𝒜)` plus
  `Algebra.FiniteType (𝒜 0) A`, composed with `Spec` of `k ≅ R(A)₀`. **No elimination theory, no
  `ℙⁿ`, no gluing, and degree-one generation is nowhere assumed** — `Proj` is defined for any
  graded ring, which is the whole point of the plan's warning.
* `vanishingIdeal k A p`, the sections vanishing at a place: in degree `m` it is `L(mA - p)`
  inside `L(mA)`. Proved to be an ideal (`L(iA)·L(jA - p) ⊆ L((i+j)A - p)`), **homogeneous** (by
  `coe_decompose_sectionGrading`), **prime** and **relevant**.
* `toProjectiveSpectrum` and `toProjectiveSpectrum_injective`: **`Place k F ↪ Proj R(A)`.**

**The primality argument is the one piece of real mathematics here** and is worth recording: if
`x, y ∉ 𝔭(p)`, let `I` and `J` be the least degrees in which they fail to vanish. Every term of
`(xy).coeff (I+J)` except `x_I y_J` has one factor of index below `I` or below `J`, hence
vanishing, hence lies in `L((I+J)A - p)`; while `ord_p x_I = -(IA)_p` and `ord_p y_J = -(JA)_p`
exactly (the workhorse iff), so `ord_p (x_I y_J) = -((I+J)A)_p` and that term does *not* lie
there. A sum of one non-member and members is a non-member, so `xy ∉ 𝔭(p)`.

### Two general lemmas Mathlib lacks

* `ToMathlib/Algebra/DirectSum/Module.lean`, `isInternal_comap_subtype_of_iSupIndep`: an
  independent family of submodules decomposes the submodule it spans. Mathlib has the version
  indexed by a *subset* of the index type (`isInternal_biSup_submodule_of_iSupIndep`), which
  produces a decomposition indexed by `↥s`; a `GradedRing` needs the index type itself, i.e. the
  case `s = Set.univ`, with the supremum allowed to be any submodule equal to it.
* `ToMathlib/Algebra/DirectSum/Internal.lean`, `SetLike.GradeZero.isScalarTower`: the base ring,
  `𝒜 0` and `A` form a scalar tower. Mathlib gives `𝒜 0` its ring structure, makes it an
  `S`-subalgebra of `R` and makes `R` an `𝒜 0`-algebra, but never records that the three fit
  together — which is what `Algebra.FiniteType.of_restrictScalars_finiteType` needs.

### Cross-checks

Mathlib has no independent route to any of this (it has no Riemann–Roch at all), so the checks
are internal consistency checks, run in scratch and all passing:

1. **The Hilbert function.** `finrank k (R(A)_m) = m·deg A + 1 - g` for `m ≥ 1` — computed
   through the grading (`finrank_sectionGrading`) and then through the sharp Riemann–Roch. If
   the grading were off by a shift this would fail.
2. `finrank k (R(A)_0) = 1`, agreeing with `sectionGrading_zero`.
3. The vanishing ideal in degree `m` is exactly `L(mA - p)`, checked against a monomial.

(Earlier in the session, for the gap fixes: the `A = 0` case of projective normality was proved
independently from `L(0) = k` and compared with the specialization of the theorem; they agree.)

### Errors and fixes

* `Ring.ordFracInt`'s lemmas take `R` **explicitly** (`Noetherian.lean` has a `variable (R)` after
  its `variable {R}`), so `ordFracInt_mul (by simp) hx` bound `R` to the tactic block; also the
  recorded metavariable trap, since `(by simp)` then saw `?x ≠ 0`.
* `Submodule.iSup_induction`'s motive is named `motive`, not `C`; without it Lean infers the
  constant motive and the goal becomes unprovable.
* `DirectSum.of_eq_of_ne` takes `(i j) (x) (h : j ≠ i)` and passing `x : β i` does **not**
  determine `β` — the application reports the element as a metavariable. Fixed by naming `β`.
* `Finset.Nat.mem_antidiagonal` does not exist; it is `Finset.mem_antidiagonal`.
* `Module.finrank_bot` is an unknown constant — `finrank_bot` is root-namespace.
* `Place.degree_eq_one` lived in `Picard.lean` although it is a statement about places with no
  Picard group in it; **moved to `Place.lean`**, so that `BasePointFree.lean` needs no import of
  the Picard group. (`Module.finrank_self` had to be qualified there, `Place.lean` not opening
  `Module`.)
* **The `SetLike.GradeZero` instance diamond.** `𝒜 0` carries both `instSemiring` and the
  `Semiring` inside `instCommRing`; instance search prefers the first, so
  `CommRingCat.ofHom (algebraMap k ↥(𝒜 0))` fails to unify while the target is a metavariable.
  Naming both rings — `CommRingCat.ofHom (R := k) (S := ↥(𝒜 0)) (algebraMap k _)` — fixes it,
  and for the same reason `RingEquiv.toCommRingCatIso` could not be used on the `AlgEquiv`.
* `inferInstanceAs (IsProper (_ ≫ _))` fails (both factors metavariables at search time); the
  composite has to be spelled out.
* The universe: `Spec ↧k` forces `k` and `F` into the same universe, so the `Curve` section of
  `Proj.lean` is `Type u` while the `Points` section, which needs no `CommRingCat`, is `Type*`.
* One edit clobbered the `curve`/`curveToSpec`/`isProper` block (a python slice from
  `namespace FunctionField` to `end FunctionField`); caught by the build and rewritten.
* `rw` closing a goal by `rfl` and the following `exact` reporting "No goals to be solved" —
  twice.

### Code quality

* `Divisor.sub_single_le` was extracted (companion to `le_add_single`) and replaced two inline
  copies of the same `Finsupp.le_def` argument.
* `one_mem_riemannRochSpace` and `riemannRochSpace_zero_eq_one` were put in `RiemannRoch.lean`,
  where they belong, not in `SectionRing.lean` where they were first written.
* `Place.degree_eq_one` moved, as above.
* No `private` helpers (the recorded `module`-file trap); the two auxiliary linear maps of the
  projective-normality proof are `set` inside it.
* Every new module's docstring names its Mathlib destination and says the merge costs nothing
  (all five are new files).

### Verification

* `lake build` clean, 4 364 jobs, the only warning the documented `sorry`.
* Exactly one `sorry` term in the package, `HeltonVinnikov/Hanselka.lean:104`, unchanged.
* `#print axioms` on all 45 new declarations: `[propext, Classical.choice, Quot.sound]`.
* The running score is unchanged: `FiniteFree.exists_symm_pencil` still reaches `sorryAx`,
  `FiniteFree.defect_eq_zero_iff` still does not.
* Census recomputed mechanically: **124 modules, 631 lemmas, 79 definitions** (was 119 / 591 /
  69). All 124 modules reachable from `ToMathlib.lean`, none spurious.
* No line over 100 characters in any new or changed file.
* `make` in `papers/` → **232 pages**, all four guards passing, zero `Overfull` and zero
  `Missing character` in `main.log`; pages 34, 203, 204 and 224 rendered at 400 dpi and read.
* Nothing committed; everything left in the working tree.

### What is left of G2, and how to do it

*Every point of `Proj R(A)` other than the generic one is a place.* The route, which the plan
already names: `Proj|D₊(f) ≅ Spec R(A)⁰_f` is Mathlib's `projIsoSpec`; for `f = c Xᵐ` the
degree-zero part of the localization is `{d/cʲ : d ∈ L(jmA)}`, the functions of `F` regular away
from the zeros of `f` as a section of `mA`; that ring has to be shown Dedekind and of finite type
over `k`, and then M4's `FunctionField.exists_chart_eq_range` identifies it with a chart and its
maximal ideals with the places outside those zeros. Mathlib has nothing identifying
`HomogeneousLocalization.Away` with a concrete ring of functions, so this is a development of its
own — comparable in size to what was delivered here. It is *not* on the critical path for G3,
which is blocked on the Grassmannian (Mathlib has none) independently of it.

### Bookkeeping

`.claude/library-rules.md` (census, the programme's eleventh step, the `Algebra/DirectSum/` and
`NumberTheory/FunctionField/` directory censuses), `.claude/helton-vinnikov.md` (a new "G2"
section, honest about the half that is missing), `.claude/mathlib-pitfalls.md` (the entries
above), `README.md`, `papers/chapter-2/section-1/subsection-4.tex` (an eleventh step in the
`ms:tomathlib` milestone), `papers/chapter-A/section-1/subsection-3.tex` (five rows),
`papers/chapter-A/section-2/subsection-1.tex`, `papers/chapter-15/section-1/subsection-3.tex` (a
new paragraph, "The curve, and the trick that builds it"), and
`~/.claude/plans/let-s-remove-the-sorry-expressive-dongarra.md`.

## Fifteenth follow-up prompt — planning after G2, and G2b: the closed points of the curve are its places

> Then maybe we should discuss more and create some plans before moving on.

(After G2's report, which ended by asking whether to finish the point identification or to spike
the Grassmannian for G3.) The session ran in plan mode first, then carried out the first step of
the plan it produced.

### Part 1 — the planning discussion

**Method.** Three read-only audits of the pinned Mathlib (v4.34.0, commit `5ed2965`) for what
G3–G6 need, run in parallel as search subagents: (i) charts, points and maps of `Proj`;
(ii) products, integrality, dimension, properness, closed points of schemes; (iii) Kähler
differentials, derivations, Nakayama and support. Their findings were then re-verified by hand
(see the correction below). Three findings changed the plan.

1. **G2's converse is cheap and needs no affine chart.** `Ideal.image_subset_nonunits_valuationSubring`
   (`Mathlib/RingTheory/Valuation/LocalSubring.lean:145`) — a proper ideal of a subring of a field
   lies in the non-units of a valuation subring containing it — applied to the ratios `a/b` of
   sections with `b Xᵐ ∉ x` does the whole job. Re-estimated at 250–450 lines (it took 330).
2. **G5 needs no fibre-dimension theory.** `Surjective.of_universallyClosed_of_isDominant` (an
   instance) plus `UniversallyClosed.of_comp_of_isSeparated` make a map from a proper `k`-scheme
   to a separated one surjective once dominant, and dominance is ring-level: `Ω[B⁄A]` vanishing at
   the good point vanishes generically (`Module.mem_support_mono`,
   `Module.mem_support_iff_nontrivial_residueField_tensorProduct`), so `Frac B` is formally
   unramified over `Frac (A ⧸ ker)` (`KaehlerDifferential.isLocalizedModule_map`,
   `FormallyUnramified.of_restrictScalars`), hence finite
   (`Algebra.FormallyUnramified.finite_of_free`, under `EssFiniteType`, any characteristic), and
   G1's `dim = trdeg` with `ringKrullDim_quotient_succ_le_of_ne_bot` forces `ker = 0`. What is
   left of G5 is G0a's rigidity computation in derivation form.
3. **G3/G4 were under-costed.** Mathlib v4.34.0 has no `ℙⁿ` scheme, no Grassmannian scheme
   (`Module.Grassmannian` is the functor only, quotient convention, representability a TODO), no
   maps into a `Proj` except `Proj.map` of a degree-preserving graded hom and the trivial-bundle
   `fromOfGlobalSections`, no n-fold product API, no "integral over an algebraically closed field
   ⇒ `GeometricallyIntegral`" (its own `Group/Abelian.lean` takes `IsIntegral (G ⊗ G).left` as a
   hypothesis), no map of function fields of a dominant morphism, and no dimension of a scheme.
   **The incidence `P = {(B,[f]) : f ∈ L(nB)}` with `φ(B,[f]) = nB + div f` has no buildable
   design**: the plan's "projective bundle over `X^g`" names an object Mathlib cannot build. The
   old remaining estimate (3 100–5 300 lines) is withdrawn; G2b + G3 + G5 + G6 ≈ 2 850–5 550 lines
   plus G4, uncosted.

**Ideas floated in the discussion, recorded for the spike and not decided:** `Sym^N X` as `Proj`
of the `S_N`-invariants of a Segre ring (finite type by Artin–Tate, `fg_of_fg_of_fg`, plus
`Algebra.IsInvariant.isIntegral`; points = orbits by `Algebra.IsInvariant.exists_smul_of_under_eq`),
or as the Chow-form image `D ↦ ∏ ev_{xᵢ}` in a projective space, which avoids the diagonal
problem of the Grassmannian map entirely (a product of nonzero linear forms is nonzero); and for
the incidence the fixed-class rewriting `D ∼ nB ⟺ ∃ D' ≥ 0, D' + nB ∈ |M|, D' + D ∈ |M|` for one
fixed `M`, which puts every condition inside the fixed projective space `|M|`.

**The user's decisions** (via the question tool): (1) order — **G2b first, then a construction
spike S, scratch Lean only, for G3–G5**; (2) style — **the general algebraic-geometry gaps are to
be filled in Mathlib's own generality** (fibre products in `Over (Spec k)`, geometric
integrality, quotients by finite groups), not by bespoke curve-specific graded rings.

**A correction from the user.** The first `ExitPlanMode` was rejected with "I believe the current
Lean version is `v4.34.0`? Can you check again if your plan is valid?". The pin was confirmed
(`lean-toolchain` = `leanprover/lean4:v4.34.0`, `lakefile.toml` `rev = "v4.34.0"`, manifest and
checkout at tag `v4.34.0`, commit `5ed2965`), every Mathlib and library name the plan cites was
re-grepped at that checkout with patterns specific enough not to match same-named lemmas in other
namespaces (four of the first-pass greps had matched the wrong declaration), the hypotheses of the
key lemmas were read (the Kähler lemmas carry `[EssFiniteType R S]` as a section variable), and
two paragraphs of the plan that described the old pin v4.33.1 were labelled historical. A
feedback memory (`verify-plan-against-pin`) records the lesson.

### Part 2 — G2b: closed points are places

**Verdict: done, 330 lines, unconditional.** `FunctionField.placeEquivClosedPoints :
Place k F ≃ closedPoints (curve k A)` for `2g + 1 ≤ deg A`, stated for the scheme.

**New declarations.**

* `BasePointFree.lean`: `mul_mem_riemannRochSpace` (elementwise `L(A)·L(D) ⊆ L(A+D)`), now used
  by every former `riemannRochSpace_mul_le (…) (Submodule.mul_mem_mul …)` call site.
* `SectionRing.lean` — a homogeneous-element API: `mul_mem_riemannRochSpace_nsmul`,
  `pow_mem_riemannRochSpace_nsmul`, the definition **`sectionMonomial k A m hc`** (`c Xᵐ` as an
  element of `R(A)`), `coe_sectionMonomial`, `sectionMonomial_mem_sectionGrading`,
  `sectionMonomial_inj`, `sectionMonomial_eq_zero_iff`, `sectionMonomial_zero_one`,
  `sectionMonomial_add`, `sectionMonomial_mul`, `sectionMonomial_pow`,
  **`eq_sectionMonomial_of_mem`** (every homogeneous element is one) and
  `decompose_sectionGrading_eq`. The graded-monoid instance now uses
  `mul_mem_riemannRochSpace_nsmul`.
* `Proj.lean`: `sectionMonomial_mem_vanishingIdeal` (`c Xᵐ` vanishes at `p` iff `c ∈ L(mA - p)`);
  the definitions **`ratioSubring k A x`** (ratios `a/b` of sections of one `mA` with
  `b Xᵐ ∉ x`, mathematically the stalk at `x` inside `F`) and **`ratioIdeal k A x`** (those with
  `a Xᵐ ∈ x`), with `ratioIdeal_ne_top`; three small helpers
  (`ne_zero_of_sectionMonomial_notMem`, `one_mem_riemannRochSpace_zero_smul`,
  `one_notMem_asHomogeneousIdeal`); **`exists_le_vanishingIdeal`** (a nonzero point lies under a
  place); **`eq_of_vanishingIdeal_le`** (vanishing ideals of distinct places are incomparable —
  the order-reflecting strengthening, from which `toProjectiveSpectrum_injective` is now a
  two-line corollary); `vanishingIdeal_ne_bot`; **`isClosed_toProjectiveSpectrum`**;
  **`exists_eq_toProjectiveSpectrum_of_isClosed`**; **`placeEquivClosedPoints`** with
  `coe_placeEquivClosedPoints_apply`. `not_irrelevant_le_vanishingIdeal` and the injectivity
  proof were rewritten onto `sectionMonomial`, and the module docstring's "the converse is not
  proved here" paragraph was replaced by the argument.

**The proof of `exists_le_vanishingIdeal`.** Relevance (`HomogeneousIdeal.irrelevant_le`,
`SetLike.not_le_iff_exists`) gives `c X^d ∉ x` with `d > 0`; `x ≠ 0` gives a nonzero element, whose
leading coefficient gives a nonzero homogeneous `s Xᵐ ∈ x`. The valuation ring `V` of
`Ideal.image_subset_nonunits_valuationSubring` contains `k` (constants are ratios in degree 0)
and is not `⊤` because `s^d/c^m` is a nonzero non-unit (`mem_nonunits_iff_or`). For `t Xⁿ ∈ x`
not vanishing at `p = V`, `ord_p t = -nA(p)`, while `t^d/c^n` is a non-unit, so
`d·ord_p t - n·ord_p c > 0`, and `c ∈ L(dA)` gives `n·(ord_p c + d·A(p)) ≥ 0` — contradiction,
closed by `linarith` with that product supplied (`nlinarith` not needed).

**Errors met and fixed** (all now in `.claude/mathlib-pitfalls.md`): `rw [← sectionMonomial_mul]`
left `case hc` goals (the hypotheses occur only in a proof term — pass them); `Ideal.mul_mem_right
_ _ hax` could not infer the ideal from a `HomogeneousIdeal` membership (name
`x.asHomogeneousIdeal.toIdeal`); `ValuationSubring.mem_nonunits_iff_or.1` is the "projections on
functions" trap (the subring is explicit); `ProjectiveSpectrum.le_iff_mem_closure` takes `𝒜`
explicitly; `hy.trans hq` across the `ProjectiveSpectrum` order and the ideal order does not
typecheck (convert with a typed `have` first); `eq_sectionMonomial_of_mem`'s membership unfolds
to a `restrictScalars` map, so the equation had to be restated as `monomial m c = x`;
`Polynomial.ne_zero_iff` does not exist (used `leadingCoeff_ne_zero`); two `(by lia)` proofs of
one `Prop` in a scratch statement gave "No goals to be solved".

**Cross-checks (scratch, `scratchpad/g2b/Chk.lean`), all pass.** (1) Independently of
`exists_le_vanishingIdeal`: the ratio subring at the point of `p` is contained in `p` (a ratio
whose denominator does not vanish at `p` is regular there) — what "the stalk inside `F`" must
satisfy. (2) A nonzero element of the ratio ideal at the point of `p` has positive order at `p`.
(3) `exists_le_vanishingIdeal` at the point of `p` recovers `p`. (4) Composed with Mathlib's
`pointEquivClosedPoint (curveToSpec k A)`, `placeEquivClosedPoints` gives
`Place k F ≃ {x : Spec k ⟶ curve k A // x ≫ curveToSpec = 𝟙}` — **the places are the `k`-points
of the curve**, the form G3 will use; it elaborates with no cast because Mathlib's `Proj` is
`@[expose]`d. `#print axioms`: `[propext, Classical.choice, Quot.sound]` on all 28 new
declarations and on the two rewritten ones.

**Verification.** `lake build` clean (4364 jobs; sole warning the documented `sorry`); exactly
one `sorry` term (`HeltonVinnikov/Hanselka.lean:104`); running score unchanged —
`exists_symm_pencil` reaches `sorryAx`, `defect_eq_zero_iff` does not; census recomputed to
**124 modules / 655 lemmas / 83 definitions** (+24 lemmas, +4 definitions: `sectionMonomial`,
`ratioSubring`, `ratioIdeal`, `placeEquivClosedPoints`), all modules reachable from the root, no
line over 100 characters. Book: chapter 15's G2 paragraph now gives the domination argument and
a paragraph on the audit and the next step; the chapter-2 milestone box and census; the A.1.3
row of `Proj.lean`; A.2.1's counts, and **a stale claim fixed in passing** — A.2.1's assumption
row still said proving Theorem 4.1 "was assessed, and the verdict is that it is a different
project", which the user's decision to continue after M6 had overtaken. `make` → 232 pages, all
four guards pass; pages 34, 35, 204, 224 and 228 rendered at 400 dpi and read. Updated:
`.claude/library-rules.md` (census, `Proj.lean` description), `.claude/helton-vinnikov.md` (G2
done; a new "After G2: the audit … and the user's two decisions" section; the trailing M6 audit
given its own heading, since it had ended up under G2), `.claude/mathlib-pitfalls.md` (this
follow-up's traps and finds, and a correction: Mathlib *does* have `Module.Grassmannian`, as a
functor), the plan file (G2b done, S next), and the `hanselka-4-1-programme` memory. Nothing
committed.

**Open `sorry`s:** one, unchanged — `HeltonVinnikov.isPicZeroDivisible`.

**Next:** the construction spike S (scratch Lean only), whose crux is a buildable design for the
incidence `P` and `φ`, together with the local rings G5's rigidity computation needs.

## Sixteenth follow-up prompt — S: the construction spike for G3–G6

**Prompt.** "Please work on the next step. Please take special care of the correctness of
definitions and theorems along with code quality as the codebase is getting large." The next
step by the user's 2026-09-23 decision was the construction spike S: scratch Lean only, no
library code, a design for G3–G5 with each object's definition, the statements elaborated
against v4.34.0, a re-costing and a go/no-go per piece.

**Verdict: GO, with a new design that needs no symmetric power.** Every piece has a design and a
statement that typechecks; no piece is a no-go. Remaining G3–G6 re-costed at 4 400–8 150 lines.

### The design

*Fix the curve's own divisor.* `A := nB₀ + R₀`, where `B₀`, `R₀` are disjoint sums of `g`
distinct places with `ℓ(B₀) = ℓ(R₀) = 1`; `deg A = ng + g ≥ 2g + 1` for `n ≥ 2`, `g ≥ 1`, and
`ℓ(A) = ng + 1`; `X := curve k A` (G2), whose closed points are the places (G2b). For a divisor
`D` of degree `ng`: if some `R` of degree `g` has `nB + R ∼ A` and `R + D ∼ A` then `D ∼ nB`;
conversely if `D ∼ nB`, any effective `R ∼ A - D` (one exists: degree `g`) works. Each condition
says that an ordered divisor is the zero divisor of a section of the **fixed** space `L(A)`. So
the incidence is `W = {(b, r, d) ∈ X^g × X^g × X^{ng} : nB + R ∼ A ∼ R + D}` in an ordinary fibre
power, and its projection to `X^{ng}` is onto (on closed points) iff every class of degree `ng`
is `n·[B]` with `B` effective of degree `g` — which, with `D = E + ng·p₀`, is `IsPicZeroDivisible`.

*Closedness.* A section `s ∈ L(A)`, `s ≠ 0`, gives the chart `D₊(s)` with ring
`O_s = {a / sʲ : a ∈ L(jA)} ⊆ F` (`regularAway`), the functions regular wherever `s` does not
vanish as a section of `A`. `h ↦ h/s` carries `L(A)` into `O_s`, and for `E` supported on
`D₊(s)`, `E ≤ A + div h ⟺ E ≤ div(h/s)` there. (Only degree-one charts: for `s ∈ L(eA)` with
`e ≥ 2` the same map picks up `(e-1)A` and no longer tests vanishing.) For a `k`-algebra `R` and
an `R`-point `x : O →ₐ[k] R`, `pointIdeal x = ker (R ⊗ O → R)`; the evaluation of `L(A)` on the
moving divisor is `L(A) → (R ⊗ O)/∏ pointIdeal(xᵢ)^{eᵢ}`, and "some nonzero section vanishes"
is `dim (coker ⊗ κ(z)) ≥ m - ℓ(A) + 1` — closed by semicontinuity for **any** finitely generated
module, so closedness needs no local freeness at all. The charts `D₊(s)^N` cover `X^N` (a finite
set of places misses some `A + div s`, bpf plus "a vector space is not a finite union of proper
subspaces"); the proved closure lemma of `S4.lean` glues; `X^{2g} ⊗ X^{ng} → X^{ng}` is closed
because `X^{2g}` is proper.

*Dominance at one point.* `f₀ ∈ L(nB₀)` with `ord = -n` at each point of `B₀` and a unit at
`R₀`, `D₀ := nB₀ + div f₀` (disjoint from `B₀ ∪ R₀`), the two sections `1` and `f₀` of `L(A)`,
and `t ∈ L(A)` not vanishing (as a section) on `B₀ ∪ R₀ ∪ D₀`. Local model
`R_loc = O_t^{⊗(2g+ng)} ⊗ k[a₁..a_{ng}, a'₁..a'_{ng}]`, dimension `3ng + 2g`; at `w` the two
quotients are free of rank `m = ng + g`, so the incidence is cut by `2m` equations and some
component `𝔭` through `w` has `dim ≥ ng` (Mathlib's local
`ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank` plus "every maximal ideal of a finitely
generated domain has full height"). **Rigidity:** every derivation of `R_loc/I` into `κ(w)` over
the `d`-factor vanishes. In `k[ε]`-point form (`rigidity`, `S5.lean`): a deformation of the
points of `B₀` and `R₀`, `d₀` fixed, with `1 + εη` vanishing on `nB + R` and `f₀ + εη'` on
`R + D₀`. Take a derivation `δ` of `O_t` with the given tangent values at `B₀`, `R₀` and `0` on
`D₀` (exists since `Ω[O⁄k]` is projective); **the σ-lemma** — `1 - εδ` carries
`∏ (ker xᵢ)^{eᵢ}[ε]` onto `∏ pointIdeal(xᵢ,ε)^{eᵢ}` — turns the two memberships into
`η - δ(t)/t ∈ O` and `η'/f₀ + δ(f₀)/f₀ - δ(t)/t ∈ O` (the products are `(1/t)O` and
`(f₀/t)O`). Then `η - η'/f₀ ∈ L(B₀) = k` forces `δ(f₀)/f₀` regular at `B₀`, i.e. `n·v_{bᵢ} = 0`;
`η'/f₀ ∈ L(R₀) = k` then forces `v_{rⱼ} = 0`; and the affine normalisation kills `η`, `η'`. So
`Ω ⊗ κ(w) = 0`, the audit's Kähler chain makes the component dominate `D₊(t)^{ng}`, and closed +
dominant on that irreducible chart (G3a) gives every closed point.

*G0a's good point by Riemann–Roch alone* (a simplification of G0a's adelic sketch): with
`ℓ(E) = 1`, `deg E < g`, only finitely many places `p` have `ℓ(E + p) = 2`, since `N` such give
functions `hᵢ ∈ L(E + pᵢ) ∖ L(E)` independent modulo `L(E)` (look at the pole at `pᵢ`), hence
`ℓ(E + Σpᵢ) ≥ N + 1`, against the sharp `ℓ = deg + 1 - g ≤ N` once the degree is at least `2g-1`.

### Dead ends and rejected routes (do not retry)

* **`Sym^N X` in every form** — the quotient `X^N/S_N` glued from invariant rings, `Proj` of
  invariants of a Segre product, and the Chow-form image — costs 1 000+ lines each and still
  needs a morphism *into* it from the family `B ↦ L(nB)`, which is the family again. The ordered
  design makes it unnecessary.
* **`W₀ = {(b, d) : nB ∼ D}` without the auxiliary `r`**: its closedness needs `L(nB)` as a
  family; `r` is exactly what moves that family into the fixed `L(A)`.
* **An ordered target through `Λ_A = {x ∈ X^m : Σxᵢ ∈ |A|}`**: `Λ_A`'s irreducible components
  are governed by the monodromy of `|A|` (the uniform position theorem), so dominance onto one
  component only divides *some* sub-divisor of each member of `|A|`, not a prescribed `D`.
* **Positive relative dimension** (target `X^{ng}` with `r` and the second section free, `M` of
  larger degree): works but needs "generic relative `Ω`-rank ≥ trdeg" in characteristic zero;
  choosing `deg A = ng + g` makes the fibre over `d₀` finite at `w` and removes that step.
* **Rigidity at the generic point via base change of function fields**: needs
  `L_K(D) = L(D) ⊗ K` for transcendental `K ⊇ k` (Stichtenoth III.6) and genus invariance, a
  development of its own. The closed-point version needs neither.
* **Chevalley + valuative criterion instead of fibre products**: *viable* — constructible by
  `PrimeSpectrum.isConstructible_comap_image`, specialization-stable by the valuative criterion of
  `X` coordinate by coordinate, closed by
  `isClosed_of_stableUnderSpecialization_of_isConstructible` — and it avoids products entirely,
  but it re-proves properness by hand and is not the user's chosen style. Kept as the fallback
  for G3b.

### Statements corrected while spiking

Two scratch statements were wrong as first written and were fixed before being recorded:
`rank Ω[O⁄k] = 1` for the chart ring is **false** for `s = 0` or `e = 0` (the ring is `k`, whose
`Ω` is zero) and now carries `s ≠ 0`, `s ∈ L(eA)`, `0 < e`; and "the closed points of the
closure of `W` are `W`" is **false** for an arbitrary set of tuples, and is now the proved
topological lemma whose hypothesis is a chart-wise closed description. Two hypotheses were
**dropped** as unused: `rigidity` needs `n ≠ 0`, not `2 ≤ n` (the latter is for base-point
freeness of `L(nB₀)`, elsewhere), and `f₀ ∈ L(nB₀)` follows from `D₀ = nB₀ + div f₀ ≥ 0`.

### Scratch files (`$SCRATCH/s/`, all elaborating with `lake env lean`, errors 0)

`S1.lean` (general algebra: `isDomain_of_isAlgClosed`, `pointIdeal` with its quotient and base
change, the universal-divisor projectivity, the fibre rank, full height of maximal ideals, the
Krull corollary, Kähler dominance), `S2.lean` (general schemes: `fiberPow`, properness and
finite-type instances of `⊗` — **proved**, by `dsimp; infer_instance` —, closed points of a
product, `Spec A ⊗ Spec B`, tensor of open immersions — **proved** —, and closedness of the
projection — **proved**), `S3.lean` (the σ-lemma, the chart ring and its properties, the good
point, `IsIncidence`, `exists_nsmul_eq_mk`, `isPicZeroDivisible`), `S4.lean` (fibre powers of
the curve, closed points = tuples of places, chart map, and the closure lemma — **proved**),
`S5.lean` (`rigidity`). Full text below, since the scratch directory does not survive the
session.


<details><summary><code>S1.lean</code></summary>

```lean
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import ToMathlib.RingTheory.KrullDimension.TranscendenceDegree

/-! Spike S, part 1: the general commutative algebra the design needs, as statements. -/

open TensorProduct

/-! ### S-A. Geometric integrality, ring form -/

/-- Over an algebraically closed field, the tensor product of two domains is a domain, as soon as
one of them is of finite type. (Nullstellensatz: evaluate at the `k`-points of `A`.) -/
theorem Algebra.TensorProduct.isDomain_of_isAlgClosed (k A B : Type*) [Field k] [IsAlgClosed k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [IsDomain A] [IsDomain B]
    [Algebra.FiniteType k A] : IsDomain (A ⊗[k] B) := sorry

/-! ### S-D. The ideal of a point, and the universal divisor -/

namespace Algebra.TensorProduct

variable (k : Type*) {O R : Type*} [Field k] [CommRing O] [CommRing R] [Algebra k O]
  [Algebra k R]

/-- The ideal of the graph of an `R`-point `x : O →ₐ[k] R` of `Spec O` inside `Spec (R ⊗[k] O)`:
the kernel of `r ⊗ a ↦ r * x a`. For `R = k` it is the maximal ideal of the point. -/
noncomputable def pointIdeal (x : O →ₐ[k] R) : Ideal (R ⊗[k] O) :=
  RingHom.ker (Algebra.TensorProduct.lift (AlgHom.id R R) x fun _ _ ↦ .all _ _)

/-- The quotient by the ideal of a point is the base. -/
noncomputable def quotientPointIdealEquiv (x : O →ₐ[k] R) :
    ((R ⊗[k] O) ⧸ pointIdeal k x) ≃ₐ[R] R := sorry

/-- Base change: the ideal of a point maps to the ideal of the composite point. -/
theorem map_pointIdeal {T : Type*} [CommRing T] [Algebra k T] (x : O →ₐ[k] R) (φ : R →ₐ[k] T) :
    (pointIdeal k x).map (Algebra.TensorProduct.map φ (AlgHom.id k O)) =
      pointIdeal k (φ.comp x) := sorry

/-- **The universal divisor.** On a smooth curve (`Ω[O⁄k]` projective of rank one), the quotient
by a product of powers of ideals of points is finite projective over the base, of rank the total
multiplicity. This is "a sum of sections of a smooth relative curve is a relative effective
Cartier divisor", in the affine case. -/
theorem finite_projective_quotient_prod_pow_pointIdeal [Algebra.FiniteType k O]
    [Algebra.FormallySmooth k O] [IsDomain O] (hΩ : Module.rank O Ω[O⁄k] = 1)
    {ι : Type*} [Fintype ι] (x : ι → O →ₐ[k] R) (e : ι → ℕ) :
    Module.Finite R ((R ⊗[k] O) ⧸ ∏ i, pointIdeal k (x i) ^ e i) ∧
      Module.Projective R ((R ⊗[k] O) ⧸ ∏ i, pointIdeal k (x i) ^ e i) := sorry

/-- The rank, on a fibre at a `k`-point of the base. -/
theorem finrank_quotient_prod_pow_pointIdeal_of_field [Algebra.FiniteType k O]
    [IsDedekindDomain O] {ι : Type*} [Fintype ι] (x : ι → O →ₐ[k] k) (e : ι → ℕ) :
    Module.finrank k ((k ⊗[k] O) ⧸ ∏ i, pointIdeal k (x i) ^ e i) = ∑ i, e i := sorry

end Algebra.TensorProduct

/-! ### S-F. Every maximal ideal of a finitely generated domain has full height -/

theorem Ideal.height_eq_ringKrullDim_of_isMaximal {k R : Type*} [Field k] [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] [IsDomain R] (m : Ideal R) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim R := sorry

/-- The dimension lower bound the count needs: a component through a maximal ideal `m` of the
zero locus of an ideal needing `c` generators at `m` has dimension at least `dim R - c`. -/
theorem exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient {k R : Type*} [Field k]
    [CommRing R] [Algebra k R] [Algebra.FiniteType k R] [IsDomain R] (I m : Ideal R)
    [m.IsMaximal] (hIm : I ≤ m) :
    ∃ p ∈ I.minimalPrimes, p ≤ m ∧
      ringKrullDim R ≤
        ringKrullDim (R ⧸ p) + (I.map (algebraMap R (Localization.AtPrime m))).spanFinrank :=
  sorry

/-! ### S-G. Dominance from a vanishing cotangent space at one point -/

/-- If `Ω[B⁄A]` vanishes at one maximal ideal of `B`, and `dim A ≤ dim B`, then `A → B` is
injective (the morphism `Spec B → Spec A` is dominant). -/
theorem injective_algebraMap_of_subsingleton_kaehler {k A B : Type*} [Field k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [IsDomain A]
    [IsDomain B] [Algebra.FiniteType k A] [Algebra.FiniteType k B] (m : Ideal B) [m.IsMaximal]
    (hΩ : Subsingleton (m.ResidueField ⊗[B] Ω[B⁄A])) (hdim : ringKrullDim A ≤ ringKrullDim B) :
    Function.Injective (algebraMap A B) := sorry
```

</details>

<details><summary><code>S2.lean</code></summary>

```lean
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-! Spike S, part 2: the scheme-level statements, all general (fibre products in
`Over (Spec k)`). -/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- The `n`-th fibre power of a `k`-scheme, in `Over (Spec k)`. -/
noncomputable def Over.fiberPow (X : Over (Spec (.of k))) : ℕ → Over (Spec (.of k))
  | 0 => 𝟙_ _
  | n + 1 => Over.fiberPow X n ⊗ X

instance (X Y : Over (Spec (.of k))) [IsProper X.hom] [IsProper Y.hom] : IsProper (X ⊗ Y).hom := by
  dsimp; infer_instance

instance (X Y : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] :
    LocallyOfFiniteType (X ⊗ Y).hom := by
  dsimp; infer_instance

/-- **Closed points of a fibre product over an algebraically closed field are pairs.** From
`pointEquivClosedPoint` on the three schemes and the universal property of the pullback. -/
noncomputable def closedPointsTensorEquiv [IsAlgClosed k] (X Y : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] :
    closedPoints (X ⊗ Y).left ≃ closedPoints X.left × closedPoints Y.left := sorry

theorem coe_closedPointsTensorEquiv_fst [IsAlgClosed k] (X Y : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] (z : closedPoints (X ⊗ Y).left) :
    ((closedPointsTensorEquiv X Y z).1 : X.left) = (fst X Y).left z := sorry

/-- The affine fibre product: `Spec A ⊗ Spec B = Spec (A ⊗[k] B)` in `Over (Spec k)`. -/
noncomputable def Over.specTensorIso (A B : Type u) [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (A ⊗[k] B)))) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))) ⊗
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))) := sorry

/-- A tensor product of open immersions is an open immersion. -/
instance {X X' Y Y' : Over (Spec (.of k))} (f : X ⟶ X') (g : Y ⟶ Y') [IsOpenImmersion f.left]
    [IsOpenImmersion g.left] : IsOpenImmersion (f ⊗ₘ g).left := by
  rw [Over.tensorHom_left]; infer_instance

/-- **The closedness the count needs**: a closed subset of `X ⊗ Y` with `X` proper projects to a
closed subset of `Y`. -/
theorem isClosed_image_snd (X Y : Over (Spec (.of k))) [IsProper X.hom]
    {W : Set (X ⊗ Y).left} (hW : IsClosed W) : IsClosed ((snd X Y).left '' W) := by
  have : UniversallyClosed (snd X Y).left := by simp only [Over.snd_left]; infer_instance
  exact (snd X Y).left.isClosedMap W hW

end AlgebraicGeometry
```

</details>

<details><summary><code>S3.lean</code></summary>

```lean
import ToMathlib.NumberTheory.FunctionField.Proj
import ToMathlib.NumberTheory.FunctionField.Picard
import ToMathlib.NumberTheory.FunctionField.Differential
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Smooth.Basic

/-! Spike S, part 3: the first-order lemma and the curve-specific statements. -/

open FunctionField Polynomial TensorProduct

namespace Algebra.TensorProduct

variable (k : Type*) {O R : Type*} [Field k] [CommRing O] [CommRing R] [Algebra k O]
  [Algebra k R]

/-- (Copy of part 1.) The ideal of the graph of an `R`-point of `Spec O` in `Spec (R ⊗[k] O)`. -/
noncomputable def pointIdeal (x : O →ₐ[k] R) : Ideal (R ⊗[k] O) :=
  RingHom.ker (Algebra.TensorProduct.lift (AlgHom.id R R) x fun _ _ ↦ .all _ _)

/-- **Moving a point to first order is an automorphism.** If the `k[ε]`-point `xε` is the `k`-point
`x` moved in the tangent direction `x ∘ δ`, then `1 - εδ` carries `ker x ⊗ k[ε]` onto the ideal of
`xε`, so membership in a power of that ideal is read off with `δ`. No smoothness is needed. -/
theorem mem_pow_pointIdeal_dualNumber_iff (x : O →ₐ[k] k) (δ : Derivation k O O)
    (xε : O →ₐ[k] DualNumber k)
    (hxε : ∀ a, xε a = TrivSqZeroExt.inl (x a) + TrivSqZeroExt.inr (x (δ a))) (e : ℕ)
    (h η : O) :
    (1 ⊗ₜ[k] h + DualNumber.eps ⊗ₜ[k] η : DualNumber k ⊗[k] O) ∈ pointIdeal k xε ^ e ↔
      h ∈ RingHom.ker x ^ e ∧ η + δ h ∈ RingHom.ker x ^ e := sorry

end Algebra.TensorProduct

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

variable (k) in
/-- The functions regular wherever the section `s` of `eA` does not vanish: the ratios `a / sʲ`
with `a ∈ L(jeA)`. For `s ≠ 0` this is the coordinate ring of the affine chart `D₊(s)` of
`curve k A`. -/
def regularAway (A : Divisor k F) (e : ℕ) (s : F) : Subalgebra k F where
  carrier := {z | ∃ j : ℕ, ∃ a ∈ riemannRochSpace k ((j * e) • A), z = a / s ^ j}
  mul_mem' := sorry
  add_mem' := sorry
  algebraMap_mem' := sorry

/-- The chart `D₊(s)` of the curve, identified with a ring of functions. -/
noncomputable def awayEquivRegularAway (A : Divisor k F) {e : ℕ} {s : F}
    (hs : s ∈ riemannRochSpace k (e • A)) (hs0 : s ≠ 0) :
    HomogeneousLocalization.Away (sectionGrading k A) (sectionMonomial k A e hs) ≃+*
      ↥(regularAway k A e s) := sorry

theorem mem_regularAway_iff {A : Divisor k F} {e : ℕ} {s : F}
    (hs : s ∈ riemannRochSpace k (e • A)) (hs0 : s ≠ 0) (he : 0 < e) {z : F} :
    z ∈ regularAway k A e s ↔ ∀ p : Place k F, p.ord s = -(e * A p) → z ∈ p := sorry

/-! The chart ring is a smooth affine curve. The hypotheses matter: for `s = 0` or `e = 0` the
ring is `k`, whose `Ω` is zero. -/

theorem isDedekindDomain_regularAway [CharZero k] {A : Divisor k F} (hA : 0 < Divisor.deg A)
    {e : ℕ} (he : 0 < e) {s : F} (hs : s ∈ riemannRochSpace k (e • A)) (hs0 : s ≠ 0) :
    IsDedekindDomain ↥(regularAway k A e s) := sorry

theorem finiteType_regularAway [CharZero k] {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) {e : ℕ} {s : F}
    (hs : s ∈ riemannRochSpace k (e • A)) : Algebra.FiniteType k ↥(regularAway k A e s) := sorry

theorem formallySmooth_regularAway [CharZero k] [IsAlgClosed k] {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) {e : ℕ} (he : 0 < e) {s : F}
    (hs : s ∈ riemannRochSpace k (e • A)) (hs0 : s ≠ 0) :
    Algebra.FormallySmooth k ↥(regularAway k A e s) := sorry

theorem rank_kaehler_regularAway [CharZero k] [IsAlgClosed k] {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) {e : ℕ} (he : 0 < e) {s : F}
    (hs : s ∈ riemannRochSpace k (e • A)) (hs0 : s ≠ 0) :
    Module.rank ↥(regularAway k A e s) Ω[↥(regularAway k A e s)⁄k] = 1 := sorry

/-- **G0a's good point**: a reduced divisor of degree `g` with `ℓ = 1`, avoiding a finite set. -/
theorem exists_injective_riemannRochDim_eq_one [IsAlgClosed k] [CharZero k] (S : Set (Place k F))
    (hS : S.Finite) :
    ∃ b : Fin (genus k F).toNat → Place k F, Function.Injective b ∧ (∀ i, b i ∉ S) ∧
      riemannRochDim k (∑ i, Finsupp.single (b i) (1 : ℤ)) = 1 := sorry

/-- The incidence of the count, on closed points: `nB + R ∼ A ∼ R + D`. -/
def IsIncidence (A : Divisor k F) (n : ℕ) {g N : ℕ} (b r : Fin g → Place k F)
    (d : Fin N → Place k F) : Prop :=
  Pic.mk k F (n • ∑ i, Finsupp.single (b i) 1 + ∑ j, Finsupp.single (r j) 1) = Pic.mk k F A ∧
    Pic.mk k F (∑ j, Finsupp.single (r j) 1 + ∑ l, Finsupp.single (d l) 1) = Pic.mk k F A

/-- **G6**: every divisor class of degree `n g` is `n` times an effective class. -/
theorem exists_nsmul_eq_mk [IsAlgClosed k] [CharZero k] {n : ℕ} (hn : n ≠ 0) (D : Divisor k F)
    (hD : Divisor.deg D = n * genus k F) :
    ∃ B : Divisor k F, 0 ≤ B ∧ Pic.mk k F (n • B) = Pic.mk k F D := sorry

theorem isPicZeroDivisible [IsAlgClosed k] [CharZero k] : IsPicZeroDivisible k F := by
  intro n hn c hc
  sorry

end FunctionField
```

</details>

<details><summary><code>S4.lean</code></summary>

```lean
import ToMathlib.NumberTheory.FunctionField.Proj
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.RingTheory.PiTensorProduct

/-! Spike S, part 4: the curve's fibre powers, their closed points and charts, and the
incidence as a closed set. -/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TensorProduct
open AlgebraicGeometry FunctionField

namespace FunctionField

variable {k F : Type u} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]
  [CharZero k] [IsAlgClosed k]

/-- The `n`-th fibre power of a `k`-scheme (copy of part 2). -/
noncomputable def fiberPow (X : Over (Spec (.of k))) : ℕ → Over (Spec (.of k))
  | 0 => 𝟙_ _
  | n + 1 => fiberPow X n ⊗ X

variable (k) in
/-- The curve as an object of `Over (Spec k)`. -/
noncomputable def curveOver (A : Divisor k F) : Over (Spec (.of k)) := Over.mk (curveToSpec k A)

/-- **The closed points of `Xᴺ` are the `N`-tuples of places.** -/
noncomputable def closedPointsFiberPowEquiv {A : Divisor k F}
    (hA : 2 * genus k F + 1 ≤ Divisor.deg A) (N : ℕ) :
    closedPoints (fiberPow (curveOver k A) N).left ≃ (Fin N → Place k F) := sorry

/-- The chart `D₊(s)ᴺ` of `Xᴺ`: an open immersion from `Spec` of the `N`-th tensor power of the
chart ring `O` of `D₊(s)` (here `PiTensorProduct`). -/
noncomputable def chartPow {A : Divisor k F} (O : Type u) [CommRing O] [Algebra k O]
    (ι : Spec (.of O) ⟶ curve k A) [IsOpenImmersion ι] (N : ℕ) :
    Spec (.of (PiTensorProduct k fun _ : Fin N ↦ O)) ⟶ (fiberPow (curveOver k A) N).left := sorry

/-- **The incidence locus is closed**, in the form the count uses. A set `W` of closed points that
is cut out on every chart of an open cover by a closed set is the set of closed points of its
closure. Pure topology: no Jacobson hypothesis is needed, since the charts are open. -/
theorem closure_inter_closedPoints_eq {X : Type*} [TopologicalSpace X] {ι : Type*}
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = Set.univ) {W : Set X}
    (hW : W ⊆ closedPoints X) (Z : ι → Set X) (hZ : ∀ i, IsClosed (Z i))
    (hZW : ∀ i, Z i ∩ U i ∩ closedPoints X = W ∩ U i) :
    closure W ∩ closedPoints X = W := by
  refine subset_antisymm (fun x ⟨hx, hxc⟩ ↦ ?_) fun x hx ↦ ⟨subset_closure hx, hW hx⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ x : x ∈ ⋃ i, U i)
  have hxW : x ∈ closure (W ∩ U i) := (hU i).closure_inter ⟨hx, hi⟩
  have : W ∩ U i ⊆ Z i := fun y hy ↦ ((hZW i).symm ▸ hy : y ∈ Z i ∩ U i ∩ closedPoints X).1.1
  exact ((hZW i).symm ▸ ⟨⟨closure_minimal this (hZ i) hxW, hi⟩, hxc⟩ :
    x ∈ W ∩ U i).1

end FunctionField
```

</details>

<details><summary><code>S5.lean</code></summary>

```lean
import ToMathlib.NumberTheory.FunctionField.Proj
import ToMathlib.NumberTheory.FunctionField.Picard
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.TensorProduct.Maps

/-! Spike S, part 5: the rigidity at the good point, in first-order form. -/

open FunctionField Polynomial TensorProduct

namespace Algebra.TensorProduct

variable (k : Type*) {O R : Type*} [Field k] [CommRing O] [CommRing R] [Algebra k O]
  [Algebra k R]

/-- (Copy of part 1.) -/
noncomputable def pointIdeal (x : O →ₐ[k] R) : Ideal (R ⊗[k] O) :=
  RingHom.ker (Algebra.TensorProduct.lift (AlgHom.id R R) x fun _ _ ↦ .all _ _)

end Algebra.TensorProduct

namespace FunctionField

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra.IsFunctionField k F]

variable (k) in
/-- (Copy of part 3, with `e = 1`.) The functions regular wherever the section `t` of `A` does
not vanish. -/
def regularAway (A : Divisor k F) (t : F) : Subalgebra k F where
  carrier := {z | ∃ j : ℕ, ∃ a ∈ riemannRochSpace k (j • A), z = a / t ^ j}
  mul_mem' := sorry
  add_mem' := sorry
  algebraMap_mem' := sorry

/-- A section `h` of `A`, read on the chart `D₊(t)` as the function `h / t`. -/
def toRegularAway {A : Divisor k F} {t h : F} (hh : h ∈ riemannRochSpace k A) :
    ↥(regularAway k A t) :=
  ⟨h / t, 1, h, by simpa using hh, by simp⟩

/-- The `k`-point of the chart at a place where `t` does not vanish (as a section of `A`):
evaluation in the residue field, which is `k`. -/
noncomputable def pointOf [IsAlgClosed k] {A : Divisor k F} {t : F} (p : Place k F)
    (hp : p.ord t = -A p) : ↥(regularAway k A t) →ₐ[k] k := sorry

/-- The sum of a family of places, each with multiplicity one. -/
noncomputable def sumPlaces {ι : Type*} [Fintype ι] (b : ι → Place k F) : Divisor k F :=
  ∑ i, Finsupp.single (b i) 1

set_option synthInstance.maxHeartbeats 200000 in
/-- **The rigidity at the good point** (G0a's computation, in the form the count uses). The curve
is `curve k A` with `A = n B₀ + R₀`, `B₀` and `R₀` disjoint sums of `g` distinct places with
`ℓ = 1`, and `D₀ = n B₀ + div f₀`. A first-order deformation of `(b₀, r₀)`, with `d₀` fixed,
along which `1 + εη` keeps vanishing on `n B + R` and `f₀ + εη'` on `R + D₀` (on the chart
`D₊(t)` containing every point involved), moves no point, and moves the two sections only by
scalars. With the affine normalisation of the two sections this is the vanishing of the relative
cotangent space of the incidence at the good point. Only `n ≠ 0` is used (the principal part
at a point of `B₀` is `n` times its tangent vector); `n ≥ 2` is needed elsewhere, for base-point
freeness of `L(nB₀)`. -/
theorem rigidity [IsAlgClosed k] [CharZero k] {g n : ℕ} (hn : n ≠ 0)
    {b₀ r₀ : Fin g → Place k F} (hb₀ : Function.Injective b₀) (hr₀ : Function.Injective r₀)
    (hbr : ∀ i j, b₀ i ≠ r₀ j) (hℓB : riemannRochDim k (sumPlaces b₀) = 1)
    (hℓR : riemannRochDim k (sumPlaces r₀) = 1)
    {A : Divisor k F} (hA : A = n • sumPlaces b₀ + sumPlaces r₀)
    {f₀ : F} (hf₀b : ∀ i, (b₀ i).ord f₀ = -n) (hf₀r : ∀ j, (r₀ j).ord f₀ = 0)
    {d₀ : Fin (n * g) → Place k F} (hd₀ : sumPlaces d₀ = n • sumPlaces b₀ + divisor k f₀)
    {t : F} (ht : t ∈ riemannRochSpace k A)
    (htb : ∀ i, (b₀ i).ord t = -A (b₀ i)) (htr : ∀ j, (r₀ j).ord t = -A (r₀ j))
    (htd : ∀ l, (d₀ l).ord t = -A (d₀ l))
    (h1A : (1 : F) ∈ riemannRochSpace k A) (hf₀A : f₀ ∈ riemannRochSpace k A)
    {bε rε : Fin g → ↥(regularAway k A t) →ₐ[k] DualNumber k}
    (hbε : ∀ i, (TrivSqZeroExt.fstHom k k k).comp (bε i) = pointOf (b₀ i) (htb i))
    (hrε : ∀ j, (TrivSqZeroExt.fstHom k k k).comp (rε j) = pointOf (r₀ j) (htr j))
    {η η' : F} (hη : η ∈ riemannRochSpace k A) (hη' : η' ∈ riemannRochSpace k A)
    (h₁ : 1 ⊗ₜ[k] toRegularAway h1A + DualNumber.eps ⊗ₜ[k] toRegularAway hη ∈
      (∏ i, Algebra.TensorProduct.pointIdeal k (bε i) ^ n) *
        ∏ j, Algebra.TensorProduct.pointIdeal k (rε j))
    (h₂ : 1 ⊗ₜ[k] toRegularAway hf₀A + DualNumber.eps ⊗ₜ[k] toRegularAway hη' ∈
      (∏ j, Algebra.TensorProduct.pointIdeal k (rε j)) *
        ∏ l, Algebra.TensorProduct.pointIdeal k
          ((Algebra.ofId k (DualNumber k)).comp (pointOf (d₀ l) (htd l)))) :
    (∀ i, bε i = (Algebra.ofId k (DualNumber k)).comp (pointOf (b₀ i) (htb i))) ∧
      (∀ j, rε j = (Algebra.ofId k (DualNumber k)).comp (pointOf (r₀ j) (htr j))) ∧
      (∃ c : k, η = algebraMap k F c) ∧ ∃ c : k, η' = algebraMap k F c * f₀ := sorry

end FunctionField
```

</details>

### Re-costing (lines of Lean; details in the plan file)

| | pieces | estimate | risk |
|---|---|---|---|
| G3 | a: `A ⊗ₖ B` domain, `dim (A ⊗ B)`; b: fibre powers, closed points, charts; c: chart rings, `Ω` projective of rank one | 1 250–2 200 | medium (b plumbing, c Kähler API) |
| G4 | a: point ideals, invertibility, projective quotients; b: the incidence closed | 1 200–2 200 | medium (a) |
| G5 | a: full height; b: Kähler dominance; c: σ-lemma; d: good point; e: local model and rigidity | 1 650–3 150 | medium (e is long) |
| G6 | `exists_nsmul_eq_mk`, `n = 1` and `g = 0`, the `sorry` removed | 300–600 | low |

Proposed order: G3a, G3c, G4a (the algebra of one chart) → G3b, G4b → G5 → G6.

**Verification.** No library file changed. `make` in `papers/` → 233 pages (one more), all four
guards pass; pages 204–205 (chapter 15's outlook, the G2 paragraph's successor, which now
describes the construction in place of "no construction yet") rendered at 400 dpi and read, and
the corrected sentences confirmed in the text layer. Updated: the plan file (S done, G3–G6
rewritten with estimates), `.claude/helton-vinnikov.md` (an "S" section, and the audit's "no
buildable design" marked superseded), `.claude/mathlib-pitfalls.md` (this spike's traps and
finds), the `hanselka-4-1-programme` memory. Census unchanged (124 / 655 / 83). Nothing
committed.

**Open `sorry`s:** one, unchanged — `HeltonVinnikov.isPicZeroDivisible`.

**Next:** G3, starting with G3a (tensor products of domains over an algebraically closed field)
and G3c (the chart rings, and their Kähler differentials being projective of rank one).

## Seventeenth follow-up prompt — G3: fibre powers and the chart rings

**Prompt.** "Please work on G3, the next step. Please take special care of the correctness of
definitions and theorems along with code quality as the codebase is getting large."

**Outcome: G3 is done**, with no `sorry`, in twelve new `ToMathlib/` modules (~1 700 lines) and
~100 lines in five existing ones; about 1 800 lines against the 1 250–2 200 estimated. All 41
headline declarations report `[propext, Classical.choice, Quot.sound]` under `#print axioms`.
Census: **136 modules, 737 lemmas, 103 definitions** (was 124 / 655 / 83; `curve` became an
`abbrev`, so 21 definitions were added and one left the count). `lake build`: 4401 jobs, the only
warning the package's documented `sorry`. Nothing committed.

### What was built, in order

**G3a — the algebra of products (general).**
* `RingTheory/Nullstellensatz.lean`: `Ideal.exists_algHom_ker_eq_of_isMaximal` (over an
  algebraically closed `k` every maximal ideal of a finitely generated algebra is the kernel of a
  `k`-point: Zariski's lemma plus `IsAlgClosed.algebraMap_bijective_of_isIntegral`) and
  `Ideal.eq_bot_of_forall_le_ker` (in a reduced such algebra an ideal killed by every `k`-point is
  zero: the ring is Jacobson). Mathlib's `Nullstellensatz.lean` is about `MvPolynomial` only.
* `RingTheory/TensorProduct/IsDomain.lean`: `Algebra.TensorProduct.isDomain_of_isAlgClosed`,
  also an **instance**, with **no finite-type hypothesis** (the spike's statement had one). For `A`
  of finite type, write `x, y` in the `A`-basis `1 ⊗ bᵢ` from a `k`-basis of `B`; at a `k`-point
  `φ` of `A` the evaluation sends `x` to `∑ φ(xᵢ) bᵢ`, so `xy = 0` makes `φ` kill the ideal of the
  coordinates of `x` or of `y`, hence their product, which the Nullstellensatz makes zero. For
  general `A`, `x` and `y` come from `A' ⊗ B` with `A' ⊆ A` finitely generated
  (`Submodule.exists_fg_le_subset_range_rTensor_subtype`), and `A' ⊗ B → A ⊗ B` is injective by
  flatness over a field.
* `RingTheory/KrullDimension/TensorProduct.lean`: `ringKrullDim_tensorProduct`,
  `dim (A ⊗ₖ B) = dim A + dim B` for nontrivial algebras of finite type over **any field**, no
  domain needed: Noether normalizations tensor to one (`TensorProduct.map_injective_of_flat_flat`,
  `RingHom.Finite.tensorProductMap`, `MvPolynomial.tensorEquivSum`). Its engine,
  `ringKrullDim_eq_of_finite_of_injective` (a Noether normalization in `s` variables gives
  `dim = s`), was **extracted from G1's `ringKrullDim_eq_trdeg`**, which now uses it (shorter by
  two `have`s). Cross-check: the formula gives `dim (k[X] ⊗ k[Y]) = 2`, Mathlib's independent
  `Polynomial.ringKrullDim_of_isNoetherianRing` agrees.
* `RingTheory/KrullDimension/Zero.lean`: `Ring.KrullDimLE.ringKrullDim_eq_one` — a domain of
  dimension at most one, not a field, has dimension one; Mathlib has it only for PIDs, with the same
  proof.

**G3c — the chart rings.**
* `RingTheory/Kaehler/DedekindDomain.lean` (general): **a Dedekind domain `O` of finite type over
  an algebraically closed field, not a field, has projective Kähler differentials, free of rank one
  at every maximal ideal** (`projective_of_isDedekindDomain`, `free_localization_…`,
  `finrank_localization_…`, `nonempty_linearEquiv_localization_…`). **No characteristic hypothesis
  and no `FormallySmooth`.** Locally, for a local `k`-algebra with a `k`-point `φ` and maximal ideal
  `(π)`: `Ω` is generated by `dπ` (`span_D_eq_top_of_maximalIdeal_eq`: `a = φ(a) + bπ`, so
  `da = b dπ + π db`, then Nakayama) and `c dπ = 0` forces `c ∈ 𝔪` if `π ∉ 𝔪²`
  (`mem_maximalIdeal_of_smul_D_eq_zero`, through the derivation `a ↦ a - φ(a)` into `R ⧸ 𝔪²`,
  `derivationQuotientSq`). Globally, `Ω` is not torsion
  (`exists_forall_smul_eq_zero_imp_of_isDedekindDomain`): a nonzero `c` killing `Ω` would lie in
  every maximal ideal, and the Nullstellensatz kills it. That replaces the planned route through
  `KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange` and `Ω[F⁄k]` via `k(t)` entirely.
  Projectivity is `Module.projective_of_localization_maximal'` with Mathlib's instance
  `KaehlerDifferential.isLocalizedModule_map`. Cross-check: applies to `k[X]`.
* `NumberTheory/FunctionField/Holomorphy.lean`: `holomorphyRing k U`, the functions regular at every
  place of `U`; `holomorphyRing_setOf_mem_eq_chart` (the functions regular wherever `t` is are the
  functions integral over `k[t]`; the new `Place.mem_of_forall_mem_ofHeightOneSpectrum` — a
  Dedekind subring is the intersection of its places, from Mathlib's
  `mem_integers_of_valuation_le_one` — gives one inclusion); `exists_holomorphyRing_compl_eq_chart`
  (off a finite nonempty `S` it is the chart of any function with poles exactly on `S`);
  Dedekind, fraction field `F`, finite type, not a field, and its places are those off `S`.
* `BasePointFree.lean` gained `exists_forall_ord_eq_neg` (one function of `L(D)` with the full
  pole order at every place of a finite set, `2g ≤ deg D`) — **extracted from the inside of
  `exists_pencil`, which is now five lines** — and `exists_forall_mem_iff_notMem` (a function
  whose poles are exactly a prescribed finite set).
* `NumberTheory/FunctionField/BasicOpen.lean`: **`regularAway k A s` is defined as a holomorphy
  ring** (the places where `ord_p s + A p = 0`), not by ratios as the spike did, so it is a
  subalgebra with no proof; `mem_regularAway_iff_exists` is the ratio form `a / sʲ`, `a ∈ L(jA)`
  (needs `s ∈ L(A)`, `s ≠ 0`). Dedekind, fraction field, finite type, not a field, dimension one
  (`ringKrullDim_regularAway`), places (`regularAway_le_toSubalgebra_iff`,
  `heightOneSpectrumRegularAwayEquiv`), projective `Ω` — all under `deg A > 0` alone, **with no
  hypothesis on `s`**. `awayEquivRegularAway`: Mathlib's `HomogeneousLocalization.Away` at `s X`
  ≃ `regularAway k A s`, `a / (sX)ʲ ↦ a(1) / sʲ` (evaluation at `X = 1`, `sectionEval`, then
  `Localization.awayLift`), with `awayEquivRegularAway_algebraMap` for the compatibility over `k`.

**G3b — fibre powers.**
* `CategoryTheory/Monoidal/TensorPow.lean` (general): `tensorPow`, `tensorPowMap`,
  `Functor.Monoidal.tensorPowIso`; in a Cartesian category `tensorPowProj`, `tensorPowLift`,
  `tensorPowHomEquiv` (maps into `Xⁿ` are `n`-tuples), naturality, and preservation of the
  projections by any monoidal functor (from Mathlib's `μ_fst`/`μ_snd`).
* `AlgebraicGeometry/FiberPower.lean`: instances for proper / finite type / open immersion on
  products and powers in `Over S`; `isClosedMap_snd_left`; `Over.homUnitEquiv`;
  `closedPointsTensorPowEquiv` (over algebraically closed `K`, closed points of `Xⁿ` are
  `n`-tuples, the `i`-th coordinate being the image under the `i`-th projection) — through
  `K`-points and `tensorPowHomEquiv`, never a point of a pullback.
* `AlgebraicGeometry/Group/Affine.lean`: Mathlib's `braidedAlgSpec` restated at
  `CommRingCat.of R` (see dead ends).
* `Algebra/Category/CommAlgCat/TensorPow.lean`: the tensor power of `op O` in `(CommAlgCat k)ᵒᵖ`
  is `O ⊗ ⋯ ⊗ O` by `rfl`; it is of finite type, nontrivial, a domain over an algebraically closed
  field (G3a's instance), of dimension `n • dim O`.
* `NumberTheory/FunctionField/CurvePower.lean`: `curveOver k A`; `chartι hs hs0`, the chart
  `D₊(s) ⟶ curve` over `k` (an open immersion onto `D₊(sX)`); **`chartιLeft_apply`: the chart
  sends the height-one prime of a place to that place's point**, proved by comparing the two points
  on homogeneous elements of positive degree (the new `eq_of_forall_sectionMonomial_mem_iff` and
  `sectionMonomial_zero_mem_iff` in `Proj.lean`) through `Proj.awayι_preimage_basicOpen`;
  `closedPointsCurvePowEquiv` (closed points of `Xⁿ` are `n`-tuples of places);
  `chartPow hs hs0 n : Spec (O^{⊗n}) ⟶ Xⁿ` from the monoidal `algSpec`, open immersion, with
  coordinates `chartPow_tensorPowProj`; **`exists_mem_range_chartPow`: the charts `D₊(s)ⁿ` cover
  the closed points**; `ringKrullDim_unop_tensorPow_regularAway = n`.
* `Proj.lean`: `curve` is now an `abbrev` (see dead ends).

### Dead ends and traps (all recorded in `.claude/mathlib-pitfalls.md`)

* `induction x with | zero` on a tensor product: "Invalid alternative name `zero`" — the
  eliminator has only `tmul` and `add` at this pin; `TensorProduct.induction_on` is deprecated.
* `(algSpec (.of k)).Monoidal` not synthesized although `braidedAlgSpec.toMonoidal` typechecks:
  the trace showed "no instances" — a discrimination-tree key mismatch (`↑R` stuck vs. `k`).
  Restating the instance at `CommRingCat.of R` fixed it.
* The first `Over.homMk` for the chart timed out at `whnf`; the cause was an unknown identifier
  (a `private` lemma used in a public `def`), not the construction. Then `rw [Category.assoc]`
  failed with "not type-correct under the `implicit` transparency level": `curve k A` (a `def`)
  against `Proj (sectionGrading k A)`. Making `curve` an `abbrev` fixed it; `(curveOver k A).left`
  against `curve k A` has the same problem and is handled with `change`/`exact`/`congrArg`.
* `awayToField` first lacked its `hs0` argument ("Application type mismatch … expected
  `Away …`"): a section variable used only inside a `by` block of a `def` body is not included.
  Hypotheses became explicit binders.
* `(one_smul ℕ A).symm ▸ hs` inside `sectionMonomial k A 1 _` in a statement failed ("neither side
  of the equality is mentioned in the type `?m`"): `riemannRochSpace_one_smul` added as an
  equality of submodules, used as `.ge hs`.
* `MonoidalCategory C` and `CartesianMonoidalCategory C` as section variables together: instance
  diamond; separate sections. `tensorPow` had to be `@[reducible]` for `simp` to use `lift_snd`.
* `IsIso e.inv.left` and `IsOpenImmersion (chartι …).left` not found by instance search through
  `Over.Hom.left` (`(Over.forget _).map_isIso`, `inferInstanceAs`).
* `Algebra.FiniteType B (B ⊗[R] A)` needed `Mathlib.RingTheory.FiniteStability`, not imported.
* The point lemma: `simp only [Scheme.Hom.mem_preimage, …]` did nothing; the step is
  definitional — `SetLike.ext_iff.1 (Proj.awayι_preimage_basicOpen …) (Spec.map e P)` then
  `rw [← not_iff_not]; exact h` — worked out in scratch against the built module.

### Statements checked for meaning, not only type

* `ringKrullDim_tensorProduct` against Mathlib's `dim k[X,Y] = 2`;
  `Ring.KrullDimLE.ringKrullDim_eq_one` against `Polynomial.ringKrullDim_of_isNoetherianRing` on
  `k[X]`; `projective_of_isDedekindDomain` instantiated at `k[X]`.
* The chart lemmas against each other: `chartιLeft_apply` plus
  `toProjectiveSpectrum_mem_range_chartιLeft_iff` re-derive the defining property
  `ord_p s = -A p` of `heightOneSpectrumRegularAwayEquiv`.
* `ringKrullDim` of the coordinate ring of `D₊(s)²` is `2`.
* Hypotheses dropped as unnecessary: finite type in G3a's domain theorem; domain in the dimension
  formula; the characteristic in the smoothness theorem; any condition on `s` for the chart ring's
  Dedekindness, dimension and `Ω`.

### Book and notes

`make` → 235 pages, all four guards pass; pages 27 (chapter 2's census paragraph, a "twelfth
step" added), 198 (chapter 15, a paragraph "The first stage of the construction is now proved"),
218–219 (Appendix A.1.3: twelve new rows, four rows extended) rendered at 400 dpi and read;
Appendix A.2.1's counts updated. `README.md` (136 modules), `.claude/library-rules.md` (census,
directory descriptions, the `abbrev` list), `.claude/helton-vinnikov.md` (a G3 section),
`.claude/mathlib-pitfalls.md` (a seventeenth-follow-up paragraph), the plan file (G3 done,
remaining G4–G6 re-costed at 3 150–5 950), the `hanselka-4-1-programme` memory.

**Open `sorry`s:** one, unchanged — `HeltonVinnikov.isPicZeroDivisible`
(`HeltonVinnikov/Hanselka.lean:102`).

**Next:** G4 — G4a, the ideal of a moving point (`pointIdeal`), its invertibility (the diagonal
ideal of `O ⊗ O` is invertible because `Ω[O⁄k]` is locally free of rank one and `O ⊗ O` is a
domain, both now proved) and the finite projective quotients; then G4b, the incidence and its
closedness, including the splitting `Xᵐ⁺ⁿ ≅ Xᵐ ⊗ Xⁿ` and the cover of all points.

## Code review of the G3 working tree (`/code-review xhigh --fix`)

**Prompt:** `/code-review xhigh --fix`, run by the user after G3, over the uncommitted working
tree. The review ran as a background fork; this section is written by the main session from its
report and re-checked here.

**Verdict: no correctness defect in any Lean statement or proof.** Thirteen findings, all
documentation drift or duplicated proof code; eleven fixed in the working tree, two skipped.

Fixed:

* `ToMathlib/NumberTheory/FunctionField/Adele.lean` — the module docstring named a nonexistent
  `adeleSubspaceSup_eq_top_of_deg_sub_riemannRochDim` (the theorem is `adeleSubspaceSup_eq_top`);
  two hand-written proofs of `D ≤ D + single p 1` now call `Divisor.le_add_single`; and
  `finiteDimensional_and_speciality_eq_of_le`, which still carried the hand-rolled
  `(deg (D' - E)).toNat ≤ n` induction that `Divisor.le_induction` was introduced to replace, now
  uses `Divisor.le_induction` on `D' - E` (statement unchanged, 529 → 506 lines).
* `HeltonVinnikov/Hanselka.lean` — three stale docstring passages: `classGroupDivisible` called
  `classGroup_exists_pow_eq` "the assumption of this file" (it is a theorem; the assumption is
  `isPicZeroDivisible`), the module docstring announced three steps to `IsClassGroupDivisible`
  and listed two (the step `isPicZeroDivisible → classGroup_exists_pow_eq` was missing), and it
  still said the class-group divisibility was not formalized. The added lines move the `sorry`
  from `:102` to **`:107`**; `README.md`'s quoted warning line follows.
* `ToMathlib/NumberTheory/FunctionField/Affine.lean` — the docstring claimed no dimension theory
  beyond `MvPolynomial.ringKrullDim_of_isNoetherianRing`; since G1 the proof uses
  `ringKrullDim_eq_of_isIntegral`.
* `ToMathlib/NumberTheory/FunctionField/Place.lean` — the justification of "strictness on the
  left is automatic once `k ≠ F`" used a transcendental `x`, which does not cover an algebraic
  `F ≠ k`; any `x ∉ k` does the job.
* `.claude/library-rules.md` — "eight under `NumberTheory/`" is seventeen (`FunctionField.lean`
  plus the sixteen under `NumberTheory/FunctionField/`, as the same sentence says).
* `.claude/mathlib-pitfalls.md`, `.claude/helton-vinnikov.md` — `Place.ord_neg` and
  `Ring.ordFracInt_neg` were still listed as missing (both exist since G2), (S2) as still
  duplicated inside `riemannRochDim_add_divisor` (it now uses `map_mulLeft_riemannRochSpace`),
  `Ring.KrullDimLE.one_of_isIntegral` as "now in `ToMathlib/`" (G1 deleted it), the M4–M6
  milestone list at the head of the programme section contradicted the later headings, a
  "Mathlib v4.33.1 has" survived the pin bump, and G2's "converse not done" contradicted G2b.
  Each now says what changed since, rather than being deleted.
* `.claude/commands.md` — the "Searching Mathlib" section still recommended `lake exe loogle`
  and `import Mathlib` scratch files, both of which fail at v4.34.0 with "incompatible header"
  (re-confirmed by running Loogle); it now says so and names the substitutes.

Skipped, with reasons:

* `finrank_range_riemannRochResidueMap` (`Adele.lean`) redoes the kernel-rank computation that
  is inside `finiteDimensional_and_riemannRochDim_le_add_single` (`RiemannRoch.lean`). Removing
  the duplicate means changing the shape of the `RiemannRoch.lean` lemma, which is an API change
  and not a cleanup; left for a session that touches that file.
* `ToMathlib/RingTheory/KrullDimension/Integral.lean`'s docstring keeps a history note about the
  deleted `Ring.KrullDimLE.one_of_isIntegral`; harmless.

**Verification.** `lake build` → "Build completed successfully (4401 jobs)", one warning, the
documented `sorry` at `HeltonVinnikov/Hanselka.lean:107:8` (re-run by the main session after the
review). The review also built the `Challenge`/`Solution` comparator libraries, re-ran the four
book guards against the existing `main.log` (the book itself was not edited, so not rebuilt),
recounted the census (136 / 737 / 103, unchanged) and checked every backticked name in the
touched docstrings against the code and the pinned Mathlib.

**Open `sorry`s:** one, unchanged — `HeltonVinnikov.isPicZeroDivisible`
(`HeltonVinnikov/Hanselka.lean:107`, not `:102` as the G3 section above says).

## Eighteenth follow-up prompt — G4a: the ideal of a point and the universal divisor

**Prompt.** "Please work on G4, the next step. Please take special care of the correctness of
definitions and theorems along with code quality as the codebase is getting large." G4 has two
halves in the plan (G4a the algebra of one chart, G4b the incidence); by the standing rule of one
milestone at a time this session did **G4a** and stops here.

**Verdict: G4a is done**, in six new `ToMathlib/` modules and one extended one (860 lines), all
unconditional: `#print axioms` on the twenty headline declarations gives
`[propext, Classical.choice, Quot.sound]`, `lake build` is green (4 420 jobs, the only warning
the documented `sorry` at `HeltonVinnikov/Hanselka.lean:107`), `FiniteFree.exists_symm_pencil`
still reaches `sorryAx` and nothing else changed.

### Design

The plan's G4a listed `pointIdeal`, its quotient and base change, invertibility "via
`I/I² = Ω[O⁄k]` for the diagonal ideal, Nakayama, base change along a split sequence", and the
finite projective quotient `(R ⊗ O)/∏ pointIdeal^{e}` of rank `∑ e` through Mathlib's
`Module.Invertible`. Three things were done differently, each a simplification found while
reading the pinned Mathlib.

* **The general theory is about sections, not points.** Everything except the invertibility is
  proved for an arbitrary `R`-algebra `S` and a section `σ : S →ₐ[R] R` — kernel generated by the
  `s - σ s`, an `R`-direct summand, quotient `R`, base change `σ.baseChange T : T ⊗[R] S →ₐ[T] T`
  whose kernel is the base change of `ker σ` and is invertible when `ker σ` is, and **the quotient
  by a product of powers of invertible section kernels is finite projective of rank the total
  multiplicity**. The point ideal is then the kernel of Mathlib's own `AlgHom.liftEquiv k R O R x`
  (the adjunction `(O →ₐ[k] R) ≃ (R ⊗[k] O →ₐ[R] R)`), so no new map had to be defined.
* **Invertibility is a direct computation, with no Kähler differentials, no localization and no
  base change.** The plan's route — `I/I² = Ω` for the diagonal, Nakayama in `(O ⊗ O)_𝔫`, then
  transport along `R ⊗_O (O ⊗_k O) ≅ R ⊗_k O` — was replaced by an elementary criterion: a
  finitely generated nonzero ideal `I` of a domain is invertible as soon as, at every maximal
  `𝔫 ⊇ I`, some `f ∈ I` has `I ≤ (f) + 𝔫 I` (`Ideal.invertible_of_forall_exists_le_span_singleton_sup_mul`).
  Nakayama's lemma in the form `∃ r ≡ 1 mod 𝔫, r I ⊆ (f)`
  (`Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup`) gives `r = f · (r/f) ∈ I · I⁻¹`,
  so the ideal `I · I⁻¹ ∩ S` is in no maximal ideal, and Mathlib's `Submodule.tensorInvEquiv`
  turns a unit of `Submodule S K` into `Module.Invertible S I`. For the point ideal the fibre
  condition is a computation with the generators: a maximal ideal `𝔫 ⊇ pointIdeal x` of `R ⊗ O`
  is a `k`-point `w` (Nullstellensatz), `φ = w ∘ includeRight` is a `k`-point of `O`, and with
  `𝔪_φ = (π) + 𝔪_φ²` (Dedekind: `Ideal.eq_prime_pow_of_succ_lt_of_le`) every generator
  `1 ⊗ a - x a ⊗ 1` is `(1 ⊗ b)(1 ⊗ π - x π ⊗ 1)` modulo `𝔫 · pointIdeal x`, because the
  generators obey the Leibniz rule `d(ab) = (1 ⊗ a) d b + (x b ⊗ 1) d a`. The domain hypothesis
  is on `R ⊗[k] O`, which G3a gives for `R` a domain. Hypotheses: `O` Dedekind, of finite type
  over the algebraically closed `k`, not a field; `R` a domain of finite type — the chart rings
  and their tensor powers. `¬ IsField O` is necessary (for `O = k` the ideal is zero).
* **The rank is proved over a field by a dimension count and read off the fibres in general.**
  The step is the `R`-split exact sequence `0 → I/IJ → S/IJ → S/I = R → 0` with
  `I/IJ = (S/J) ⊗[S] I` (`AlgHom.quotientMulEquiv`, from `Function.Exact.splitSurjectiveEquiv`),
  `(S/J) ⊗[S] I` being invertible over `S/J` (Mathlib's base-change instance). Finiteness and
  projectivity over `R` follow by transitivity (`Module.Finite.trans`, and the new
  `Module.Projective.trans`). Over a field `κ`, `dim ((S/J) ⊗[S] I) = dim (S/J)` because an
  invertible module over an Artinian algebra is free (`Module.Invertible.finrank_eq_finrank`, from
  Mathlib's `Subsingleton (CommRing.Pic R)` for semilocal `R`), so each factor of a kernel adds
  one. At a prime `p` of a general `R`, `Module.rankAtStalk_eq` is the dimension of the fibre
  `κ(p) ⊗_R Q`, which `Algebra.TensorProduct.tensorQuotientEquiv` identifies with the quotient of
  `κ(p) ⊗[R] S` by the product of the base-changed kernels (`Ideal.mapHom` for `map_prod`), where
  the field case applies — this is where `invertible_ker_baseChange` is needed, and it is the
  only place.

Two routes were considered and not taken, recorded so that they are not retried: (i) obtaining
`Module.Invertible` from "finite projective, locally free of rank one" — Mathlib has no such
lemma, and writing one means localizing `contractLeft` through `IsLocalizedModule` instances for
duals and tensor products; (ii) proving invertibility for the diagonal ideal only (where G3's
`Ω` results would give the cyclicity) and transporting — `Module.Invertible` along a ring
isomorphism is more plumbing than the direct computation, which is the same for `x = id` and for
general `x`.

### What was built

* `ToMathlib/Algebra/Module/Projective.lean` (31 lines) — `Module.Projective.trans`: a projective
  module over a projective algebra is projective over the base (a direct summand of `M →₀ A`,
  a direct sum of copies of `A`). Mathlib has `Module.Finite.trans` and `Module.Flat.trans`.
* `ToMathlib/RingTheory/PicardGroup.lean` (105) — `Module.Invertible.finrank_eq_finrank` (an
  invertible module over a finite-dimensional algebra has the dimension of the algebra) and
  `Ideal.invertible_of_forall_exists_le_span_singleton_sup_mul` (the criterion above).
* `ToMathlib/RingTheory/FiniteStability.lean` (24) — `Algebra.TensorProduct.finiteType`, an
  instance: `A ⊗[R] B` is of finite type when both are. G3's `CommAlgCat/TensorPow.lean` now
  uses it instead of `Algebra.FiniteType.trans` by hand.
* `ToMathlib/RingTheory/DedekindDomain/Ideal/Lemmas.lean` (+16) —
  `Ideal.exists_span_singleton_sup_sq_eq`: `P = (π) + P ^ 2` for `π ∈ P ∖ P ^ 2`, the cotangent
  line of a Dedekind domain at a nonzero prime.
* `ToMathlib/RingTheory/Ideal/Section.lean` (369) — the section theory: `AlgHom.ker_eq_span`,
  `kerRetraction`, `quotientKerEquiv`, `baseChange` with `ker_baseChange` and
  `invertible_ker_baseChange`, `quotientMulEquiv`, `finite_and_projective_quotient_ker_mul`,
  `_pow_ker_mul`, `finrank_quotient_ker_mul`, `_pow_ker_mul`, and the three product theorems
  `finite_and_projective_quotient_prod_pow_ker`, `finrank_quotient_prod_pow_ker`,
  `rankAtStalk_quotient_prod_pow_ker`.
* `ToMathlib/RingTheory/TensorProduct/PointIdeal.lean` (91) — `Algebra.TensorProduct.pointIdeal`,
  `mem_pointIdeal_iff`, `one_tmul_sub_tmul_one_mem_pointIdeal`, `pointIdeal_eq_span`,
  `quotientPointIdealEquiv`, `pointIdeal_id` (`= KaehlerDifferential.ideal k O`),
  `map_pointIdeal`.
* `ToMathlib/RingTheory/DedekindDomain/PointIdeal.lean` (240) —
  `exists_pointIdeal_le_span_singleton_sup_mul`, `pointIdeal_ne_bot`, `pointIdeal_fg`,
  **`invertible_pointIdeal`**, `invertible_kaehlerDifferential_ideal` (the diagonal of a smooth
  affine curve is a Cartier divisor), and the universal divisor:
  `finite_quotient_prod_pow_pointIdeal`, `projective_quotient_prod_pow_pointIdeal`,
  `rankAtStalk_quotient_prod_pow_pointIdeal`, `finrank_quotient_prod_pow_pointIdeal`.

The census moves from 136 / 737 / 103 to **142 modules, 772 lemmas, 109 definitions** (six new
definitions: `kerRetraction`, `quotientKerEquiv`, `baseChange`, `quotientMulEquiv`, `pointIdeal`,
`quotientPointIdealEquiv`; the private `kerMul` is not counted, as the rule counts `^def`).

### Statements checked for meaning, not only type

* The rank statement is at **every** prime (`Module.rankAtStalk`), not only at closed points:
  G4b's closed condition and G5's local model need the quotient locally free of constant rank
  everywhere, and the closed-point version would have needed
  `rankAtStalk_eq_of_le_of_finite_of_flat` to spread. Over a field the `finrank` form says the
  fibre `O ⧸ ∏ 𝔪ᵢ^{eᵢ}` has dimension `∑ eᵢ`; the scratch check
  `finrank k ((k ⊗[k] O) ⧸ ∏ _ : Fin 1, pointIdeal x ^ e) = e` elaborates.
* `invertible_kaehlerDifferential_ideal` instantiated at the chart ring: for `0 < deg A` and any
  `s`, `Module.Invertible (regularAway k A s ⊗[k] regularAway k A s) (KaehlerDifferential.ideal k _)`
  from G3's `isDedekindDomain_regularAway`, `finiteType_regularAway`, `not_isField_regularAway`
  (scratch, elaborates).
* `¬ IsField O` was checked to be necessary rather than an artefact (`O = k` gives the zero ideal).

### Errors and fixes (all in `.claude/mathlib-pitfalls.md`)

`RingHom.mem_ker` takes its map implicitly; `Algebra.TensorProduct.liftEquiv` is a different
constant from `AlgHom.liftEquiv`; inside `namespace Algebra.TensorProduct` the bare
`TensorProduct.rid_tmul` is the `AlgEquiv` lemma and silently unused; `rightAlgebra` must be a
local instance; `Module.Finite.prod` needs `Mathlib/RingTheory/Finiteness/Prod.lean`; `I.map f`
with a linear `f` still elaborates as `Ideal.map`; `simpa` re-simplifies `s ∈ ker σ` to
`σ s = 0`; instance search does not unfold the `def` `pointIdeal`; `Ideal.bot_lt_of_maximal _`
is stuck; `Submodule.smul_eq_mul` does not exist (the two are defeq); a `Function.Injective.comp`
against `⇑(f ∘ₗ g)` needs the composite spelled out.

### Mathlib: searched for, found and missing

Found (none rebuilt): the whole `Module.Invertible` API of `RingTheory/PicardGroup.lean`
including the base-change instance, `Subsingleton (CommRing.Pic R)` for semilocal `R` and the
units of `Submodule R A`; `Ideal.eq_prime_pow_of_succ_lt_of_le`;
`Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup`;
`Algebra.TensorProduct.tensorQuotientEquiv`; `Function.Exact.splitSurjectiveEquiv`;
`Module.rankAtStalk_eq`; `Ideal.tensorCotangentEquiv` (not needed); `IsArtinianRing.of_finite`;
`Submodule.exists_dual_map_eq_bot_of_notMem`. Missing: `Module.Projective.trans`,
`Algebra.FiniteType R (A ⊗[R] B)`, a criterion "locally free of rank one ⟹ `Module.Invertible`",
anything about the kernel of an algebra retraction, and **upper semicontinuity of the fibre
dimension of a finitely generated module** — G4b's first task.

### Verification

`lake build`: "Build completed successfully (4420 jobs)", sole warning
`HeltonVinnikov/Hanselka.lean:107:8: declaration uses sorry`. `#print axioms` on the twenty
headline declarations: `[propext, Classical.choice, Quot.sound]`; `FiniteFree.exists_symm_pencil`
unchanged. Long-line check clean on all new files. Nothing committed.

### Bookkeeping

`ToMathlib.lean` (six imports), `README.md` (142 modules), `.claude/library-rules.md` (census
and directory census, the thirteenth step), `.claude/helton-vinnikov.md` (G4a section),
`.claude/mathlib-pitfalls.md`, the book (chapter 15's G-narrative gains the paragraph on the
ideal of a moving point and its "what remains" loses that item; Appendix A.1.3 gains six rows
and the `Ideal/Lemmas.lean` row its new lemma; chapter 2 §1.4 and Appendix A.2.1 carry the
census), the plan file and the `hanselka-4-1-programme` memory.

**Next: G4b** — the coordinate points `O → O^{⊗N}`, upper semicontinuity of the fibre dimension
of a finitely generated module, the chart-wise closed sets and their closed points, the closure
lemma, and the closedness of the projection.

## Nineteenth follow-up prompt — G4b: the incidence

**Prompt.** "Please work on G4b, the next step. Please take special care of the correctness of
definitions and theorems along with code quality as the codebase is getting large."

**Verdict: G4b is done**, in three new `ToMathlib/` modules and eleven extended ones (about
1 100 lines net), all unconditional: `#print axioms` on the thirty-three headline declarations
gives `[propext, Classical.choice, Quot.sound]`, `lake build` is green (the only warning the
documented `sorry` at `HeltonVinnikov/Hanselka.lean:107`), `FiniteFree.exists_symm_pencil` still
reaches `sorryAx` and nothing else changed. A scratch cross-check composes the whole API into
the shape G6 will consume: *a closed point `d` of `X^{ng}` in the image, under the projection
to the last coordinates, of the closure of the incidence locus is `IsIncidence A n b r d` for
some `b, r`.*

### Design

The plan's G4b listed the coordinate points `O → O^{⊗N}`, semicontinuity of the fibre
dimension, the chart-wise closed sets and their closed points, the closure lemma and the closed
projection. All five were built, with three decisions worth recording.

* **The closed condition is a degeneracy locus, stated in Mathlib's generality.** For any map
  `f : P → Q` of finite modules over a commutative ring whose fibres have constant dimensions
  `l` and `m`, the primes at which `f` fails to be injective on the fibre form a closed set
  (`LinearMap.isClosed_setOf_not_injective_baseChange_residueField`): there the fibre of the
  cokernel has dimension at least `m + 1 - l`, and **the fibre dimension of a finitely generated
  module is upper semicontinuous** (`Module.upperSemicontinuous_finrank_residueField_tensorProduct`,
  Nakayama in geometric form — `d` elements spanning the fibre at `p` generate the module off
  the closed support of the finite module they fail to generate). So no local freeness of the
  universal divisor is used for closedness, only its constant fibre dimension (G4a); the
  statement is Mathlib's `UpperSemicontinuous` and the set is a preimage of `Set.Ici`.
* **The fibre criterion goes through a general fibre computation.** The fibre of
  `S ⧸ ∏ (ker σᵢ)^{eᵢ}` over any `R`-algebra `T` is the same quotient of `T ⊗[R] S` by the
  base-changed sections (`AlgHom.quotientProdPowKerBaseChangeEquiv`, extracted from G4a's rank
  proof, which now uses it); for point ideals it is the quotient of `T ⊗[k] O` at the
  `T`-points (`quotientProdPowPointIdealBaseChangeEquiv`), and at a `k`-point `z` it is
  `O ⧸ ∏ 𝔪ᵢ^{eᵢ}` for `𝔪ᵢ = ker (z ∘ xᵢ)`. At a maximal ideal the residue field is `R ⧸ 𝔪`,
  so injectivity on the fibre may be tested over `k` itself
  (`LinearMap.injective_baseChange_residueField_iff_of_surjective`), and the base-changed
  evaluation becomes `v ↦ φ v mod ∏ 𝔪ᵢ^{eᵢ}` (`injective_evalDivisor_baseChange_iff`).
* **The gluing is pure topology, and the charts need only reach the closed points.** A set of
  closed points which on every member of an open family reaching the closed points is the set
  of closed points of a closed set is the set of closed points of its closure
  (`closure_inter_closedPoints_eq_self`, in `Topology/JacobsonSpace.lean` beside
  `closedPoints`). The spike's S4 lemma asked the cover to be of the whole space; G3's cover
  `exists_mem_range_chartPow` reaches only the closed points, and that suffices because the
  point being tested is closed. The chart-wise description is `IsChartwiseClosed`: on each
  `D₊(s)ᴺ` a closed subset of `Spec (O^{⊗N})` whose `k`-points are exactly the tuples in the
  set; the `k`-points of the chart are the kernels of the `k`-points of `O^{⊗N}`
  (`PrimeSpectrum.exists_algHom_ker_eq_of_isClosed_singleton`, the Nullstellensatz for closed
  points), and their tuples of places are `pointPlaces`, the places of the kernels of the
  restrictions along the coordinate inclusions `CommAlgCat.tensorPowIncl`.

The bridge from ideals to divisors is `sectionToRegularAway_mem_prod_pow_ker_iff`: a section `h`
of `A` has `h / s ∈ ∏ 𝔪ᵢ^{eᵢ}` on the chart exactly when `h ∈ L(A - ∑ eᵢ [zᵢ])`. It rests on
**membership in a product of powers of height-one primes, the primes possibly repeated**
(`IsDedekindDomain.HeightOneSpectrum.mem_prod_pow_iff`: regroup to the distinct primes, whose
product of powers is their intersection by Mathlib's `HeightOneSpectrum.inf_pow_eq_prod`), and
on `Place.mem_asIdeal_pow_iff`, the order form `b ∈ v ^ n ↔ n ≤ ord_v b`. The incidence itself,
`IsIncidence A n b r d : nB + R ∼ A ∧ R + D ∼ A`, is the intersection of two vanishing loci with
multiplicity vectors `(n, 1, 0)` and `(0, 1, 1)` on `X^{g+g+ng}` (`incidenceLocus`); the
identification `append_mem_incidenceLocus_iff` uses that a section vanishing on a divisor of
degree `deg A` has exactly that divisor of zeros (`riemannRochSpace_sub_ne_bot_iff_mk_eq`, from
`deg (div h) = 0`), and needs `deg A = ng + g`, which is what S's choice `A = nB₀ + R₀` gives.

### What was built

* `ToMathlib/RingTheory/Spectrum/Prime/Semicontinuity.lean` (new, 215 lines): the fibre is
  spanned by the `1 ⊗ m`; `Module.upperSemicontinuous_finrank_residueField_tensorProduct`;
  `LinearMap.isClosed_setOf_not_injective_baseChange_residueField`;
  `LinearMap.injective_baseChange_congr` (an isomorphism of coefficient algebras) and
  `LinearMap.injective_baseChange_residueField_iff_of_surjective`.
* `ToMathlib/Topology/JacobsonSpace.lean` (new, 33 lines): `closure_inter_closedPoints_eq_self`.
* `ToMathlib/NumberTheory/FunctionField/Incidence.lean` (new, 553 lines): `pointPlace`,
  `kerHeightOneSpectrum`, `sectionToRegularAway` (`h ↦ h / s`, `k`-linear into the chart ring),
  `sum_single_apply`, `sectionToRegularAway_mem_prod_pow_ker_iff`; `chartPowRing`,
  `pointPlaces`, `IsChartwiseClosed` with `.inter`, `vanishingLocus`,
  `isChartwiseClosed_vanishingLocus`; `tuplePoints` with `mem_tuplePoints_iff`,
  `tuplePoints_inter`, `chartPowLeft` (the chart with its source spelled
  `Spec (.of (chartPowRing s N))`), `closedPointsCurvePowEquiv_chartPowLeft_ker` (the
  `k`-points of the chart go to the tuples of their places),
  `closure_tuplePoints_inter_closedPoints`; `sumPlaces`, `IsIncidence`, `incidenceMult₁/₂`,
  `incidenceLocus`, `isChartwiseClosed_incidenceLocus`, `deg_sum_single`,
  `riemannRochSpace_sub_ne_bot_iff_mk_eq`, `append_mem_incidenceLocus_iff`;
  `closedPointsCurvePowEquiv_tensorPowProjMap_left`, `isClosedMap_tensorPowProjMap_left`,
  `exists_mem_tuplePoints_of_mem_image_closure`.
* Extended: `RingTheory/Ideal/Section.lean` (`map_prod_pow_ker_includeRight`,
  `quotientProdPowKerBaseChangeEquiv` with its `tmul_mk`,
  `finrank_residueField_tensorProduct_quotient_prod_pow_ker`; the rank proof rewired);
  `RingTheory/TensorProduct/PointIdeal.lean` (`baseChange_liftEquiv`,
  `ker_baseChange_liftEquiv`, `quotientProdPowPointIdealBaseChangeEquiv`,
  `liftEquiv_eq_comp_lid`, `pointIdeal_eq_comap_ker`, `quotientProdPowPointIdealEquivQuotient`,
  `evalDivisor` with `evalDivisor_tmul`); `RingTheory/DedekindDomain/PointIdeal.lean`
  (`finrank_quotient_prod_pow_ker`,
  `finrank_residueField_tensorProduct_quotient_prod_pow_pointIdeal`,
  `finrank_residueField_tensorProduct_baseChange`,
  `isClosed_setOf_not_injective_evalDivisor_baseChange`, `injective_evalDivisor_baseChange_iff`);
  `RingTheory/DedekindDomain/Ideal/Lemmas.lean` (`HeightOneSpectrum.mem_prod_pow_iff`);
  `NumberTheory/FunctionField/Place.lean` (`mem_asIdeal_pow_iff`);
  `RingTheory/Nullstellensatz.lean` (`PrimeSpectrum.exists_algHom_ker_eq_of_isClosed_singleton`,
  at the cost of the Zariski-topology import, recorded in its docstring);
  `CategoryTheory/Monoidal/TensorPow.lean` (`tensorPowProjMap`, the projection along an index
  map, with its coordinate lemma); `Algebra/Category/CommAlgCat/TensorPow.lean`
  (`tensorPowIncl`, the coordinate inclusions); `AlgebraicGeometry/FiberPower.lean`
  (`isProper_left_of_isProper`, `isClosedMap_left_of_isProper`, `compactSpace_of_isProper`,
  `left_apply_mem_closedPoints`, `closedPointsTensorPowEquiv_tensorPowProjMap_left`);
  `ToMathlib.lean` (three imports, 145 in all).

### Statements checked for meaning, not only type

* The threshold of the degeneracy locus is `m + 1 - l` in `ℕ`: for `l ≤ m` it is the honest
  `m - l + 1`, and for `l > m` it is `0`, when the condition is vacuous — as it should be, since a
  map from a bigger fibre is never injective. The `lia` step checks the three-term identity
  `dim ker + dim range = l`, `dim coker + dim range = m`.
* `riemannRochSpace_sub_ne_bot_iff_mk_eq` needs no effectivity of `E`: `A + div h - E ≥ 0` of
  degree zero is zero whatever `E` is. The first draft carried `0 ≤ E`; the linter flagged it
  unused and it was dropped.
* `injective_evalDivisor_baseChange_iff` uses none of the Dedekind, finite-type, domain or
  algebraically-closed hypotheses of its section (the linter's list); only the closedness of the
  locus does. It stays in the Dedekind file because it needs `k` a field, which the general
  point-ideal file does not assume, and is `omit`ted accordingly.
* The cross-check `$SCRATCH/cross.lean` proves from the new API: for `deg A = ng + g`, a closed
  point `d` of `X^{ng}` in the projected closure of `incidenceLocus A n g` has
  `IsIncidence A n b r (places of d)` for some `b, r` — through
  `exists_mem_tuplePoints_of_mem_image_closure`, `closedPointsCurvePowEquiv_tensorPowProjMap_left`
  and `Fin.append_castAdd_natAdd`. That is exactly G6's step after G5's dominance.

### Errors and fixes (all in `.claude/mathlib-pitfalls.md`)

`set κ := p.asIdeal.ResidueField` makes `lia` fail (the `abbrev` unfolds under later rewrites
and the atoms differ), and `clear_value κ` loses its `Semiring` instance — `generalize` the three
dimensions to naturals; `Module.mem_support_iff_nontrivial_residueField_tensorProduct` in a
`rw … at` and `Module.support_eq_zeroLocus ▸` are "typeclass instance problem is stuck"; `rw` of
the definition of an equivalence whose source is spelled with `pointIdeal` leaves a goal that is
"not type-correct under implicit transparency", `erw` times out, and the `tmul_mk` lemma is
`rfl`; the source of `(chartPow hs hs0 N).left` is `((algSpec _).obj _).left`, on which `rw` and
instance search both fail, cured by the one definition `chartPowLeft` with the clean source;
`omit … in` after a docstring, `|>.comap` precedence, `TensorProduct.lid` inside
`namespace Algebra.TensorProduct`, `▸` with a set equality, `Over.comp_left_apply` (does not
exist), `Continuous.isClosed_preimage` (it is `IsClosed.preimage`), the argument order of
`IsClosed.exists_closed_singleton`, `Finset.sum_fiberwise` needing a `Fintype` fibre index,
`Fin.natAdd` turned into `addNat` by `simp`, `Fin.append_castAdd_natAdd` needing its `f` named,
`RingHom.ker_isPrime` being a theorem and not an instance, `AlgEquiv.coe_algHom` deprecated.

### Mathlib: searched for, found and missing

Found (none rebuilt): `UpperSemicontinuous` with `upperSemicontinuous_iff_isOpen_preimage` and
`isClosed_preimage`; `Module.support_eq_zeroLocus`,
`Module.mem_support_iff_nontrivial_residueField_tensorProduct`; `exists_linearIndependent'`,
`LinearIndependent.finite`, `finrank_range_le_card`; `lTensor_exact` (root namespace),
`LinearMap.lTensor_surjective`, `LinearMap.exact_subtype_mkQ`, `exact_map_mkQ_range`,
`LinearMap.baseChange_eq_ltensor`; `Submodule.finrank_quotient_add_finrank`
(`Dimension/RankNullity.lean`); `Ideal.bijective_algebraMap_quotient_residueField`,
`Ideal.quotientKerAlgEquivOfSurjective`, `Ideal.quotientEquivAlgOfEq`, `Ideal.quotientEquivAlg`;
`LinearMap.liftBaseChange`, `TensorProduct.AlgebraTensorModule.cancelBaseChange`,
`Algebra.TensorProduct.cancelBaseChange`, `Module.finrank_baseChange`;
`HeightOneSpectrum.inf_pow_eq_prod` (the deprecated `inf_prime_pow_eq_prod`),
`intValuation_le_pow_iff_dvd`, `intValuation_eq_exp_neg_multiplicity`, `Ideal.dvd_span_singleton`;
`Finset.prod_fiberwise_of_maps_to`, `Finset.prod_pow_eq_pow_sum`, `Finset.inf_eq_iInf`;
`PrimeSpectrum.isClosed_singleton_iff_isMaximal`, `IsInducing.image_eq_isClosed_inter_range`,
`preimage_closedPoints_subset`, `IsClosed.exists_closed_singleton`; `IsProper.of_comp`,
`QuasiCompact.compactSpace_of_compactSpace`, `Scheme.compactSpace_of_isAffine`,
`algSpec_map_left`, `AlgHom.toUnder_right`, `Spec.map_apply`; `MulEquiv.isField`,
`Fin.sum_univ_add`, `Fin.append_castAdd_natAdd`. Missing (now in `ToMathlib/`): upper
semicontinuity of the fibre dimension of a finitely generated module, the closed degeneracy locus
of a map of modules of constant fibre dimension, the residue field at a maximal ideal compared
with a surjection onto a field, membership in a product of powers of height-one primes with
repetitions, the ring-level "closed points of `Spec` of a finitely generated algebra over an
algebraically closed field are the `k`-points", properness of a morphism between proper
`S`-schemes packaged for `Over S`, the projection of a fibre power along an index map, and the
`closedPoints` gluing lemma.

### Verification

`lake build`: green, sole warning `HeltonVinnikov/Hanselka.lean:107:8: declaration uses sorry`.
`#print axioms` on the thirty-three headline declarations (`$SCRATCH/axioms2.lean`):
`[propext, Classical.choice, Quot.sound]`; `FiniteFree.exists_symm_pencil` unchanged. The
cross-check `$SCRATCH/cross.lean` elaborates. Long-line check clean on all new files. Census
recomputed mechanically: 145 modules, 826 lemmas, 128 definitions. Nothing committed.

### Bookkeeping

`ToMathlib.lean` (three imports), `README.md` (145 modules), `.claude/library-rules.md` (census
and directory census, the fourteenth step), `.claude/helton-vinnikov.md` (G4b section),
`.claude/mathlib-pitfalls.md`, the book (chapter 15's G-narrative gains the paragraph on the
incidence and its "what remains" loses that item; Appendix A.1.3 gains three rows and eleven
rows their new lemmas; chapter 2 §1.4 and Appendix A.2.1 carry the census), the plan file and
the `hanselka-4-1-programme` memory.

**Next: G5** — dominance at the good point: full height of maximal ideals and the local Krull
bound (G5a), dominance from a vanishing cotangent space (G5b), the σ-lemma (G5c), the good point
by Riemann–Roch alone (G5d), and the local model with the rigidity computation (G5e).

## Twentieth follow-up prompt — G5, first half (a–d): full height, Kähler dominance, the σ-lemma, the good point

**Prompt.** "Please work on G5, the next step. Please take special care of the correctness of
definitions and theorems along with code quality as the codebase is getting large."

**Verdict: G5a–G5d are done**, in five new `ToMathlib/` modules and three extended ones (about
760 lines of new modules, some 90 lines in the extended ones), all unconditional; G5e — the
local model and the rigidity computation — is the remaining half of the milestone and is not
started. Per the standing rule the session stops here and reports. `lake build` is green with
the documented `sorry` as the only warning (see Verification).

### Design

* **G5a, full height (`RingTheory/KrullDimension/Maximal.lean`).** Every maximal ideal `𝔪` of a
  finitely generated domain `R` over a field has `height 𝔪 = ringKrullDim R`
  (`Ideal.height_eq_ringKrullDim_of_isMaximal`). The route is Noether normalization plus going
  down, and it is short because v4.34.0 has both halves: `exists_finite_inj_algHom_of_fg`
  presents `R` as a finite extension of `P = k[X₁..X_d]`, the instance `Algebra.HasGoingDown P R`
  (integral over the integrally closed `P`, a UFD) applies, and Mathlib's
  `Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown` gives `height 𝔪 = height (𝔪 ∩ P) +
  height (𝔪 ⧸ (𝔪 ∩ P) R)`. The last term is zero by incomparability (`IsIntegral.under_lt_under`:
  the image of `𝔪` is a minimal prime of `R ⧸ (𝔪 ∩ P)R`), and `height 𝔫 = d` for a maximal ideal
  of `k[X₁..X_d]` is an induction on `d` through `MvPolynomial.finSuccEquiv`, Mathlib's
  `Polynomial.height_eq_height_add_one` (a maximal ideal of `A[X]` has the height of its
  contraction plus one) and `Polynomial.isMaximal_comap_C_of_isJacobsonRing` for the contraction
  being maximal. Then `ringKrullDim R = ringKrullDim P = d` by G1. **The tensor-product route**
  (chains in `A ⊗ B` from chains in `A` and `B`, through G3a's domain theorem) was designed and
  rejected: it needs the maximal ideals of `A ⊗ B` to be pairs, which is a Nullstellensatz
  argument, and it still needs a base case for polynomial rings.
* **Krull's bound at a maximal ideal**
  (`Ideal.exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient`): if `I ≤ 𝔪` needs `c`
  generators in the local ring `R_𝔪`, then some minimal prime `p` of `I` below `𝔪` has
  `dim R ≤ dim (R ⧸ p) + c`. This is Mathlib's global
  `ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank` (for an ideal in the Jacobson radical)
  applied to the local ring — whose dimension is `height 𝔪 = dim R` by G5a and
  `IsLocalization.AtPrime.ringKrullDim_eq_height` — followed by a chain of maximal length in
  `R_𝔪 ⧸ I R_𝔪`, transported to `Spec R` along the two comaps and then to `Spec (R ⧸ p)` for a
  minimal prime `p` of `I` below its head (`le_ringKrullDim_quotient_of_ltSeries`, the one
  `LTSeries` construction by hand). This is the shape G5e's dimension count will consume:
  the local model's incidence ideal has `2m` generators near the good point, so a component
  through it has dimension at least `dim R' - 2m = ng`.
* **G5b, dominance (`RingTheory/KrullDimension/Unramified.lean`).** For finitely generated
  domains `A → B` over a field with `dim A ≤ dim B`, if the cotangent space `κ(w) ⊗ Ω[B⁄A]`
  vanishes at one prime `w` of `B` then `A → B` is injective
  (`injective_algebraMap_of_subsingleton_residueField_tensorProduct_kaehler`). Three steps, each
  its own lemma. (i) `Frac B` is formally unramified over `A`: the support of the finite module
  `Ω[B⁄A]` is closed under specialization, so missing `w` it misses the generic point, and
  `Ω[Frac B⁄A]` is the localization of `Ω[B⁄A]` at `⊥` (`KaehlerDifferential.isLocalizedModule_map`
  at the submonoid `⊥.primeCompl`, which is `nonZeroDivisors B` by `Ideal.primeCompl_bot`).
  (ii) A field `L`, essentially of finite type and formally unramified over a domain `A` embedded
  in it, is algebraic over `A`: `Frac A → L` is formally unramified by `of_restrictScalars`,
  finite by `Algebra.FormallyUnramified.finite_of_free`, and `Algebra.IsAlgebraic.trans` through
  the localization. (iii) With `A'` the image of `A` in `B`, G1's `ringKrullDim_eq_add_trdeg`
  gives `dim B = dim A' + trdeg_{A'} B`, the transcendence degree is zero by (ii) read through
  `Algebra.trdeg_eq_of_isFractionRing`, and a proper quotient of `A` has smaller dimension
  (`ringKrullDim_quotient_succ_le_of_ne_bot`), so the kernel is zero. **The prime `w` need not
  be maximal**, and (iii) is stated for an abstract subring
  (`ringKrullDim_eq_of_formallyUnramified_fractionRing`), the quotient `A ⧸ ker` entering only
  in the final theorem with its instances built by hand.
* **G5c, the σ-lemma.** Two general modules and one section. `RingTheory/Derivation/Flow.lean`:
  for a derivation `δ` of a `k`-algebra `O` and a square-zero element `ε` of a `k`-algebra `R`,
  `a ↦ 1 ⊗ a + ε ⊗ δ a` is a `k`-algebra map `O → R ⊗[k] O` (Leibniz plus `ε² = 0`), extending
  to an `R`-algebra endomorphism `Derivation.flow δ hε` of `R ⊗[k] O`; the flows compose
  additively (`flow_comp_flow`), so the flow is an automorphism with inverse the flow of `-δ`,
  and `comap (flow δ) = map (flow (-δ))` on ideals (`comap_flow`).
  `RingTheory/TensorProduct/DualNumber.lean`: `k[ε] ⊗[k] M = M ⊕ εM` with its two coordinates,
  `1 ⊗ u + ε ⊗ v = 0 ↔ u = v = 0`, and membership in an extended ideal coordinatewise
  (`one_tmul_add_eps_tmul_mem_map_includeRight_iff`, through Mathlib's `tensorQuotientEquiv`).
  In `TensorProduct/PointIdeal.lean`: the ideal of the constant `R`-point at a `k`-point is the
  extended maximal ideal (`pointIdeal_ofId_comp`); **a moved point is the flow of a derivation**
  — if `xε a = x a + ε · x (δ a)` then `pointIdeal xε = comap (flow δ) (𝔪ₓ (R ⊗ O))`
  (`pointIdeal_eq_comap_flow`), the two evaluations agreeing on the `1 ⊗ a` —, hence for
  finitely many points moving along one `δ` the product of powers of their ideals is the
  preimage of the extended product (`prod_pow_pointIdeal_eq_comap_flow`), and the **σ-lemma**
  `one_tmul_add_eps_tmul_mem_prod_pow_pointIdeal_iff` in the shape the spike's `rigidity` uses:
  `1 ⊗ h + ε ⊗ η ∈ ∏ pointIdeal(xεᵢ)^{eᵢ} ↔ h ∈ ∏ 𝔪ᵢ^{eᵢ} ∧ η + δ h ∈ ∏ 𝔪ᵢ^{eᵢ}`. **The flow is
  developed for a general `(R, ε)` and not for `k[ε]`** because of an instance diamond on the
  dual numbers (see Errors): every `Ideal.map`/`mapHom` idiom of G4b works over an abstract `R`
  and fails over `k[ε]`, and the dual numbers enter only in the last decoding step.
* **G5d, the good point (`NumberTheory/FunctionField/GeneralDivisor.lean`).** For every finite
  set `S` of places there are `g` distinct places `bᵢ ∉ S` with `ℓ(∑ [bᵢ]) = 1`
  (`exists_injective_riemannRochDim_sumPlaces_eq_one`), exactly the spike's statement. Built
  one place at a time from `ℓ(0) = 1`: with `ℓ(E) = 1` and `deg E = j < g`, if every admissible
  `p` had `ℓ(E + p) ≠ 1` — hence `L(E) ⊊ L(E + p)` — then `2g` of them would give
  `ℓ(E + ∑ pᵢ) ≥ 1 + 2g` (`riemannRochDim_add_sumPlaces_ge`: at each step the new function has
  its extra pole at the new place, where the previous divisor is still `E`, so the spaces grow
  strictly) against the sharp Riemann–Roch value `j + 2g + 1 - g ≤ 2g`. The `2g` places exist
  because a function field of one variable in characteristic zero has **infinitely many places**
  (`Place.instInfinite`, new: the zeros of `t - a`, `a ∈ k`, are pairwise distinct since a common
  zero of two of them would be a zero of a nonzero constant), and `Set.Infinite.natEmbedding`
  picks them off the finite set. No Weil differential, no canonical divisor, no index of
  speciality beyond what `riemannRochDim_eq_of_le_deg` already packages.

### What was built

New modules: `ToMathlib/RingTheory/KrullDimension/Maximal.lean` (`MvPolynomial.height_eq_of_isMaximal`,
`Ideal.height_eq_ringKrullDim_of_isMaximal`, `le_ringKrullDim_quotient_of_ltSeries`,
`Ideal.exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient`),
`ToMathlib/RingTheory/KrullDimension/Unramified.lean`
(`Algebra.FormallyUnramified.fractionRing_of_subsingleton_residueField_tensorProduct`,
`Algebra.IsAlgebraic.of_formallyUnramified`, `ringKrullDim_eq_of_formallyUnramified_fractionRing`,
`injective_algebraMap_of_subsingleton_residueField_tensorProduct_kaehler`),
`ToMathlib/RingTheory/Derivation/Flow.lean` (`Derivation.flowAlgHom`, `flow`, `flow_one_tmul`,
`flow_tmul`, `flow_eps_tmul`, `Algebra.TensorProduct.algHom_ext_of_one_tmul`, `flow_comp_flow`,
`flow_zero`, `flowEquiv`, `flowEquiv_symm`, `comap_flow`),
`ToMathlib/RingTheory/TensorProduct/DualNumber.lean` (the instances `IsScalarTower k k[ε] k[ε]`,
`SMulCommClass k k[ε] k[ε]`, `eps_mul_inl`, `tensorFst`, `tensorSnd`,
`one_tmul_add_eps_tmul_eq_zero_iff`, `one_tmul_add_eps_tmul_mem_map_includeRight_iff`),
`ToMathlib/NumberTheory/FunctionField/GeneralDivisor.lean` (`Place.instInfinite`, `deg_sumPlaces`,
`riemannRochDim_add_sumPlaces_ge`, `exists_injective_riemannRochDim_sumPlaces_eq_one`).
Extended: `TensorProduct/PointIdeal.lean` (sections `Flow` and `DualNumber`, above),
`NumberTheory/FunctionField/Divisor.lean` (`sumPlaces` moved down from `Incidence.lean` with
`sumPlaces_apply_of_notMem` and `sumPlaces_nonneg` — the lowest layer that has it, and
`Incidence.lean` works in one universe while the good point should not), `Incidence.lean` (the
definition removed). `ToMathlib.lean` lists the five modules; the library is at one hundred and
fifty modules, eight hundred and fifty-nine lemmas and one hundred and thirty-three
definitions, both counts recomputed mechanically.

### Statements checked for meaning, not only type

* G5b is stated at a **prime** `w`, not a maximal ideal: nothing in the chain uses maximality,
  and the closed-point form is the special case.
* G5a's Krull corollary keeps the number of generators **in the local ring**
  (`(I.map (algebraMap R (Localization.AtPrime m))).spanFinrank`), which is what a locally free
  universal divisor supplies; the global `spanFinrank` would be wrong for the local model.
* The σ-lemma is stated for a **product over a finset with repetitions allowed** and one
  derivation moving all the points, which is how G5e will use it (one translation derivation
  with the tangent values of `b₀`, `r₀`, and zero on `d₀`).
* The good point avoids an arbitrary **finite** set, since G5e must keep `B₀`, `R₀` and `D₀`
  disjoint and the chart `D₊(t)` must contain all of them.
* `Place.instInfinite` needs characteristic zero only for the separability the zero count
  needs; over a finite field the statement is still true (places of growing degree) but the
  proof is different, so the hypothesis is stated, not hidden.

### Errors and how they were resolved

* `Ideal.height_eq_ringKrullDim_of_isMaximal` does not mention `k`, so the section variable is
  not included: `include k in`; the same for the Kähler dominance theorem.
* `set A' := A ⧸ RingHom.ker f` as a *type* abbreviation: `(Ideal.kerLiftAlg f).toAlgebra` then
  fails to unify `?m ⧸ RingHom.ker ?m` with the let-bound `A'`. Write the quotient type out.
* `Algebra.trdeg_eq_of_isFractionRing A L` — the source ring `S` is implicit; name it `(S := L)`.
* `IsLocalization.AtPrime.under_maximalIdeal` takes the ring and the prime explicitly.
* `Ideal.Quotient.eq_zero_iff_mem` with `(I := J.map …)` given explicitly reports a missing
  `IsTwoSided` instance; used as an unapplied term inside `constructor`/`rintro` it elaborates.
* **The dual numbers are an instance diamond.** `Semiring k[ε]` is found as
  `TrivSqZeroExt.semiring`, while every commutative-ring-derived path gives
  `CommSemiring.toSemiring TrivSqZeroExt.commSemiring`; the two agree only after unfolding, so
  `IsScalarTower k k[ε] k[ε]` and `SMulCommClass k k[ε] k[ε]` are not found (now supplied as
  instances by `@IsScalarTower.right k k[ε] _ _ _`), `smul_add`/`smul_tmul'` do not fire on
  `c • (x ⊗ y)` in `k[ε] ⊗[k] O`, a type ascription `(f : k[ε] ⊗[k] O →+* k[ε] ⊗[k] O)` of an
  `AlgHom` is a type mismatch, and `Ideal.map_mul`/`Ideal.mapHom` (which want `CommSemiring`)
  fail to find `RingHomClass` for maps into `k[ε] ⊗[k] O` — although `Ideal.map`/`comap` (which
  want `Semiring`) work and statements mixing the two paths typecheck at default transparency.
  Resolution: develop the flow for an abstract `(R, ε)`, where G4b's idioms work verbatim, and
  touch `k[ε]` only in the decoding lemma, proved by `rw` with the generic lemma followed by
  `exact` of the dual-number membership criterion.
* `flow_one_tmul` from `liftEquiv`: `simpa` leaves `(liftEquiv f) (1 ⊗ a)` against `flow δ (1 ⊗ a)`
  (a `def`); `simp only … at h; exact h` unifies by delta. `flow_tmul_one` needs
  `algebraMap_apply` then `Algebra.algebraMap_self` before `AlgHom.commutes`. The `k[ε]`-action
  on `k[ε] ⊗ O` is avoided altogether by writing `c ⊗ a = (c ⊗ 1)(1 ⊗ a)` and using `map_mul`.
* `I.map f` for `I : Ideal` and an `AlgHom` `f` resolves to `Submodule.map`, a semilinear map
  expected: write `Ideal.map f I`.
* `Ideal.mem_map_of_mem` needs `Ideal.map` in a file that imports only
  `Mathlib.RingTheory.TensorProduct.Basic`: import `Mathlib.RingTheory.Ideal.Maps`.
* `Finset.induction_on` needs `DecidableEq ι`: `classical`; and the empty product is `1`, not
  `⊤` (`Ideal.one_eq_top`).
* In `GeneralDivisor.lean`: `exists_ord_pos_of_transcendental` needs `FiniteDimensional k⟮t - a⟯ F`
  (supplied by `FiniteDimensional.adjoin_of_transcendental`) and, through it, separability, which
  is why the infinitude instance carries `[CharZero k]` and drops `[Infinite k]`
  (`CharZero.infinite`, whose file `Mathlib/Algebra/CharZero/Infinite.lean` had to be imported).
  `sumPlaces` moved from `Incidence.lean` (one universe for `k, F`) into `Divisor.lean` (`Type*`),
  first landing inside `namespace Divisor` by mistake. `add_le_add_left h a` is `a + _ ≤ a + _`
  in Lean core and `add_le_add_right h a` is `_ + a ≤ _ + a` — the pitfall recorded twice
  already, bitten a third time, and this time the wrong one also cost a `whnf` timeout that
  cascaded (heartbeats are per declaration) into three spurious timeouts further down.
  `Set.Infinite.natEmbedding (s) (h)` takes the set explicitly first. A `rw [Int.toNat_of_nonneg]`
  needs `push_cast` first, the cast being outside the product. `rw [← hℓ']` under `Fin.cons` is
  "motive is not type correct" (the dependent `Fin (j+1)`); rewrite the divisor equation
  forward instead.

### Mathlib found (v4.34.0), none of it rebuilt

`exists_finite_inj_algHom_of_fg` (Noether normalization, finite form), the `Algebra.HasGoingDown`
instance for integral extensions of integrally closed domains
(`RingTheory/IntegralClosure/GoingDown.lean`), `UniqueFactorizationMonoid.instIsIntegrallyClosed`
with `MvPolynomial.uniqueFactorizationMonoid`, `Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown`
and `Ideal.height_le_height_add_of_liesOver` (Matsumura 13.B), `Polynomial.height_eq_height_add_one`,
`Polynomial.isMaximal_comap_C_of_isJacobsonRing`, `MvPolynomial.finSuccEquiv`, `isEmptyAlgEquiv`,
`RingEquiv.height_map`/`height_comap`, `Ideal.map_isMaximal_of_equiv`,
`IsIntegral.under_lt_under`, `isMaximal_under_of_isIntegral_of_isMaximal`, `Ideal.height_eq_zero_iff`,
`Ideal.height_bot`, `ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank` (global, for an ideal
in the Jacobson radical) and `height_le_ringKrullDim_quotient_add_spanFinrank`,
`IsLocalization.AtPrime.ringKrullDim_eq_height`, `IsLocalRing.maximalIdeal_height_eq_ringKrullDim`,
`IsLocalRing.ringJacobson_eq_maximalIdeal`, `Ideal.exists_ltSeries_length_eq_height`,
`LTSeries.map`/`LTSeries.mk`, `Order.LTSeries.length_le_krullDim`,
`PrimeSpectrum.localization_comap_injective`, `RingHom.strictMono_comap_of_surjective`,
`Ideal.exists_minimalPrimes_le`, `IsLocalRing.of_surjective'`, `Module.mem_support_mono`,
`Module.notMem_support_iff`, `Module.mem_support_iff_nontrivial_residueField_tensorProduct`,
`KaehlerDifferential.isLocalizedModule_map` (an instance), `IsLocalizedModule.iso`,
`Ideal.primeCompl_bot`, `Ideal.isPrime_bot`, `Algebra.FormallyUnramified` as a one-field class,
`of_restrictScalars`, `finite_of_free`, `Algebra.EssFiniteType.comp`/`of_comp`,
`IsLocalization.isAlgebraic`, `Algebra.IsAlgebraic.trans`, `IsFractionRing.lift`,
`Ideal.kerLiftAlg` with `kerLiftAlg_injective`, `Ideal.Quotient.algebraMap_eq`,
`ringKrullDim_eq_bot_iff_subsingleton`, `ringKrullDim_lt_top`, `ENat.ne_top_iff_exists`;
`TrivSqZeroExt.fstHom`/`sndHom`/`inl_mul_inr`/`algebraMap_eq_inl`, `DualNumber.eps_mul_eps`,
`commute_eps_left`, `Algebra.TensorProduct.tensorQuotientEquiv` with `_symm_apply_tmul`,
`AlgHom.ofLinearMap`, `AlgHom.liftEquiv` with `liftEquiv_tmul`/`liftEquiv_symm_apply`,
`Algebra.TensorProduct.algebraMap_apply`/`algebraMap_apply'`, `AlgEquiv.ofAlgHom`,
`Ideal.map_top`, `Ideal.one_eq_top`; `Fin.cons_injective_iff`, `Fin.sum_univ_castSucc`,
`Set.Infinite.natEmbedding`, `Set.Finite.infinite_compl`, `Submodule.finrank_lt_finrank_of_lt`,
`SetLike.exists_of_lt`, `Finset.single_le_sum`, `Finsupp.single_nonneg`,
`FiniteDimensional.adjoin_of_transcendental` (this library's), `CharZero.infinite`.
**Missing** (now in `ToMathlib/`): full height of maximal ideals of a finitely generated domain,
Krull's bound in the form "a component through a point has dimension at least
`dim R - c`", dominance from a vanishing cotangent space, the first-order flow of a
derivation, the scalar-tower instances of the dual numbers and `k[ε] ⊗ M = M ⊕ εM`, and
infinitely many places of a function field. Not found: `IsAlgebraic.add` by that name (used
`isAlgebraic_iff_isIntegral` and `IsIntegral.add`); `Ideal.bot_prime` is `Ideal.isPrime_bot`;
`IsLocalRing.maximalIdeal.ne_top` is `(maximalIdeal.isMaximal R).ne_top`;
`Ideal.Quotient.nontrivial` is `nontrivial_iff`.

### Verification

`lake build` (all default targets, after `ToMathlib.lean` gained the five modules): "Build
completed successfully (4432 jobs)", the only warning `HeltonVinnikov/Hanselka.lean:107:8:
declaration uses sorry` (two long-line warnings in `GeneralDivisor.lean` were fixed and the
module rebuilt clean). `#print axioms` on the twenty headline declarations of the five modules
and the new section of `PointIdeal.lean` (scratch `axioms5.lean`): all
`[propext, Classical.choice, Quot.sound]` (`DualNumber.one_tmul_add_eps_tmul_eq_zero_iff` needs
only `[propext, Quot.sound]`). `grep sorry` over `ToMathlib/` finds nothing.
`FiniteFree.exists_symm_pencil` is untouched. The book builds with all four guards passing
(`make5.log`: check-listings, check-glyphs, check-overflow, check-hbox), and the eight changed
pages (35, 207, 224–227, 230, 235; the five new Appendix A.1.3 rows and the three extended ones
among them) were rendered at 400 dpi and read; the two extended rows whose text the renders did
not cover were confirmed in `pypdf`'s text layer (pages 225 and 229). Nothing committed.

### Bookkeeping

`ToMathlib.lean`, `.claude/helton-vinnikov.md` (new "G5, first half" section),
`.claude/mathlib-pitfalls.md` (this follow-up's paragraph), `.claude/library-rules.md` (census,
directory census, module descriptions), `README.md`, the book (chapter 15 narrative, chapter 2
and Appendix A censuses, Appendix A.1.3 rows), the plan file and the memory.

**Next: G5e** — the local model `O^{⊗N} ⊗ k[a, a']` with its incidence ideal cut by `2m`
equations near the good point, the derivation with prescribed tangent values (surjectivity of
`Der(O, O) → ⊕ Der(O, κ(xᵢ))` from the projectivity of `Ω`), `k[ε]`-points of the model as
derivations, and the rigidity computation; then G6.

## Twenty-first follow-up prompt — G5e: the local model, the rigidity, and the dominance of the incidence

**Prompt.** "Please continue to work on G5e, the next step. Please take special care of the
correctness of definitions and theorems along with code quality as the codebase is getting
large."

**Verdict: G5e is done, and with it the whole of G5.** `FunctionField.exists_isIncidence` says
that for `A = nB₀ + R₀` (with `B₀`, `R₀` disjoint sums of `g` distinct places of `ℓ = 1`, `n ≥ 2`)
and **every** `ng`-tuple `d` of places there are `b, r` with `nB + R ∼ A ∼ R + D`, whence
`D ∼ nB`: the projection of the incidence reaches every closed point of `X^{ng}`. Ten new
`ToMathlib/` modules (2 086 lines) and thirteen extended ones, all unconditional. What is left for
G6 is bookkeeping mathematics: the existence of `b₀, r₀` (G5d, twice, avoiding each other), the
cases `n = 1`, `g = 0` and the reduction from an arbitrary class of degree zero to a class of
degree `ng`, and the discharge of `HeltonVinnikov.isPicZeroDivisible`. Per the standing rule the
session stops here and reports; `lake build` is green with the documented `sorry` as the only
warning.

### Design

The design of the spike (S) and of the twentieth follow-up was followed, with three changes made
on the way, each recorded because it fixes the shape of G6's consumer.

* **The local model lives over a two-step localization of the chart ring, and the dominance
  theorem is stated over an abstract neighbourhood.** The universal divisors
  `(S ⊗ O) ⧸ ∏ pointIdeal(xᵢ)^{eᵢ}` of the chart `D₊(t)^{g+g+ng}`, `S = O^{⊗(g+g+ng)}`, are finite
  projective (G4a) but not free; they become free after inverting one element not vanishing at
  the good point, for each of the two divisors (`RingTheory/Localization/Free.lean`, from
  Mathlib's `Module.FinitePresentation.exists_free_localizedModule_powers` and the rank at a
  stalk). The abstract theorem `exists_mem_minimalPrimes_incidenceIdeal_and_comap_eq_bot` takes
  the neighbourhood as **data**: a finitely generated domain `S'` of the right dimension, the
  coordinate points `x'ᵢ : O → S'`, the `k`-point `w'` of the good point, the map `ρ'` of the
  `d`-coordinates, two bases of the universal divisors, two functionals normalising the sections
  `1` and `f₀`, and one hypothesis `hext` saying that maps `S' → k[ε]` are determined by their
  restrictions to the `x'ᵢ` (true for the two-step localization by `Localization.Away.algHom_ext`
  twice and `CommAlgCat.tensorPow_algHom_ext`). That keeps the 150-line dominance argument free
  of any localization plumbing, and the plumbing (`chartPowLeft_bot_mem_image_closure_tuplePoints`)
  free of any Kähler differentials.
* **No irreducibility of `X^{ng}` is needed.** G4b had left it for G5/G6. Instead the chart is
  chosen **after** the target tuple `d`: `exists_forall_ord_eq_neg` gives a section `t` of `A`
  vanishing at none of the places of `b₀, r₀, d₀` **and** `d`, so the closed point of `d` lies in
  the chart `D₊(t)^{ng}`, whose every point lies in the closure of its generic point
  (`mem_closure_chartPowLeft_bot`, the chart being the spectrum of a domain), and the generic
  point lies in the closed set `pr(closure (incidence))` by the dominance at the good point. So
  the closed point of `d` lies in that closed set, and G4b's
  `exists_mem_tuplePoints_of_mem_image_closure` produces `(b, r)`.
* **The cotangent input of the dominance criterion is phrased as first-order points, not
  derivations.** `subsingleton_residueField_tensorProduct_kaehler_of_forall_algHom_eq`
  (`RingTheory/Kaehler/DualNumber.lean`): `κ(z) ⊗ Ω[B⁄A] = 0` at a `k`-point `z` as soon as every
  `ζ : B →ₐ[k] k[ε]` over `z` that is constant on `A` is the constant point. It goes through the
  correspondence between first-order points at `z` and `k`-derivations of `B` into `B ⧸ ker z`
  (`pointOfDerivation`, `derivationOfPoint`), and the vanishing of the tensor product from the
  vanishing of all linear maps `Ω → κ` (`Module.subsingleton_tensorProduct_of_forall_linearMap_eq_zero`,
  `Module.forall_dual_apply_eq_zero_iff`). The rigidity of the local model is then a statement
  about `k[ε]`-points of a polynomial ring, `MvPolynomial.algHom_ext'` plus `hext`.

The chain of the milestone, module by module (all `ToMathlib/`):

1. `RingTheory/Derivation/Basic.lean` — `Derivation.mem_pow_of_mem_pow_succ`: `δ(I^{e+1}) ⊆ I^e`.
2. `RingTheory/DedekindDomain/Ideal/Lemmas.lean` (extended) — `span {π} ⊔ P² = P` for
   `π ∈ P ∖ P²`, and `P^e ≤ (π^e) ⊔ P^{e+1}`: the local expansion `y ≡ a π^e mod P^{e+1}`.
3. `NumberTheory/FunctionField/Rigidity.lean` — **the local lemma** `le_ord_and_iff_of_le_ord`:
   at a `k`-point `x` with uniformizer `π`, if `y` has order `e ≥ 1` and `z y + δ y` vanishes to
   order `e`, then `z` has at most a simple pole and is regular iff `x(δ π) = 0` — because
   `δ y ≡ e a π^{e-1} δπ mod 𝔪^e`, so **the pole order `e` comes out as the factor `e`**, which is
   G0a's observation made precise; and **`rigidity`**: with `1 + εη` vanishing on `nB + R` and
   `f₀ + εη'` on `R + D₀` along a derivation `δ` of the chart ring that is zero on `d₀`, the
   tangent vectors at `b₀` and `r₀` vanish and `η`, `η'/f₀` are constants — `η'` regular on `D₀`
   forces `η'/f₀ ∈ L(R₀) = k`, then the tangent vectors at `r₀` vanish, then `η` has simple poles
   at most on `B₀`, so `η ∈ L(B₀) = k` and the tangent vectors at `b₀` vanish, using `n ≠ 0`.
   The hypotheses are stated in `poleSpace` form (`z ∈ p.poleSpace (-e)`) because
   `ord 0 = 0` makes the order form false for `z = 0`.
4. `RingTheory/Kaehler/DualNumber.lean` — first-order points as derivations, derivations with
   prescribed tangent values at finitely many points from the projectivity of `Ω`
   (`Derivation.exists_compDer_eq`, `exists_derivation_forall_eq_inl_add_inr_of_forall_eq`, gluing
   local ones with a function that is `1` at one point and `0` at the others), and the cotangent
   criterion above.
5. `Algebra/Module/SpanRank.lean` — `spanFinrank (span (range c)) ≤ n` and the bound for a sup.
6. `RingTheory/Localization/Away/Basic.lean` — finite type, domain, `algHom_ext`, and
   `algHomOfNeZero`: a `k`-point not killing `f` extends to `S[1/f]`.
   `RingTheory/KrullDimension/TranscendenceDegree.lean` gained `ringKrullDim_localizationAway`
   (`dim S[1/f] = dim S` for a domain of finite type, `f ≠ 0`, through the transcendence degree of
   the common fraction field).
7. `RingTheory/Localization/Free.lean` — a finite projective module is free of rank
   `rankAtStalk M p` on a basic open `D(f) ∋ p`, in tensor form; `DedekindDomain/PointIdeal.lean`
   gained its instance for the universal divisor, `exists_notMem_and_nonempty_basis_localizationAway`.
8. `RingTheory/TensorProduct/UniversalSection.lean` — **the local model**: `polyPoint`,
   `universalSection = ∑ Xⱼ ⊗ βⱼ`, `universalBasis`, `sectionIdeal` (the coordinates of the
   evaluation on the universal divisor, `≤ m` generators), `chartIdeal` (`λ(u) = 1`, one
   generator), their points over any `k`-algebra `T` (`sectionIdeal_le_ker_iff`: the section at
   `ζ` lies in the universal divisor at `ζ`), the `k`-point and `k[ε]`-point decodings, the
   `incidenceIdeal` of two conditions with `≤ m₁ + m₂ + 2` generators, and Krull's bound for it.
9. `Algebra/Category/CommAlgCat/TensorPow.lean` (extended) — `tensorPowAlgHom` (a tuple of
   `k`-points of `O` is a `k`-point of `O^{⊗n}`), `tensorPow_algHom_ext`, `tensorPowProjAlgHom`
   (the algebra map of an index map) with its coordinate law; `FunctionField/CurvePower.lean`
   gained `chartPow_tensorPowProjMap` (the charts commute with the projections) and the
   extracted `mem_range_chartPow_of_forall_ord`.
10. `NumberTheory/FunctionField/LocalModel.lean` — **`local_model_rigidity`**: a `k[ε]`-point of
    the incidence ideal over the good point that is constant on the `d₀`-coordinates is
    constant — the σ-lemma turns the two conditions into `rigidity`'s hypotheses along the
    derivation of item 4 with the point's tangent values, and the normalisations `λ₁(u) = 1`,
    `λ₂(u') = 1` kill the constants `η`, `η'`.
11. `NumberTheory/FunctionField/Dominance.lean` — the `k`-points of the local model are on the
    incidence; the transport lemmas (the zero locus of an ideal over the chart goes into the
    closure of the incidence, the projection of a chart point, every chart point specialises
    from the generic point); **the dominance theorem** over an abstract neighbourhood; its
    instantiation on the two-step localization; and **`exists_isIncidence`**.
    `FunctionField/Incidence.lean` gained `pointPlaces_injective`, the closedness of the point of a
    `k`-point of a chart, `sum_incidenceMult₁/₂`, the `k`-point `pointAt` of a place in a chart and
    the order form `mem_prod_pow_ker_iff_ord` of membership in a product of powers of maximal
    ideals; `GeneralDivisor.lean` gained `exists_good_section` (`f₀`, its orders, and `d₀` from
    `exists_sumPlaces_eq`); `Divisor.lean` the value of `sumPlaces` at its own places;
    `RiemannRoch.lean` "`ℓ(D) = 1`, `D ≥ 0` ⟹ `L(D) = k`"; `Place.lean` the residue field of a
    place over an algebraically closed field (`residueEquiv`) and the ultrametric equality
    `ord_add_eq_of_lt`; `LinearAlgebra/Dual/Lemmas.lean` (new) `Module.exists_dual_apply_eq_one`.

### Statements checked for meaning, not only type

* `rigidity`'s conclusion was checked against G0a by hand at `g = 1`, `n = 2`: `η ∈ L(B₀)` with
  `ℓ(B₀) = 1` is `η` constant, and the local lemma at `b₀` with `e = n` says `-1 ≤ ord η` and
  `0 ≤ ord η ↔ x(δπ) = 0` — the factor `n` appears in `n a π^{n-1} δπ`, and `n ≠ 0` is used exactly
  once, in `forall_apply_eq_zero_of_apply_eq_zero`.
* The dimension bookkeeping of the abstract theorem: `dim S' = 2g + ng`, `#variables =
  2 ℓ(A) = 2(ng + 1)`, `m₁ = ng + g`, `m₂ = g + ng`, so the component has dimension at least
  `2g + ng + 2ng + 2 - (2ng + 2g + 2) = ng = dim O^{⊗ng}`; `hℓA` is `riemannRochDim_eq_of_le_deg`
  at `deg A = ng + g ≥ 2g - 1`, which needs only `n ≥ 1`. The statement carries `2 ≤ n` because
  `hf₀` at `n = 1` would still be fine but G6 has no use for `n = 1` here (it is trivial there).
* `exists_isIncidence` needs `hA : 2g + 1 ≤ deg A`, which for `A = nB₀ + R₀` is `ng + g ≥ 2g + 1`,
  i.e. `(n-1)g ≥ 1`: **`g = 0` is excluded**, and G6 must treat it separately (every class of
  degree zero is principal by Riemann–Roch in genus zero).
* `mem_prod_pow_ker_iff_ord` restates G4b's membership criterion as a divisor inequality
  `∑ eᵢ [zᵢ] ≤ div b` on the places of the chart, for a nonzero `b`; the earlier
  `sectionToRegularAway_mem_prod_pow_ker_iff` is now proved through it.

### Errors and how they were resolved (all in `.claude/mathlib-pitfalls.md`)

* Three whole-theorem `whnf` timeouts at the default budget in the two assembly theorems, each
  cured by removing a `set`: **`set` of a type or of a term occurring in the types of existing
  hypotheses (`set A₀ := chartPowRing t (n*g)`, `set R' := MvPolynomial … S'`, `set w₀ :=
  Fin.append …`) produces shadowed copies of those hypotheses** (`ρ'✝`, `hw₀✝`), after which
  rewrites fail with "did not find" and elaboration diverges. Write the type out, or — the
  solution kept — declare a `local notation "ModelRing[" S' "]" => MvPolynomial (…) S'` before
  the theorem: a local notation may mention section variables. The instantiation theorem still
  needs `maxHeartbeats 800000`.
* A combining macron in an identifier (`z̄₀`) is an "expected token" parse error.
* `rw [← pointAway_comp w hwf₁]` is "motive is not type correct" because the proof `hwf₁ : w f₁ ≠ 0`
  depends on the rewritten `w`; compose forward instead:
  `(AlgHom.comp_assoc _ _ _).symm.trans (by rw [pointAway_comp w hwf₁, hwx i])`.
* Transporting a basis along `hx₂ : x₂ = fun i ↦ …` with `hx₂ ▸` fails ("neither side of the
  equality is mentioned"); make `x₁`, `x₂` `let`-bound instead of `obtain`ed, so that the two
  spellings of the universal divisor are defeq and the application typechecks.
* `IsLocalization.liftAlgHom (fun y ↦ by …)` is "tactic execution is stuck, goal contains
  metavariables": bind the unit hypothesis to a typed `have hunit : ∀ y : powers f, IsUnit (w y)`
  first. `Ideal.comap_map_of_surjective _ hf.2` with `hf := (lid k O).bijective` (an `AlgEquiv`
  coercion) assigns the wrong map; `set f : … →+* … := …` and prove `hf` about `f`.
* `congr 2` on `e a l = e z l` for an `Equiv` `e` does nothing; use
  `congrFun (congrArg e (Subtype.ext h)) l`. `Fin.append_castAdd_natAdd (f := …)` twice
  reassembles `Fin.append (Fin.append b r) d` from a tuple, which replaces a `Fin.addCases` case
  split whose goals `simp only [Fin.append_left]` could not see.
* `Ideal.eq_bot_iff` does not exist (`Submodule.eq_bot_iff`); `isChartwiseClosed_incidenceLocus`
  takes `hA` first, `A` being implicit; `CommAlgCat.tensorPow_algHom_ext` takes `O` explicitly
  before `n`, so pass `(O := …)` when `n` is `_`.
* Reading a dimension out of `WithBot ℕ∞`: `ringKrullDim_eq_bot_iff_subsingleton`,
  `WithBot.ne_bot_iff_exists`, `ringKrullDim_lt_top`, `ENat.ne_top_iff_exists` produce a natural,
  then `Nat.card_sum`, `Nat.card_eq_fintype_card`, `norm_cast` and `lia`.
* From the first half of the session (before the context was compacted, kept from its notes):
  `Module.forall_dual_apply_eq_zero_iff` needs `Mathlib.LinearAlgebra.Dual.Lemmas` imported;
  `(RingHom.ker z).IsPrime` is not an instance; `ext` on maps into `k[ε]` opens two goals
  (`AlgHom.ext fun a ↦ TrivSqZeroExt.ext ?_ ?_`); `Module.finBasisOfFinrankEq` wants
  `StrongRankCondition`, i.e. a nontrivial ring (`Localization.Away.isDomain_of_ne_zero`);
  `(I : Ideal R).FG` elaborates to `Ideal.FG`, state `Submodule.FG I` to use `.sup`; a `def`
  whose arguments do not determine `S` needs `variable (S) in`; `Cardinal.mk_range_le` has a
  universe mismatch, count with `Finset.univ.image c` and `Finset.card_image_le`;
  `tensorPowLift` needs `open CartesianMonoidalCategory`; two docstrings in a row are a parse
  error; `simp` turns `Fin.natAdd` into `addNat` and `Fin.append_right` stops firing;
  `Subtype.val_injective h` with `h : ↑a = 0` fails (`(Subtype.ext h : a = 0)`);
  `Ideal.Quotient.mkₐ` into a `ResidueField` mismatches at implicit transparency (`change …
  IsLocalRing.residue …`); `push_cast` does not move a cast through `(e : O)` coerced to `F`
  (`map_natCast (algebraMap _ F) e`).

### Mathlib: searched for, found and missing

Found and used, none rebuilt: `Module.forall_dual_apply_eq_zero_iff`, `IsLocalization.liftAlgHom`
and `IsLocalization.Away.liftAlgHom`, `Module.projective_lifting_property`,
`KaehlerDifferential.linearMapEquivDerivation`, `Derivation.compDer`,
`Module.FinitePresentation.exists_free_localizedModule_powers` with `Module.rankAtStalk`,
`Module.finBasisOfFinrankEq`, `Submodule.spanRank_sup_le_sum_spanRank`,
`Submodule.spanFinrank_span_le_ncard_of_finite`, `MvPolynomial.aevalTower` with `aevalTower_X`
and `aevalTower_toAlgHom`, `MvPolynomial.algHom_ext'`, `Ideal.Quotient.liftₐ`,
`Ideal.Quotient.mkₐ_surjective`, `Ideal.exists_mem_pow_notMem_pow_succ`,
`PrimeSpectrum.closure_singleton`, `JacobsonSpace.closure_inter_closedPoints_eq_closure`,
`isJacobsonRing_of_finiteType`, `preimage_closedPoints_subset`,
`image_closure_subset_closure_image`, `IsClosed.closure_subset_iff`,
`Fin.append_castAdd_natAdd`, `Nat.card_sum`, `WithBot.ne_bot_iff_exists`,
`ENat.ne_top_iff_exists`, `TrivSqZeroExt.fstHom`/`inl_fst_add_inr_snd_eq`/`snd_sum`,
`Algebra.trdeg_eq_of_isLocalization`, `IsLocalization.finiteType_of_monoid_fg`,
`IsLocalization.isDomain_localization`, `IsLocalization.ringHom_ext`. Missing (now in
`ToMathlib/`): a functional taking the value one on a nonzero vector; the extension of a point
not killing `f` to `S[1/f]`; freeness of a finite projective module on a basic open in tensor
form; `spanFinrank` of a span of `n` elements; `dim S[1/f] = dim S`; first-order points as
derivations into the residue field and derivations with prescribed tangent values; "a derivation
lowers the power of an ideal"; the cotangent line `span {π} ⊔ P² = P` in a Dedekind domain; the
ultrametric *equality* for orders; the residue field of a place over an algebraically closed
field; and everything from the local model on.

### Verification

`lake build` (all default targets, after `ToMathlib.lean` gained the ten modules): "Build
completed successfully (4442 jobs)", the only warning `HeltonVinnikov/Hanselka.lean:107:8:
declaration uses sorry`. `#print axioms` on thirty-two declarations — the seven headline ones
of `Dominance.lean`, `local_model_rigidity`, `rigidity`, `le_ord_and_iff_of_le_ord`,
`exists_good_section`, the dimension count and the cotangent criterion among them — gives
`[propext, Classical.choice, Quot.sound]` for every one (scratch `AX.lean`). `grep -w sorry`
over the five libraries finds the one documented `sorry`. `FiniteFree.exists_symm_pencil` is
untouched. The book builds with all four guards passing (`make21.log`: check-listings,
check-glyphs, check-overflow, check-hbox), and the seven changed pages — 27–28 (the chapter-2
census), 200–201 (the chapter-15 narrative), 224–225 (the ten new Appendix A.1.3 rows and the
two extended ones) and 230 (the Appendix A.2.1 census) — were rendered at 400 dpi and read.
Nothing committed.

### Bookkeeping

`ToMathlib.lean` (ten modules), `.claude/helton-vinnikov.md` (the "G5, first half" section's last
bullet replaced by a "G5e — done" section), `.claude/mathlib-pitfalls.md` (this follow-up's
paragraph), `.claude/library-rules.md` (census 160 / 939 / 147, the directory census, the
sixteenth step), `README.md`, the book (chapter 15 narrative, chapter 2 and Appendix A censuses,
Appendix A.1.3 rows), the plan file and the memory.

**Next: G6** — `b₀`, `r₀` from `exists_injective_riemannRochDim_sumPlaces_eq_one` (the second
avoiding the first), `exists_isIncidence` at `n ≥ 2`, `g ≥ 1`, the reduction of an arbitrary class
of degree zero to one of degree `ng` (add `n` times a place of degree one, then subtract), the
cases `n = 1` and `g = 0`, `FunctionField.isPicZeroDivisible`, and the discharge of
`HeltonVinnikov.isPicZeroDivisible` — after which the `sorry` count is zero and G7's bookkeeping
(the comparator config, README's axiom table, the book's assumption boxes) follows.

### Code review of the G5e diff (`/code-review xhigh --fix`)

The user ran the code review at `xhigh` with `--fix` on the working tree. Thirteen findings;
eleven fixed, two skipped. **No finding was against a statement or a proof**: the build had
been clean, `#print axioms` unchanged, and the comparator libraries still build. What it found
was in docstrings, the `.claude/` notes, the book and two pieces of duplication.

Fixed:

- **`.claude/mathlib-pitfalls.md` had the `add_le_add` pair backwards** in this follow-up's
  paragraph (`add_le_add_left h a : a + _ ≤ a + _` is wrong; Mathlib's root lemma is
  `_ + a ≤ _ + a`), contradicting the two earlier notes and `GeneralDivisor.lean:90`. Corrected,
  with the remark that Lean core's `Nat`/`Int` versions go the other way. The same file's advice
  to "import `Mathlib` too when name-checking" (which fails at this pin) was replaced.
- **`RingTheory/Localization/Free.lean` had an impossible destination**: its lemma uses
  `Module.rankAtStalk` from Mathlib's `Spectrum/Prime/FreeLocus.lean`, which imports
  `Localization/Free.lean`, so the merge would have made a cycle, and three of the imports its
  docstring charged for were already reachable. **Moved to
  `ToMathlib/RingTheory/Spectrum/Prime/FreeLocus.lean`**, merge cost zero; `ToMathlib.lean`, the
  import in `DedekindDomain/PointIdeal.lean`, Appendix A.1.3, the chapter-2 census and the
  directory census of `.claude/library-rules.md` follow. The paragraph "G5e" above still names
  the old path, as it was at the time.
- **`Algebra.TensorProduct.algHom_ext_of_one_tmul` (`Derivation/Flow.lean`) was Mathlib's
  `Algebra.TensorProduct.ext_ring`**, with the same proof. Deleted; its three uses are `ext` or
  `ext_ring`. The declaration list of the G5 first-half paragraph above still names it.
- **`sumPlaces_cons`** added to `Divisor.lean` and used for the two identical `hcons` proofs of
  `GeneralDivisor.lean`. With one lemma removed and one added the census stays 160 / 939 / 147.
- Appendix A.2.1's prose said one hundred and forty-two modules against its own table's 160; the
  chapter-2 census now names six modules it had left out; `.claude/library-rules.md`'s count of
  non-`def` declarations was stale and wrong (now 2 `structure`s, 1 `class`, 5 `abbrev`s, with a
  warning that `^structure`/`^class` also hit docstring lines); the `Picard.lean` docstring
  claimed `Place.degree_eq_one` (it is in `Place.lean`) and a surjectivity of `Pic.deg` that is
  proved nowhere; `KrullDimension/Integral.lean`'s docstring narrated the deleted
  `Ring.KrullDimLE.one_of_isIntegral`.
- **`.claude/helton-vinnikov.md`'s G6 list** asked for `f₀`, `d₀`, which `exists_isIncidence`
  already obtains, and omitted a real step: from `CurvePower.lean` on, the geometry takes
  `k F : Type u` in **one** universe (the schemes must share one), while `isPicZeroDivisible`
  quantifies over two independent `Type*`, so G6 has to transport the statement. Checked
  against the sources after the review: `CurvePower.lean`, `Incidence.lean` and
  `Dominance.lean` all declare `{k F : Type u}`; `Picard.lean`, `Proj.lean` and the `sorry`
  use `Type*`.

Skipped: moving the general `DualNumber` facts (`IsScalarTower k k[ε] k[ε]`, `SMulCommClass`,
`eps_mul_inl`, and `Module.subsingleton_tensorProduct_of_forall_linearMap_eq_zero` from
`Kaehler/DualNumber.lean`) to a new `ToMathlib/Algebra/DualNumber.lean`, which the mirroring
rule asks for but which touches every census; and the global instance
`finiteDimensional_riemannRochSpace_zero`, a special case of
`finiteDimensional_riemannRochSpace`.

Verification after the fixes: `lake build` "Build completed successfully (4442 jobs)", the only
warning `HeltonVinnikov/Hanselka.lean:107:8`; `grep -w sorry` finds the one documented term;
the book builds with all four guards (re-run after the review, not taken from it), and the
four pages the review changed — 27–28 (the chapter-2 census, with the six modules added),
225 (the `Spectrum/Prime/FreeLocus.lean` row of Appendix A.1.3) and 228 (A.2.1, now "one hundred
and sixty") — were rendered at 400 dpi and read. Nothing committed.

### The two items the review skipped (`Algebra/DualNumber.lean`, the `L(0)` instance)

Prompt: do the two skipped items — move the general dual-number facts to a new
`ToMathlib/Algebra/DualNumber.lean`, and demote `finiteDimensional_riemannRochSpace_zero`.

- **`ToMathlib/Algebra/DualNumber.lean` (new; the census is now 161 / 940 / 147).** Mathlib has
  `Mathlib/Algebra/DualNumber.lean` (the definition, `eps`, `lift`) and
  `Mathlib/RingTheory/DualNumber.lean` (local ring, PID, nilpotents), and neither has the two
  scalar-tower instances or `ε · inl c = inr c`, so the three declarations
  (`DualNumber.instIsScalarTower`, `instSMulCommClass`, `eps_mul_inl`) moved out of
  `RingTheory/TensorProduct/DualNumber.lean` into the new module, destined for
  `Mathlib/Algebra/DualNumber.lean` at no import cost (`IsScalarTower.right` and
  `Algebra.to_smulCommClass` are reached through `Algebra/TrivSqZeroExt.lean`). The tensor
  module imports it and keeps `tensorFst`/`tensorSnd` and the two membership lemmas; its
  docstring now names the new module.
- **The "one lemma in `Kaehler/DualNumber.lean`" was not a dual-number fact and did not go
  there.** The review had listed `Module.subsingleton_tensorProduct_of_forall_linearMap_eq_zero`
  for the same destination; it mentions no dual numbers at all — it is "over a field `κ`,
  `κ ⊗[B] M = 0` as soon as every `B`-linear map `M → κ` vanishes", a consequence of
  `Module.forall_dual_apply_eq_zero_iff` exactly like `Module.exists_dual_apply_eq_one`. It is
  now beside that lemma in `ToMathlib/LinearAlgebra/Dual/Lemmas.lean` (Mathlib's
  `LinearAlgebra/Dual/Lemmas.lean` reaches `RingTheory/TensorProduct/Maps.lean`, so the merge
  still costs no import). Its proof no longer goes through `Module.span_range_one_tmul_eq_top`
  of `Spectrum/Prime/Semicontinuity.lean` — the vanishing of `φ` on every vector is a two-case
  induction on the tensor, since `c ⊗ m = c • (1 ⊗ m)` — so `Kaehler/DualNumber.lean` dropped
  its `Semicontinuity` import (its only use was that lemma) and imports
  `ToMathlib.LinearAlgebra.Dual.Lemmas` instead. Two attempts at that induction failed before
  the third built: `induction x` with `hx : x ≠ 0` and `hφ : φ x ≠ 0` in context generalises
  both into the motive, so the `add` case's hypotheses become `φ x ≠ 0 → φ x = 0` and the goal
  `φ x ≠ 0` — state `∀ z, φ z = 0` as its own `have` and apply it.
- **`finiteDimensional_riemannRochSpace_zero` is a `theorem` now**, with a docstring saying why:
  it is the base case of the induction behind the instance `finiteDimensional_riemannRochSpace`,
  which covers it, so as a second global instance it only gave instance search two routes to the
  same goal. The general instance's proof summons it with one `have`; nothing else in the
  library used it by name (`helton-vinnikov.md:716` and the book name only the general one).
- Bookkeeping: `ToMathlib.lean` (the new import), `.claude/library-rules.md` (census 161 / 940 /
  147 — the lemma count rose by one because the demoted instance now starts with `theorem` —,
  the fifteenth-step list, the directory census entries for `Algebra/DualNumber.lean`,
  `TensorProduct/DualNumber.lean` and `LinearAlgebra/Dual/`), `.claude/mathlib-pitfalls.md` and
  `.claude/helton-vinnikov.md` (where the instances now live), `README.md` (161 modules), and
  the book — a new row of Appendix A.1.3 before the `TensorProduct/DualNumber.lean` row, whose
  text lost the instances, the `Dual/Lemmas.lean` row, the chapter-2 census sentence for the
  fifteenth step and its closing count, and A.2.1's two counts.
- Verification: `lake build` "Build completed successfully (4443 jobs)" — one more job than
  before, the new module — with the only warning `HeltonVinnikov/Hanselka.lean:107:8`; `#print
  axioms` on the three moved declarations, the moved lemma and both `L(D)` finiteness statements
  gives `[propext, Classical.choice, Quot.sound]` (the instances and `eps_mul_inl` only
  `[propext, Quot.sound]`); `grep -w sorry` finds the one documented term; the census was
  recomputed mechanically. The book builds with all four guards, and the five pages that changed
  — 28 (the chapter-2 census, PDF page 36), 221 (the new `Algebra/DualNumber.lean` row and the
  shortened `TensorProduct/DualNumber.lean` row of Appendix A.1.3, PDF page 229), 225 (the
  `Dual/Lemmas.lean` row, PDF page 233) and 228–230 (A.2.1's two counts, PDF pages 236 and 238)
  — were rendered at 400 dpi and read. Nothing committed.

## Follow-up prompt (twenty-second): G6 — the divisibility of the Jacobian, and the `sorry` is gone

**Prompt.** "Please continue to work on G6, the next step. Please take special care of the
correctness of definitions and theorems along with code quality as the codebase is getting
large."

**Outcome.** `FunctionField.isPicZeroDivisible (k F : Type*)` is a theorem in the new
`ToMathlib/NumberTheory/FunctionField/Divisible.lean`, `HeltonVinnikov.isPicZeroDivisible` is
deleted, `classGroup_exists_pow_eq` applies the `ToMathlib` theorem, and **the package has no
`sorry`**: `lake build` is "Build completed successfully (4445 jobs)" with **no warning**, and
`#print axioms FiniteFree.exists_symm_pencil` — paper eq. (9), the last declaration that reached
`sorryAx` — is `[propext, Classical.choice, Quot.sound]`, like `exists_represents_and_eigenbasis`,
`heltonVinnikov`, `hanselka`, `classGroupDivisible` and every new declaration. Two new modules,
five extended ones, about 330 lines. Census 163 / 957 / 151.

### Design

- **The count at the level of divisor classes** (`exists_nsmul_mk_sumPlaces_eq`, `k F : Type u`):
  for `n ≥ 2`, `g ≥ 1` and an effective `D` of degree `ng`, `b₀` and `r₀` come from
  `exists_injective_riemannRochDim_sumPlaces_eq_one` twice, the second call avoiding
  `Set.range b₀`; `A := nB₀ + R₀` has degree `ng + g ≥ 2g + 1` (`nlinarith` from `n ≥ 2`,
  `g ≥ 1`); `D = sumPlaces d` by `exists_sumPlaces_eq`; and `exists_isIncidence` returns `b, r`
  with `[nB + R] = [A] = [R + D]`, so `n • [B] = [D]` after cancelling `[R]`
  (`add_right_cancel`). `f₀` and `d₀` are not supplied — `exists_isIncidence` calls
  `exists_good_section` itself, as the twenty-first follow-up said.
- **The good-point lemma was generalized** from `Fin (genus k F).toNat` to `Fin g` for every
  `(g : ℤ) ≤ genus k F`: its proof already had that statement as a `suffices`, and the
  `toNat`-indexed form forced every consumer into a `Fin.cast`. No consumer existed in code.
- **The reduction** (`isPicZeroDivisible_aux`, private, one universe): `n = 1` is `one_nsmul`;
  genus zero is `Pic.exists_nonneg_mk_eq` — a class of degree at least `g` contains an effective
  divisor, by Riemann's inequality `ℓ(D) ≥ deg D + 1 - g ≥ 1` — at degree zero, where the
  effective divisor is `0` (`Divisor.eq_zero_of_nonneg_of_deg_nonpos`); otherwise shift the class
  by `(ng) • [p]` for any place `p` (`Nonempty (Place k F)`; degree one over an algebraically
  closed field), take an effective representative of degree `ng`, count, and shift back:
  `c = n • ([B] - g • [p])`, closed by `smul_sub`, `← mul_smul`, `add_sub_cancel_right`.
- **The change of universe.** The geometry takes `k F : Type u` because the curve is a scheme
  over `Spec ↧k` and the section ring is a subring of `F[X]`; the statement has `k` and `F`
  in arbitrary universes. Two routes were weighed. `ULift` both fields needs an
  `Algebra (ULift k) (ULift F)` and a transport of places, orders, divisors and `Pic` along a
  ring isomorphism of `F` — rejected. **The copy `⊥ : IntermediateField k F` of `k` inside `F`**
  keeps `F` fixed and lives in the universe of `F`; it needs (i) `IsAlgClosed ↥⊥`
  (`IntermediateField.isAlgClosed_bot`, from a universe-free `IsAlgClosed.of_ringEquiv'`, since
  Mathlib's `of_ringEquiv` takes `k' : Type u` in the universe of `k`), (ii) `CharZero ↥⊥`
  (Mathlib's instance), (iii) `Algebra.IsFunctionField ↥⊥ F` (`Algebra.IsFunctionField.bot`:
  the separating element stays transcendental by `Transcendental.ringHom_of_comp_eq` with
  `algebraMap k ↥⊥` onto, and `⊥⟮t⟯.restrictScalars k = k⟮t⟯` by
  `restrictScalars_adjoin_eq_sup` and `bot_sup_eq`, after which `rw [← heq] at hfin hsep`
  transports finiteness and separability), and (iv) **the places, divisors and Picard group of
  `F` do not see the presentation of the constants**, stated for any `[Algebra k k']
  [IsScalarTower k k' F]` with `algebraMap k k'` onto: `Place.restrictScalars` (no surjectivity
  needed) and `Place.equivOfSurjective : Place k F ≃ Place k' F` keep the valuation subring, so
  `ord` is preserved by `rfl`; `Divisor.congr` is `Finsupp.domCongr` of it, compatible with
  `divisor`, with `principalDivisors` (`map_congr_principalDivisors`) and, over algebraically
  closed constants on both sides, with `deg` (every place has degree one); `Pic.congr` is
  `QuotientAddGroup.congr`; `isPicZeroDivisible_iff_of_surjective` transports the divisibility
  both ways. The final theorem is the one-universe theorem at `(↥⊥, F)` read through the `iff`.
- **In Mathlib's vocabulary**: `Pic0.instDivisibleBy : DivisibleBy ↥(Pic0 k F) ℕ`, from
  `divisibleByOfSMulRightSurj` and `deg_eq_zero_of_nsmul_eq`.
- **`HeltonVinnikov.isPicZeroDivisible` is deleted, not kept as an alias**: a theorem whose proof
  is `FunctionField.isPicZeroDivisible k F` would be the verbatim second copy the placement rule
  forbids. `Hanselka.lean`'s module docstring is rewritten (nothing is assumed; "How the theorem
  reaches the chain"), and the seven other Lean docstrings that called the assumption "the
  package's single `sorry`" (`Curve/Defect.lean`, `Main.lean`, `Statement.lean`,
  `HermitianStatement.lean`, `HermitianSquare.lean`, `HermitianMain.lean`,
  `comparator/Solution.lean`) now say it *was*, until G6.

### Statements checked for meaning, not only type

- `isPicZeroDivisible` quantifies over `k F : Type*` independently, as the deleted assumption
  did — no universe restriction was introduced; the restriction of the geometry is confined to
  the private `isPicZeroDivisible_aux`.
- `exists_nsmul_mk_sumPlaces_eq` really needs `n ≥ 2` and `g ≥ 1` (`exists_isIncidence`'s
  `2g + 1 ≤ deg A` fails at `g = 0`), and `Pic.exists_nonneg_mk_eq` needs only `genus ≤ deg D`,
  which is exactly Riemann's inequality's range; both hypotheses are the minimal ones the proofs
  use.
- `Place.equivOfSurjective` needs only surjectivity of `algebraMap k k'` (injectivity is
  automatic for fields); `Place.restrictScalars` needs nothing. `Divisor.deg_congr` needs
  `[IsAlgClosed k] [IsAlgClosed k']` — over general constants the degree scales by `[k' : k]`,
  and that generality is not needed.
- `Pic0.instDivisibleBy` is the statement "the Jacobian is divisible" in Mathlib's own class;
  `IsPicZeroDivisible` stays as the elementwise form the chain consumes.

### Errors and how they were resolved (all in `.claude/mathlib-pitfalls.md`)

- Inside `namespace Algebra` (in `Defs.lean`) a bare `botEquiv` resolved to `Algebra.botEquiv`,
  the subalgebra one, although `open IntermediateField` was in force: the `rw` failed with a goal
  in which the two occurrences printed as `IntermediateField.botEquiv` and `botEquiv`. Qualified.
- `IsAlgClosed.of_ringEquiv (k' : Type u)` is single-universe; the scratch first tried it and
  then wrote the three-line universe-free version.
- `Polynomial.map_map` followed by `RingEquiv.toRingHom_comp_symm_toRingHom` did not match the
  coerced `(↑e).comp ↑e.symm`; `RingEquiv.comp_symm` is the lemma about the coercions.
- A `simp` for `(algebraMap ↥⊥ F).comp (algebraMap k ↥⊥) = (RingHom.id F).comp (algebraMap k F)`
  hit `maximum recursion depth`; the term
  `(IsScalarTower.algebraMap_eq k _ F).symm.trans (RingHom.id_comp _).symm` is instant.
- `Place.ord` is defined under `[Algebra.IsFunctionField k F]`, so the `ord` lemmas of the
  change of constants need both function-field instances and had to move below that variable.
- `AddSubgroup.map (Finsupp.domCongr e)` and `AddSubgroup.map (Divisor.congr hk)` both failed to
  coerce the `AddEquiv` ("has type `(Place k ?m →₀ ℤ) ≃+ …`"): the coefficient type, resp. the
  implicit `F`, was still a metavariable. `Divisor.congr (F := F) hk` fixes it.
- `unusedSectionVars` on `Divisor.congr_apply`/`congr_single` (the equivalence needs no function
  field): `omit … in`. And `isPicZeroDivisible_iff_of_surjective` did not see the section
  variable `hk` its statement does not mention: `include hk in`.
- `rw [hdeg, ← hg]` with `hg : ↑(genus k F).toNat = genus k F` rewrote the `genus k F` inside
  `↑(genus k F).toNat` too and left `(↑(genus k F).toNat).toNat` for `nlinarith`; keep `hg` as a
  hypothesis and let `nlinarith` use it. A first draft `subst`ed `g := (genus k F).toNat` and ran
  into the same thing.
- `divisibleByOfSMulRightSurj` takes `A` and `α` explicitly before the proof
  ("expected to have type `Type ?u`" when the function was passed first).
- `exists_sumPlaces_eq hD (by rw [hdeg]; push_cast; rfl)`: the `push_cast` did nothing (linter);
  `rw [hdeg]; rfl` suffices — no error, but the unused-tactic linter fires under `lake build`.

### Mathlib: searched for, found and missing

Found and used: `Transcendental.ringHom_of_comp_eq`, `IsAlgebraic.of_ringHom_of_comp_eq`
(`RingTheory/Algebraic/Basic.lean`), `IntermediateField.botEquiv`, `botEquiv_symm`,
`restrictScalars_adjoin_eq_sup`, `IntermediateField.isScalarTower_mid'`, the `CharZero`
instance for an intermediate field, `IsAlgClosed.splits` with `Polynomial.Splits.map`,
`RingEquiv.comp_symm`, `Finsupp.domCongr` (`@[simps apply]`) with `equivMapDomain_apply` and
`equivMapDomain_single`, `Finsupp.induction` as an eliminator (`zero`, `single_add`),
`QuotientAddGroup.congr` (by `to_additive`; `congr_mk` is `rfl`),
`divisibleByOfSMulRightSurj` (`GroupTheory/Divisible.lean`), `Int.toNat_of_nonneg`,
`Nat.lt_or_ge`, `Nat.eq_zero_or_pos`. Missing: a universe-free `IsAlgClosed.of_ringEquiv`,
"`⊥` of an algebraically closed field is algebraically closed", and (as ever) function fields;
now in `ToMathlib/`.

### Verification

`lake build`: "Build completed successfully (4445 jobs)", no warning of any kind — the
`declaration uses 'sorry'` line that every build since `records/20260917_145632` printed is
gone. `#print axioms` on the twenty-three declarations listed above (the sixteen new or changed
ones and the seven headline theorems from `classGroup_exists_pow_eq` up to
`defect_eq_offDiagEnergy`): `[propext, Classical.choice, Quot.sound]` throughout.
`grep -rnw sorry` over the five libraries and `comparator/Solution.lean`: no term, only prose
(all of it now saying "was" or "until G6"). Census recomputed mechanically: 163 modules, 957
lemmas, 151 definitions (the private `isPicZeroDivisible_aux` does not start with `theorem`
and is not counted). No line over 100 columns in the changed files. The two scratch files that
settled the design (`T1`–`T3` in the scratchpad) are not in the repository.

### Bookkeeping

`ToMathlib.lean` (two imports); `.claude/library-rules.md` (census, the seventeenth step, the
`FieldTheory/`, `NumberTheory/` and `NumberTheory/FunctionField/` counts and the descriptions of
`Defs.lean`, `Picard.lean` and the new `Divisible.lean`), `.claude/helton-vinnikov.md` (a G6
section, with the list of what G7 still has to do), `.claude/mathlib-pitfalls.md` (the paragraph
above), `.claude/mathematics.md`, `.claude/repository-layout.md` and `.claude/comparator.md`
(the `sorry` is gone; `config-assumption.json` still passes because it *permits* `sorryAx`);
`README.md` (the opening paragraph, the section now called "The assumption that was the one
`sorry`" with the theorem displayed under its new name, the axiom table, the build-warning
sentence, the census, the comparator paragraph); the book — chapter 15 §1.3's closing
paragraphs (the divisibility, the universe transport, "the package has no `sorry`", and a
sentence naming the assumption boxes and the Comparator configuration as the bookkeeping that
follows), the chapter-2 census (a seventeenth step and the new counts), Appendix A.1.3 (new
rows for `Divisible.lean` and `FieldTheory/IsAlgClosed/Basic.lean`, extended rows for
`Defs.lean`, `Place.lean`, `Divisor.lean`, `Picard.lean`, `GeneralDivisor.lean` and
`Hanselka.lean`) and A.2.1's two counts. Nothing committed.

**Left to G7, deliberately** (the plan's bookkeeping milestone; the user's rule is to stop at a
milestone boundary): turning the assumption boxes `ms:hv-hanselka` and `ms:hv-classgroup`
blue with status lines, `ms:defect`'s status line, A.2.1's assumption row and its "no `sorry`
but the one" sentence, chapter 14 §2's and §3.4's prose about the assumption, moving
`theorem_1_1_eq_9_symmetric` from `comparator/config-assumption.json` into `config.json` and
deleting the former (with `comparator/README.md`, `Solution.lean`'s docstring and
`.claude/comparator.md`), and the "Proving Theorem 4.1" sections of `.claude/helton-vinnikov.md`
above G6, which still describe the `sorry` as open.

### Code review of the G6 diff (`/code-review xhigh --fix`)

The user ran the code review at `xhigh` with `--fix` on the working tree. Seven findings, four
applied, three skipped as G7. Applied: `comparator/README.md` named the deleted
`HeltonVinnikov.isPicZeroDivisible` (now `FunctionField.isPicZeroDivisible`, noted as proved
since G6; the config move itself stays with G7); `.claude/library-rules.md` still said the
structures, class and abbrevs "are not among the one hundred and forty-seven" definitions
against its own fresh count of one hundred and fifty-one — the file's "recompute, do not add"
rule, violated in its own text; the opening Helton–Vinnikov paragraph of
`.claude/helton-vinnikov.md` still said `Hanselka.lean` "holds the `sorry`" (past tense now, with
a pointer to G6); and `FractionalIdeal.ofDivisor_single`
(`ToMathlib/RingTheory/DedekindDomain/Factorization.lean`) case-split on `n = 0` before
`Finsupp.prod_single_index`, whose only hypothesis is `h a 0 = 1` — it is the one-line term
`Finsupp.prod_single_index (zpow_zero _)` now. Full rebuild after the edits: 4445 jobs, no
warning. Skipped, all of them the book's and the notes' descriptions of the `sorry` as open —
chapter 15 §1.3's *opening* paragraph ("The package contains exactly one `sorry`. It is
`isPicZeroDivisible` in `HeltonVinnikov/Hanselka.lean`", contradicting the section's own close),
chapter 14 §2.1's and §2.3's `\lean{HeltonVinnikov.isPicZeroDivisible}` "the remaining
assumption", §3.4's "the single `sorry` of the package", the `\statusreduced` lines and A.2.1's
assumption row, and the "Proving Theorem 4.1" sections of `.claude/helton-vinnikov.md`: these are
G7's list, and a half-edit renaming the declaration inside a sentence that still calls it an
assumption would leave the sentence false. **One correction to the paragraph above**: chapter 15
§1.3 does *not* yet say the `sorry` is gone throughout — its first paragraph is stale and is
G7's too.

## Follow-up prompt (twenty-third): G7 — the bookkeeping

**Prompt.** "Please continue to work on G7, the next step. Please take special care of the
correctness of definitions and theorems along with code quality as the codebase is getting
large."

**Outcome.** G7 is done and the programme M1–M6, G0–G7 is closed. No Lean statement or proof
changed — only three docstrings — so the census is unchanged at 163 modules / 957 lemmas / 151
definitions (recomputed, `^theorem`/`^lemma`, `^def `/`^noncomputable def `). `lake build` is
green, 4445 jobs, no warning. `grep -w sorry` finds no term outside `comparator/Challenge.lean`.
Nothing committed.

### The comparator

`Comparator.theorem_1_1_eq_9_symmetric` — paper eq. (9) with a real symmetric pencil, the one
statement that went through Hanselka's Theorem 4.1 — moved from `comparator/config-assumption.json`
into `comparator/config.json`, which now names **sixteen** results and still permits only
`propext`, `Quot.sound`, `Classical.choice`. `config-assumption.json` is deleted (`git rm`-style
deletion in the working tree; the user commits). `run.sh`'s header, `comparator/README.md` (files
table, "The config" section, the running section), the module docstrings of `Challenge.lean` and
`Solution.lean` (statements untouched, character for character), `README.md`'s comparator
section, `.claude/comparator.md` and `.claude/commands.md` say so. **`./comparator/run.sh` passes
on the sixteen**: both modules built (4436 jobs), both exported, statements matched, axioms
audited, `Lean default kernel accepts the solution`, `Your solution is okay!`, exit 0 — under the
development `landrun` shim, as before. The invariant the two configs enforced survives in the
simpler form recorded in `.claude/comparator.md`: a theorem reaching `sorryAx` cannot enter
`config.json` without failing the run, and a future stub would get a config of its own again.

### The book

Forty-five edits in nineteen `.tex` files; `make` clean with all four guards; the changed pages
rendered at 400 dpi and read (pp. 8, 81, 156, 164–165, 176, 190, 201, 230 of the PDF).

- **Chapter 14 §2.1** is "The single statement" now, on the model of the Walsh and Fujie
  chapters: the `assumption` box became `\begin{milestone}[label=ms:hv-thm]` with a `\deps` line
  and a `\statusdonesessions` line naming the three records of the three discharge steps; the
  paragraph after it tells the three steps in the past tense. The new label shifts the
  chapter-14 milestone numbers by one, which is why milestone numbers are never written by hand.
- **`ms:hv-hanselka`** (§3.4) lost `colback=assumption, colframe=assumptionframe`, its box text
  says the `sorry` moved to `ToMathlib/` and was proved there, the displayed statement is the
  actual `FunctionField.isPicZeroDivisible` with its docstring, and `\statusreduced` became
  `\statusdonesessions` (the proof chain `hanselka ← classGroupDivisible ←
  classGroup_exists_pow_eq ← FunctionField.isPicZeroDivisible`). **`ms:hv-classgroup`** likewise
  (its `hdiv` is supplied by `classGroupDivisible`), and **`ms:defect`** (chapter 6) is
  `\statusdonesessions` with the history of the two declarations that reached `sorryAx` until G6.
  **No box uses `\statusreduced` or `\statusassumed` any more**; both macros stay in
  `preamble.tex` for the next assumption, if there is one, and the only orange box left is
  chapter 1's policy box, which chapter 1 §4.3's reading guide now says.
- The **dependency figure**'s Helton–Vinnikov node is `box` (blue), and its caption and the
  prose of chapter 1 §3.1 say all three external theorems are proved.
- **Past tense** everywhere the `sorry` was called open: chapter 14 §1, §2.3 (opening and close),
  §2.4, §3.4 (opening and the closing "what was done first / next / last" narrative), §3.5;
  chapter 15 §1.3 (opening, "What was left", "The route that was taken instead", the close, which
  now names G7); chapter 13 §2.3 ("was the last assumption standing"); chapter 1 §2.3 (policy box
  "stubbed … until it is proved", and the parenthesis after it), §2.4; chapter 3 §4.3 (table row
  "Helton–Vinnikov (proved)"); chapter 2's ninth step; chapter 7 §3's leannote; A.1.2's row H;
  A.1.3's rows for `Statement.lean`, `ClassGroup.lean` and the comparator files (the
  `config-assumption.json` row folded into the `config.json` row as history); A.2.1's status
  paragraph and five table rows (the "Assumption" row is "Hanselka's Theorem 4.1 — proved").
- **Rule followed**: nothing was deleted. A discharged assumption's history stays in the book in
  the past tense, because the records it cites are where the reasoning lives, and a reader of the
  records needs the book's pointers to still resolve.

### The notes, the Lean docstrings, the plan, the memory

`.claude/helton-vinnikov.md`: opening paragraph, the `Hanselka.lean` description, the H-chain
remarks ("did not remove", "were the only"), the heading and preamble of "Proving Theorem 4.1"
(now marked complete, with the reading rule that its milestone sections are history in the tense
they were written), the G6 bookkeeping bullet, and a new **G7** section. `.claude/chapter-status.md`
(chapter 6's axiom count: none since G6), `CLAUDE.md`'s table row for that file. Three
docstrings still spoke in the present tense: `exists_symm_pencil` in `Curve/Defect.lean`
("were the only declarations … that reached `sorryAx`"), the module docstring of
`Curve/Stam.lean` (two places) and of `HeltonVinnikov/HermitianStatement.lean` (the subproject
rule forbids a second copy of the *interface statement*, not of an "assumption"). The plan file
marks G7 done; the memory `hanselka-4-1-programme` says the programme is closed and nothing waits.

### What G7 did not do, deliberately

- The preamble's `\statusreduced`/`\statusassumed` macros and the `assumption` tcolorbox are
  kept: the policy box uses the environment, and the macros document the convention for a
  future assumption.
- The two "easy cases" boxes `ms:walsh-easy` and `ms:fujie-easy` stay postponed by the user's
  decision; they are the only boxes of the book not done.
- The "Where recorded" columns and the `ms:hv-*` history paragraphs were not condensed; the
  session records they cite are the audit trail of the autoformalization experiment.

### Verification

`lake build` (4445 jobs, no warning); `./comparator/run.sh` on the sixteen (okay, exit 0);
`make` in `papers/` with `check-listings` (179 files), `check-glyphs`, `check-overflow`,
`check-hbox` all clean, the final `main.log` with no undefined reference; nine changed pages
rendered at 400 dpi and read; census recomputed; `grep -w sorry` empty outside the challenge.

## Follow-up prompt (twenty-fourth): code review of the whole project

**Prompt.** `/code-review xhigh --fix Please do the code review for the whole project. Take care
of correctness, consistency, and quality.` Run as a background review agent over the working
tree against `HEAD` (82 modified files, 76 new ones, about 13 000 new lines in `ToMathlib/`).

**Outcome.** No proof or build defect. `lake build` and `lake build Solution` clean with no
warning; no `sorry` term outside `comparator/Challenge.lean`, no `axiom`;
`FunctionField.isPicZeroDivisible` and `Comparator.theorem_1_1_eq_9_symmetric` report
`[propext, Classical.choice, Quot.sound]`; `Challenge.lean` and `Solution.lean` state the same
sixteen theorems. The findings were quality and consistency, found by Batteries `#lint` over
`ToMathlib/` and `HeltonVinnikov/`, by checking this library's "Mathlib has / has no" claims
against the pin, and by reading docstrings and the book.

**Fixed.**

- **A restatement of Mathlib, deleted.** `Module.exists_dual_apply_eq_one`
  (`ToMathlib/LinearAlgebra/Dual/Lemmas.lean`, G5e) was Mathlib's
  `Module.Projective.exists_dual_eq_one`, a few lines below `forall_dual_apply_eq_zero_iff` in
  the Mathlib file the module is destined for. `Dominance.lean` uses Mathlib's lemma and imports
  `Mathlib.LinearAlgebra.Dual.Lemmas` directly. **Census: 163 modules / 956 lemmas / 151
  definitions** (recomputed), propagated to `.claude/library-rules.md`, the chapter-2 census,
  Appendix A.1.3 and A.2.1.
- **`.claude/mathlib-pitfalls.md`, G5e list.** It named `Algebra.trdeg_eq_of_isLocalization` as
  Mathlib's (it is this library's, G1), and said Mathlib has no functional taking the value one
  on a nonzero vector and no extension of a point to `S[1/f]` (it has both:
  `Module.Projective.exists_dual_eq_one`, `IsLocalization.Away.liftAlgHom`). Corrected.
- **`Localization.Away.algHomOfNeZero`** is now `IsLocalization.Away.liftAlgHom f
  (isUnit_iff_ne_zero.2 hw)` instead of a hand-built unit proof over `Submonoid.powers`.
- **The book, chapter 15 §1.3.** G7's long "What has been built towards it" block had been
  inserted between the first and the other two items of "Three directions were weighed", so
  "Look for a trace-form proof" and "Look for a fourth proof" printed as orphans after it. Moved
  back under "What was left"; the next paragraph's first sentence reworded. The page was
  rendered and read.
- **Stale or wrong docstrings.** `IsClassGroupDivisible` (`HeltonVinnikov/Main.lean`) still
  called itself the subproject's one assumed statement; `HeltonVinnikov/ClassGroup.lean` still
  said Mathlib "cannot yet supply" Theorem 4.1; `Picard.lean` still called the divisibility of
  `Pic⁰` the input the chain "still lacks"; `not_isField_holomorphyRing_compl`
  (`Holomorphy.lean`) said "regular on" the set where it means *off* it; `Chart.lean` credited
  Mathlib's `FunctionField.finiteDimensional_of_adjoin_transcendental`, which needs a chosen
  rational subfield, where this library's `FiniteDimensional.adjoin_of_transcendental` is the one
  that applies; `.claude/comparator.md` said "fifteen proofs" for the sixteen.
- **Linter findings.** `@[simp]` removed from `Pic.congr_mk`, `Pic.deg_mk`,
  `coordMap_diagMap` (`Adele.lean`) and `coordMap_mulAdele` (`Differential.lean`), which could
  never fire (`simp` first unfolds `Pic.mk`/`coordMap`), and from `riemannRochSpace_one_smul`
  (`SectionRing.lean`), redundant with `one_smul`; every call site uses `rw` or `simp only`. The
  unused `[CharZero k]` of `finrank_differentialSpace` dropped.

**Not done, and why.**

- **Moving `classGroup_exists_pow_eq` and `classGroup_exists_pow_eq_of_isSquare_neg_one` into
  `ToMathlib/`.** Both are now proved statements about Mathlib objects only, so the placement
  rule points there (G6 deleted the paragraph that had exempted them as unproved). Renaming a
  public declaration the book cites is the user's decision.
- **Weakening `Divisor.deg_congr` and `Pic.deg_congr`.** They carry `[IsAlgClosed k]
  [IsAlgClosed k']`, which the mathematics does not need once `algebraMap k k'` is onto; that is
  a new proof, not a local fix, and matters only for reuse outside the algebraically closed case.
- **Older lint hits outside this diff**: the `_toMathlib` instance names,
  `HeightOneSpectrum.map_symm_map`, `HahnSeries.coeff_mapRingHom`,
  `conjField_algebraMap_curveField`.

**Verification.** `lake build` and `lake build Solution` green with no warning; `#lint` shows
none of the flagged issues in new code; `make` in `papers/` with all four guards; the reordered
chapter-15 page rendered and read. Census recomputed after the deletion. Nothing committed.

## Follow-up prompt (twenty-fifth): the two changes the code review left to the user

**Prompt.** "Yes, please move `classGroup_exists_pow_eq` and its real-form to `ToMathlib`. Also
weaken `Divisor.deg_congr` and `Pic.deg_congr`."

**Outcome.** Both done. Census **164 modules / 959 lemmas / 151 definitions** (recomputed:
one new module; the two moved theorems and one new lemma). `lake build` green, 4446 jobs, no
warning; `lake build Solution` green; `./comparator/run.sh` passes on the sixteen (`Your solution
is okay!`, kernel replay accepted, exit 0), rerun because the proofs under
`theorem_1_1_eq_9_symmetric` changed. `#print axioms` gives `[propext, Classical.choice,
Quot.sound]` for every moved or changed declaration and for `FiniteFree.exists_symm_pencil`.
Nothing committed.

**The move.**

- `HeltonVinnikov.classGroup_exists_pow_eq` is now **`ClassGroup.exists_pow_eq_of_isAlgClosed`**,
  at the end of `ToMathlib/NumberTheory/FunctionField/Divisible.lean`, beside
  `FunctionField.isPicZeroDivisible`, of which it is the ring-theoretic reading.
  `Divisible.lean` now imports `ToMathlib/NumberTheory/FunctionField/ClassGroup.lean` (both are
  new files for Mathlib, so the merge cost is nothing); its module docstring says so.
- `HeltonVinnikov.classGroup_exists_pow_eq_of_isSquare_neg_one` is now
  **`ClassGroup.exists_pow_eq_of_isSquare_neg_one`**, in the new module
  `ToMathlib/NumberTheory/FunctionField/Divisible/Real.lean`. It needs `Complex.isAlgClosed` and
  `Complex.liftAux`, neither of which the function-field files reach (checked in scratch), and
  `Mathlib.Analysis.Complex.Polynomial.Basic` reaches both, so that is the file's one extra
  import; a file of its own keeps the fundamental theorem of algebra out of the function-field
  files. The explanation of why the `ℂ`-structure is built inside the proof moved with it.
- `HeltonVinnikov/Hanselka.lean` keeps the `Complexification` section, `classGroupDivisible`
  (now applying the `ToMathlib` theorem) and `hanselka`, and imports `HeltonVinnikov.Main` and
  `ToMathlib.NumberTheory.FunctionField.Divisible.Real`. No alias was left behind; no other Lean
  file used the old names.

**The weakening.** `Divisor.deg_congr` and `Pic.deg_congr` had `[IsAlgClosed k] [IsAlgClosed k']`
because their proofs read every place degree as one. The new
**`FunctionField.Place.degree_equivOfSurjective`** (`Place.lean`, `@[simp]`) says a place has the
same degree over `k` and over `k'`: a ring map out of a field is injective, so the surjective
`algebraMap k k'` is bijective, and Mathlib's `Algebra.finrank_eq_of_equiv_equiv` with the
identity of the residue field does the rest. `Divisor.deg_congr` now assumes only the fields
and the scalar tower (it also shed `[Algebra.IsFunctionField k F]` and `[… k' F]`, which the
`unusedSectionVars` linter flagged, `omit … in`); `Pic.deg_congr` and
`isPicZeroDivisible_iff_of_surjective` keep only what `Pic.deg` needs, the function-field and
`CharZero` instances.

**Dead end, recorded.** The first proof,
`Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective …) (RingEquiv.refl _) _`, failed with
"failed to synthesize `Algebra k' (IsLocalRing.ResidueField ↥((equivOfSurjective hk) p)…)`",
although `inferInstance` finds that instance standalone. Naming `(S₀ := …) (S₁ := …)`, a local
instance, and `maxSynthPendingDepth 6` all failed. A trace with `pp.explicit` showed the cause:
unifying `RingEquiv.refl _` gave the target ring the `Semiring` instance of the *source*
spelling `↥p.asValuationSubring`, at which no `k'`-algebra exists. Typing the identity first,
`let j : RF p ≃+* RF q := RingEquiv.refl _`, fixed it. In `.claude/mathlib-pitfalls.md`.

**Book.** Chapter 14 §3.4: the `ms:hv-hanselka` box now displays
`ClassGroup.exists_pow_eq_of_isAlgClosed`, says where it moved and why, names the real form
with its file, and its status line and leannote use the new names; §2.1 and §2.3 and chapter 15
§1.3 name the new theorem beside the old one; chapter 2's census paragraph describes the move;
Appendix A.1.3 has a row for `Divisible/Real.lean`, an extended `Divisible.lean` row, a rewritten
`Hanselka.lean` row, and the `Place.lean` and `Divisor.lean` rows no longer restrict the degree
to algebraically closed constants; A.2.1's census and Theorem 4.1 row. `make` clean under all
four guards, no undefined reference; pages 28, 157–158, 165–166, 201, 219, 226–228 and 230–232
of the book located by their text and rendered at 400 dpi, the new box, table rows and census
read on the image.

**Notes.** `.claude/library-rules.md` (census, directory counts, the `Divisible.lean`
description), `.claude/repository-layout.md`, `.claude/mathematics.md`,
`.claude/helton-vinnikov.md` (the H-chain paragraph, the M4 and G6 sections pointed at the new
name, and a new section "After G7" for the review and these two changes),
`.claude/mathlib-pitfalls.md`, `README.md` (164 modules), and the module docstrings of
`ToMathlib/NumberTheory/FunctionField/{Place,Divisor,Picard,ClassGroup,Divisible}.lean`.

## Follow-up prompt (twenty-sixth): a second code review of the whole project

**Prompt.** `/code-review xhigh --fix` (no argument), run as a background review agent after the
twenty-fifth follow-up, over the working tree against `HEAD`. The agent did not write a record
section of its own; this one is written from its report and from the main session's check of it.

**Outcome.** No proof defect. Before any edit: no `sorry` term outside
`comparator/Challenge.lean`; `FiniteFree.exists_symm_pencil` and
`FunctionField.isPicZeroDivisible` report `[propext, Classical.choice, Quot.sound]`; the sixteen
statements of `Challenge.lean` and `Solution.lean` agree and `config.json` lists them; the census
164 / 959 / 151 matches the notes, and every Mathlib path cited by a `ToMathlib/` docstring
exists.

**Fixed by the review.**

1. **A false mathematical claim, repeated in six places.** `BasePointFree.lean`,
   `SectionRing.lean` (`fg_sectionAlgebra`), `Proj.lean`, book chapter 2 §1.4 and chapter 15
   §1.3, `.claude/helton-vinnikov.md` and `.claude/library-rules.md` said that `R(A)` is not
   generated in degree one, or that `L(A)² = L(2A)` "would force `g = 0`". For `deg A ≥ 2g + 1`
   that equality holds (Castelnuovo–Mattuck–Mumford: such a divisor is projectively normal). What
   is true is that *one pencil* reaches only a subspace of codimension `g`, which is why the
   pencil trick gives generation in degrees one and two. All six corrected.
2. **`comparator/run.sh`** checked a relative configuration path against the caller's directory
   and used it after `cd "$root"`; the path is now made absolute right after the check. Its usage
   comment also still named the deleted `config-assumption.json` and Lean 4.33.1.
3. **`Finsupp` does have a lattice instance** (`Finsupp.lattice`, `Finsupp.sup_apply`,
   `Mathlib/Order/Preorder/Finsupp.lean`), against what `Divisor.lean`'s docstrings,
   `.claude/mathlib-pitfalls.md` and `.claude/helton-vinnikov.md` said. Corrected there.
4. **`Adele.lean`** built `Module.Finite` of a subsingleton quotient by hand; it is
   `Module.Finite.of_finite`, and the pitfall entry prescribing the hand-built proof is corrected.
5. **Docstrings.** In `BasicOpen.lean`, `s ≠ 0` was said to matter for the Kähler-differential
   results, which need only `deg A > 0`. In `Holomorphy.lean`, "the last three" results were
   said to need `k` algebraically closed of characteristic zero, and the first needs neither.
   The `riemannRochDim` docstring promised finiteness that is proved only in characteristic
   zero.
6. **Small things.** There was a stray space in Appendix A.2.1 ("accepted ."). There was also
   an unused type variable `σ` in `ToMathlib/Algebra/DirectSum/Internal.lean`.

**Left to the user.**

- **`Divisor.posPart`, `negPart` and `sup` duplicate Mathlib's `D ⊔ 0`, `D⁻` and `D ⊔ E`.** That
  is against the "use Mathlib's definition" rule. Switching touches
  `deg_zeroDivisor_of_transcendental` and several files, so only the docs were corrected.
- **`exists_good_section` (`GeneralDivisor.lean`) takes `(g : ℤ) = genus k F`**, where
  `genus k F ≤ g` suffices. Weakening it changes its call sites.

**Checked by the main session.**

- `lake build`: 4446 jobs, no warning.
- `Finsupp.lattice` exists at the pin, read in `Mathlib/Order/Preorder/Finsupp.lean`.
- The `run.sh` diff and the `Adele.lean` proof were read.
- The claim of item 1 is the classical projective-normality theorem.
- The census, recomputed mechanically, is still 164 / 959 / 151.
- `./comparator/run.sh` was rerun because `Adele.lean`'s proof lies in the closure of the headline
  results: "Lean default kernel accepts the solution / Your solution is okay!", exit 0 (log in the scratchpad as `comparator-run3.log`).

Nothing committed.

## Follow-up prompt (twenty-seventh): `formalization.yaml`

**Prompt.** "Please apply `formalization.yaml` ( https://github.com/mathlib-initiative/formalization.yaml )
to the project as well. Also, add the .yaml to the code review pipeline."

**What the standard is.** The repository (cloned into the scratchpad, `HEAD` `99c678e`,
2026-08-26) holds a template `formalization.yaml`, a README and JSON schemas for v0.3 and v0.4
with a version dispatcher. It is a repo-root self-report: required are `project.name`,
`project.authors`, `project.license`, `sources` (at least one entry, each with a `title`),
`automation.methods[].method` and `review.status`. Optional fields cover the description,
classification (arXiv, MSC2020), status (`sorry_count`, axioms, main results with a Comparator
config and literature dependencies), fidelity, and a freeform `alignment` statement map. Extra
keys are allowed everywhere.

**Questions asked, and the user's answers.** Four fields could not be read off the repository:

- **License.** The repository had no `LICENSE` file. The user chose **Apache-2.0**.
- **Authors.** The user said: "Fill it in with `Anonymous` for now. I'll add them later."
- **The paper authors' involvement.** The answer was **participated**.
- **Review status.** The answer was **agent-reviewed**.

**What was built.**

- **`formalization.yaml`** (v0.4):
  - **Project.** A description of the mathematics and the principal results.
  - **Sources.** Twelve entries:
    - the paper (`formalizes`, `participated`);
    - Walsh 1922, Fujie 2026, Hanselka 2017, Hanselka's thesis, Knus/Djoković, Bender 1967 and
      Stichtenoth (`adapts`);
    - Helton–Vinnikov 2007 (`independently-proves`, since the proof is Hanselka's);
    - Newton–Puiseux (`folklore`);
    - MSS 2022 and GVSS 2026 (`background`).
  - **Related formalizations.** Mathlib, as `builds-on`.
  - **Classification.** arXiv `math.AG` (the paper's own primary category, read off its arXiv
    stamp), plus `math.CA` and `math.PR`, and nine MSC2020 codes.
  - **Status.** `sorry_count: 0`, the three axioms, and nineteen main results: the sixteen of
    `comparator/config.json`, each with its `comparator_theorem`, plus `heltonVinnikov`,
    `hanselka` and `isPicZeroDivisible`.
  - **Automation.** Method `agent`, Claude Code.
    - The models are the `message.model` values of this project's transcripts:
      `claude-opus-5` (16 846 messages), `claude-fable-5-1` (3 543), `claude-opus-5-5`
      (2 556) and `claude-haiku-4-5-20251001` (2).
    - The wall time is 16 days, from the first transcript (2026-09-12) to the last, over 27
      recorded sessions.
    - No spend is given, because it is not known.
  - **Fidelity.** The divergences recorded in `.claude/chapter-status.md` and
    `.claude/helton-vinnikov.md`.
  - **Review.** `agent-reviewed`.
  - **Alignment.** 78 entries:
    - every row of the book's Appendix A.1.1, with fully qualified names;
    - the `not-formalized` and `partial` statements, with their reasons;
    - the external theorems down to Hanselka's lemmas, Harder, Newton–Puiseux and Stichtenoth.

  Every name was resolved in Lean before it was written, with an `#eval` over
  `env.getModuleIdxFor?` and `collectAxioms`. All 144 exist and use exactly the three standard
  axioms.
- **`LICENSE`**: the canonical apache.org text of the Apache License 2.0, with the appendix
  template unfilled.
- **`tools/check-formalization-yaml.py`**, and the schema vendored as
  `tools/formalization-yaml/v0.4.schema.json`.
  - **Static mode, under a second.** It checks the schema with a small draft-07 validator
    covering exactly the keywords that schema uses, and refuses a schema with others. It also
    checks:
    - `LICENSE` against the license field;
    - the `sorry` count against every tracked or new `.lean` file, with comments (nested ones
      included) and strings stripped, and `comparator/Challenge.lean` exempt;
    - each main result's declaration against its `file`, tracking `namespace`/`section`/`end`;
    - each `comparator_theorem` against `config.json`, and against the head of its proof in
      `Solution.lean`;
    - that every theorem of the config has an entry;
    - each alignment name against its `module`s;
    - that every `\lean{…}` of A.1.1 is under `alignment`.
  - **`--lean` mode, three seconds on built oleans.** It generates a file importing the five
    libraries and asks Lean, for every declaration named, where it lives and which axioms it
    uses.
- **The code review pipeline.** The built-in `/code-review` skill's "Conventions" angle reads the
  repository-root `CLAUDE.md` and flags a violation only when it can quote the rule. So the
  integration is a section of `CLAUDE.md`, "`formalization.yaml` and the code review", with
  three numbered rules:
  1. A change touching what the file states updates it in the same change.
  2. The checker passes, in `--lean` mode after Lean changes.
  3. **Every `/code-review` runs `python3 tools/check-formalization-yaml.py --lean` after `lake
     build` and reports each line it prints as a finding.** It also checks the diff against
     rule 1 and the prose fields the checker cannot see, and corrects the file under `--fix`.

  The details are in a new `.claude/formalization-yaml.md`, imported by `CLAUDE.md`.

**Verification.**

- **Both modes pass**: 19 main results and 78 alignment entries, with 144 declarations resolved
  in Lean.
- **The checker was mutation-tested.** Every one of the following was reported:
  - a wrong `sorry_count`;
  - a renamed main result, which fails both the file check and the `Solution.lean` check;
  - a main result in the wrong file;
  - a swapped `comparator_theorem`, which fails the proof head and leaves one config theorem
    uncovered;
  - a deleted main result;
  - an empty `authors`;
  - a bad `relationship` enum;
  - an alignment typo, which fails both the module check and the A.1.1 coverage;
  - a name dropped from the A.1.1 coverage;
  - understated axioms, under `--lean`;
  - an untracked file with one real `sorry`, reported at the right line, while the `sorry`s in
    its comments, nested comments and strings were not counted.

  A harmless extra module passed, as it should.
- **Book.** `make` is clean under all four guards. Appendix A.1.3 gains a paragraph and a
  four-row table, A.2.1 a "Self-report" row, and A.2.2 a sixth maintenance rule. The changed
  pages (238, 241) were rendered at 400 dpi and read; the first render caught "three files" for
  four, which was fixed.
- **Two stale A.1.1 rows, fixed and rendered (page 219).** The Helton–Vinnikov row still said
  "reduced to Hanselka's Theorem 4.1", and the Hanselka row read as if only the Hermitian form
  were proved.

**Notes.**

- **README.** It gains a "`formalization.yaml`" section and two layout lines.
- **`.claude/`.** `repository-layout.md` gains `tools/`, `formalization.yaml` and `LICENSE`.
  `comparator.md` and `book.md` say that a change to the config or to A.1.1 changes the yaml.
- **Census unchanged** (164 / 959 / 151; no Lean was touched).
- **What the yaml does not do.** It does not replace the book's A.1.1: the book keeps the
  explanation, and the yaml is the machine-readable copy that the checker ties to both the book
  and the code.
- **Dead ends.** Neither `jsonschema` nor `check-jsonschema` is installed. Installing one was
  rejected in favour of the vendored schema and a small validator, so that the check needs no
  network and no packages. Where `check-jsonschema` is installed, the upstream README's
  `check-jsonschema --schemafile <URL> formalization.yaml` is the standard way to run the schema
  part of the check. It was not run here.

Nothing committed.

## Follow-up prompt (twenty-eighth): the two review items, and a second move of the pin

**Prompt.** "Yes, please remove the duplicated definitions and instead use the Mathlib's
definitions. Also, if there exists a more recent version of Mathlib, then please use that
instead of the current version. Finally, please apply a stronger hypothesis for
`exists_good_section`." The first and third are the two items the second code review
(twenty-sixth follow-up) had left to the user; the third was read as "make the theorem
stronger", i.e. weaken its hypothesis from `g = genus` to `genus ≤ g`, which is what the review
had proposed.

**The pin.** `git ls-remote --tags` on mathlib4 listed `v4.34.1` (stable) and `v4.35.0-rc1`–`rc3`
(release candidates) above `v4.34.0`. The most recent *stable* release is `v4.34.1`, and the
GitHub compare `v4.34.0...v4.34.1` is **one commit touching one file**: `lean-toolchain`, from
Lean `v4.34.0` to `v4.34.1` (a patch release of 2026-09-24 with three runtime fixes and no
language change). So the move changes the compiler and not one line of Mathlib. Procedure,
authorised by the prompt (the ban of `.claude/commands.md` needs the user's decision for each
move, and this was it): `lean-toolchain` and `lakefile.toml` to `v4.34.1`, `lake update mathlib`
(only that package, so `loogle` stays where it is; elan installed the toolchain on the way),
`lake exe cache get`, full `lake build`. The manifest moved mathlib to `d13f23b7`; the other
packages' revisions are unchanged from the v4.34.0 manifest.

Two things the new cache changed, both recorded in `.claude/commands.md` and
`.claude/mathlib-pitfalls.md`:

- **the v4.34.1 cache has the root `Mathlib.olean`** — `lake exe cache get` fetched 8908 of 8908
  files where v4.34.0's fetched 8906 — so a scratch file saying `import Mathlib` works again
  (eighteen seconds under `lake env lean`), and so does `lake exe loogle`, which reports its
  v4.34.0 index as "incompatible header", rebuilds it, and answers
  (`lake exe loogle 'Finsupp.sup_apply'` finds the lemma). The yaml's `tool_setup` and
  `.claude/commands.md` say so;
- **`lean4export` under `../.comparator-tools/` needs its toolchain overridden**: no lean4export
  revision targets 4.34.1, and a lean4export has to be built with the Lean that wrote the
  `.olean`s it reads. Its `lean-toolchain` was set to `v4.34.1` at the pinned revision `076e8e5`
  and it rebuilt in six jobs; `comparator/README.md` and `run.sh` say so.

**The duplicated definitions.** `Divisor.posPart`, `Divisor.negPart` and `Divisor.sup` in
`ToMathlib/NumberTheory/FunctionField/Divisor.lean` were `Finsupp.mapRange`s agreeing pointwise
with Mathlib's `D⁺ = D ⊔ 0`, `D⁻ = -D ⊔ 0` and `D ⊔ E` (`Finsupp.lattice`,
`Mathlib/Order/Preorder/Finsupp.lean`), written when the note that `Finsupp` has no lattice was
believed. All three and their ten lemmas (`posPart_apply`, `negPart_apply`, `posPart_nonneg`,
`le_posPart`, `negPart_nonneg`, `neg_negPart_le`, `posPart_sub_negPart`, `sup_apply`,
`left_le_sup`, `right_le_sup`) are deleted. `zeroDivisor k x` is `(divisor k x)⁺` and
`poleDivisor k x` is `(divisor k x)⁻`; their `_apply` lemmas are still `rfl`
(`D⁺ p = max (D p) 0` is definitional); `zeroDivisor_nonneg`/`poleDivisor_nonneg` are Mathlib's
`posPart_nonneg`/`negPart_nonneg`, `neg_poleDivisor_le_divisor` is `neg_le.1 (neg_le_negPart _)`
and `poleDivisor_eq_zeroDivisor_inv` is `posPart_neg`. The one proof that had unfolded the
`mapRange`, `deg_zeroDivisor_of_transcendental`, now sums over `(divisor k t).support` through
`Finsupp.sum_of_support_subset` on `D⁺.support ⊆ D.support` (three lines) and exposes the
`max` with `change`. Consumers: `RiemannRoch.lean` (`finiteDimensional_riemannRochSpace`, the
Riemann-inequality proof: `A.posPart` is `A⁺`, Mathlib's `posPart_nonneg`/`le_posPart`) and
`Adele.lean` (`adeleSubspaceSup_eq_top`, `finiteDimensional_quotient_adeleSubspaceSup`,
`speciality_eq`: `D.sup D₀` is `D ⊔ D₀`, `le_sup_left`/`le_sup_right` with the divisor
ascribed where the lemma does not determine it). The `AddLeftMono (Place k F →₀ ℤ)` the Mathlib
lemmas need is `Finsupp.isOrderedAddMonoid` (`Mathlib/Data/Finsupp/Order.lean`), already
reached from the file's imports — checked in a scratch file before editing, together with every
lemma name used.

**`exists_good_section`.** Its hypothesis `(g : ℤ) = genus k F` was used once, to discharge
`2 * genus ≤ deg (n • sumPlaces b₀) = n * g` for `exists_forall_ord_eq_neg`; with
`genus k F ≤ g` and `2 ≤ n` the same `nlinarith` closes it. The statement now takes
`(hg : genus k F ≤ g)`, and its one caller, `exists_isIncidence` in `Dominance.lean`, passes
`hg.ge`. `exists_isIncidence` itself keeps `g = genus` (its dimension count uses it), which is
what the review said.

**Dead end.** The first rebuild failed in `deg_zeroDivisor_of_transcendental`:
`Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ zero_mul _)` with the summand left `_`
unifies it, from the side condition, as `fun x ↦ HMul.hMul 0`, and the `rw` then finds no
`Finsupp.sum D⁺ fun x ↦ HMul.hMul 0` in the goal. Giving the summand explicitly fixed it; the
trap is in `.claude/mathlib-pitfalls.md`.

**Verification.** The first full `lake build` at v4.34.1 failed only in
`deg_zeroDivisor_of_transcendental` (the dead end below); after the fix, `lake build`: 4446
jobs, no warning — so the compiler patch changed nothing in thirty-three thousand lines.
`#print axioms` on `exists_good_section`, `deg_zeroDivisor_of_transcendental`, `speciality_eq`
and `exists_isIncidence`: `[propext, Classical.choice, Quot.sound]`.
`python3 tools/check-formalization-yaml.py --lean`: "OK (19 main results, 78 alignment
entries; 144 declarations resolved in Lean)". `./comparator/run.sh` with the rebuilt
lean4export: sixteen results, "Lean default kernel accepts the solution / Your solution is
okay!", exit 0.

**Book.** Chapter 1 §1.2.1 names the new pin; A.2.1 says the pin moved to v4.34.0 and then to
v4.34.1 and carries the new census; the chapter-2 census paragraph and A.1.3's row for
`Divisor.lean` describe the zero and pole divisors as Mathlib's positive and negative parts,
with no separate definitions and no pointwise maximum. Found in passing and fixed: chapter 1
§1.1 still said the Helton–Vinnikov theorem is taken as an assumption "until it is done"
(the sentence G7 missed). `make` clean with the four guards; pages 4, 28, 219, 231 and 232
rendered at 400 dpi and read.

**Notes.** `CLAUDE.md` and `README.md` name the pin; `.claude/commands.md` records the second
move, its procedure, and that the ban stands; `.claude/mathlib-pitfalls.md` says the three
definitions are gone and how their consumers read now, plus the `sum_of_support_subset` trap;
`.claude/helton-vinnikov.md` (M2 part 3, M3 part 4, and a paragraph after M5) and
`.claude/library-rules.md` (census, the `Divisor.lean` description) are updated;
`comparator/README.md` and `run.sh` carry the lean4export override. `formalization.yaml` names
none of the deleted declarations and not `exists_good_section`, and no field it states
changed, so it is untouched; its checker passes in both modes (see above).

**Census** (recomputed mechanically): 164 modules, 949 lemmas, 148 definitions — the ten
lemmas and three definitions deleted, nothing added.

Nothing committed.
