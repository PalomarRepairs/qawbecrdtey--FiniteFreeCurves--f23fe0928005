---
paths:
  - "ToMathlib/NumberTheory/FunctionField/**"
  - "ToMathlib/NumberTheory/FunctionField.lean"
  - "ToMathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean"
  - "ToMathlib/RingTheory/OrderOfVanishing/Noetherian.lean"
  - "ToMathlib/RingTheory/Valuation/Discrete/Basic.lean"
  - "ToMathlib/RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean"
  - "ToMathlib/RingTheory/IntegralClosure/IsIntegral/Basic.lean"
  - "ToMathlib/RingTheory/Algebraic/Basic.lean"
  - "ToMathlib/FieldTheory/IntermediateField/Adjoin/Defs.lean"
  - "ToMathlib/FieldTheory/SeparableDegree.lean"
  - "HeltonVinnikov/Hanselka.lean"
  - "papers/chapter-22/**"
  - "papers/chapter-23/**"
  - "papers/chapter-24/**"
---
# The Helton–Vinnikov subproject, 3: proving Theorem 4.1 — the plan and the places (M2)

## Proving Theorem 4.1: the programme begun in `records/20260922_013530` — **complete**

By the user's decision, the `sorry` was to be **proved**, not restated and not carried as an
explicit hypothesis — and it has been: the chain M1–M6, G0–G6 below (here and in `04`–`07`) is done, `FunctionField.isPicZeroDivisible`
is a theorem, the package has no `sorry`, and G7 (in `07-theorem-4-1-divisibility.md`) did the bookkeeping. The
sections below, here and in `04`–`07`, are the history of the programme, milestone by milestone, in the tense in which
they were written; where one says the `sorry` "is" something, read "was, at that milestone".
Two findings of the first session fix the shape of the work and must not be re-discovered:

- **Plaumann–Vinzant's "elementary approach" is not a substitute** (arXiv:1207.7047, JSC 57
  (2013)). It replaces the Riemann theta functions by plane intersection theory, but what it
  produces is a **Hermitian** representation — the case `heltonVinnikovHermitian` already
  proves unconditionally. The obstruction is real: with `A = diag γ` a Hermitian pencil is
  pinned by the principal minors of `B`, which fix `|B_ij|` and the *real parts* of the cyclic
  products `B_12 B_23 B_31`, and a real symmetric `B` with those minors exists only when the
  cyclic products are already real. That is "the class is a square, not merely a norm", so the
  Hermitian chain H1–H6 cannot be rerun to give the symmetric statement. **Do not look for a
  reduction of the real case to the Hermitian one.**
- **The Jacobian is not needed as a variety.** With `W = {(B, D) ∈ Sym^g X × Sym^{ng} X : D ∼ nB}`,
  every fibre of `pr₁` is `|nB| ≅ ℙ^{ng-g}` of constant dimension (`deg nB = ng ≥ 2g-1`, so
  Riemann–Roch is out of the special range), so `W` is irreducible projective of dimension
  `ng = dim Sym^{ng} X`; `pr₂` is proper, and **one** non-empty finite fibre forces its image to
  be everything, which is divisibility. So the deep input reduces to the finiteness of
  `Pic⁰(X)[n]` — an `n`-torsion class is a Kummer datum giving an unramified cyclic cover, and
  finite étale covers of a fixed curve do not deform. Milestones *as first planned*: M1 the
  generator reduction (done), M2 places and the two-chart projective model, M3 Riemann–Roch, M4
  symmetric powers and the dimension count, M5 assembly (the `sorry` becomes the finiteness
  statement), M6 discharging it, M7 bookkeeping. **The numbering was later reassigned** — M4
  became the Picard-to-class-group bridge, M5 the pin bump, M6 the feasibility spike, and the
  geometry became M7 = G0–G7 — so read the section headings below (here and in `04`–`07`), not this list. Continuing from `w = 0` was **tried and rejected**: there
  `h_0 = ∏(x - γ_i y)` is `n` concurrent lines, the representation variety is degenerate, and
  nothing can be continued out of it.

Mathlib v4.33.1 (and, in these respects, still v4.34.0 — see M6's audit, the last section of `07-theorem-4-1-divisibility.md`) has
`Morphisms/Proper.lean`, `AlgebraicCycle/Basic.lean`, `OrderOfVanishing.lean`,
`Group/Abelian.lean` (one lemma: a proper geometrically integral group scheme over a field is
commutative), `ProjectiveSpectrum/`, `Birational/`, `Morphisms/{Etale,Descent}.lean`; it has **no**
Picard group of a scheme, no genus, no Riemann–Roch, no symmetric powers of a scheme, no
Jacobian and no abelian varieties.

### M2, part 1 — the places, done (`records/20260922_013530`, follow-up)

**The plan's two-chart model is built, and it is not a scheme.** Six `ToMathlib/` modules, all
unconditional (`#print axioms` gives `[propext, Classical.choice, Quot.sound]`):

- `RingTheory/DedekindDomain/AdicValuation/Valuation.lean` — **the load-bearing statement, and
  it is pure ideal theory**: for a Dedekind domain `R` with fraction field `K`, the valuation
  subrings of `K` that contain `R` and are not `K` are **exactly** the
  `v.valuationSubringAtPrime K`, one for each height-one prime
  (`exists_valuationSubringAtPrime_eq`, `valuationSubringAtPrime_injective`, and the packaged
  `valuationSubringAtPrimeEquiv`), and each of them is a discrete valuation ring. The existence
  proof is three lines of Mathlib: contract the maximal ideal of `O` to `R`, note the
  contraction is nonzero (else every nonzero element of `R` is a unit of `O` and `O = K`), and
  use `ValuationSubring.eq_of_le_of_ne_top`, which says a valuation subring with
  `Ring.KrullDimLE 1` has no proper coarsening but `K`.
- `NumberTheory/FunctionField/Chart.lean` — `chart k t`, the elements of `F` integral over
  `k[t]`, as a `Subalgebra k F`. Dedekind with fraction field `F` when `t` is transcendental
  and `F` is finite and separable over `k⟮t⟯`. **The hypotheses are `FiniteDimensional ↥k⟮t⟯ F`
  and `Algebra.IsSeparable ↥k⟮t⟯ F` as instance arguments, not a function-field hypothesis on
  `F/k`** — they are what the proof uses, they are found automatically in characteristic zero
  for the separability, and Mathlib's own `FunctionField.finiteDimensional_of_adjoin_transcendental`
  supplies the first for every transcendental `t`. `isFractionRing_chart` needs no transcendence
  at all.
- `NumberTheory/FunctionField/Place.lean` — `Place k F`, a valuation subring of `F` containing
  the constants and `≠ ⊤` (a `structure` shaped like `IsDedekindDomain.HeightOneSpectrum`, with
  a `SetLike` instance and `toSubalgebra`). `equivHeightOneSpectrum` identifies the places
  containing a Dedekind chart with that chart's height-one primes;
  `chart_le_or_chart_inv_le` covers every place by the chart of `t` or of `t⁻¹`, because a
  valuation subring contains one of the two and both charts are integrally closed; hence
  `exists_isDedekindDomain_le` and `isDiscreteValuationRing`.
- Three small modules for what the proofs needed: `RingTheory/IntegralClosure/IsIntegral/Basic.lean`
  (`IsIntegral.of_algebraMap_comp_eq`, `IsIntegral.mono` — Mathlib has `tower_top` but nothing
  for two subalgebras), `RingTheory/Algebraic/Basic.lean` (`Transcendental.inv_iff`) and
  `FieldTheory/IntermediateField/Adjoin/Defs.lean` (`adjoin_simple_inv : k⟮x⁻¹⟯ = k⟮x⟯`, which
  is why the theorems need hypotheses on `t` only and not on `t⁻¹`).

**Design decisions to keep.** (i) A place is defined *intrinsically*, as a valuation subring, not
relative to a chart; Stichtenoth's `k ⊊ O ⊊ F` needs no strictness on the left, since `k` is not
a valuation subring of a larger `F`. (ii) **Superseded by part 2 below — do not act on it.** It read: no new "is a function
field" class was introduced, the theorems carrying the two instance hypotheses on `t` directly.
That is right for theorems and wrong for definitions, so part 2 added `Algebra.IsFunctionField`;
what still stands is that Mathlib's `FunctionField` (which needs a chosen `Algebra (RatFunc k) F`)
is not used. (iii) The chart is canonical,
`integralClosure (Algebra.adjoin k {t}) F`, so **no non-canonical `Algebra k[X] F` instance and
no `RatFunc` plumbing is needed anywhere** — the AKLB tower is
`Algebra.adjoin k {t} ⊆ k⟮t⟯ ⊆ F`, and its `IsFractionRing` and `IsScalarTower` are Mathlib's
scoped instances in `IntermediateField.algebraAdjoinAdjoin`. Do not rebuild this over `k[X]`.

### M2, part 2 — the order function and divisors, done (`records/20260922_013530`, second follow-up)

Four more `ToMathlib/` modules, all unconditional:

- `NumberTheory/FunctionField/Defs.lean` — **the class**. `Algebra.IsFunctionField k F` says
  that some transcendental `t : F` has `F` finite *and separable* over `k(t)`. This reverses
  part 1's decision (ii) not to introduce a class, and the reason is that `ord`, `div`, `deg`,
  `Pic` are all definitions of the *whole* function field: threading a chosen `t` through them
  would make them depend on data, and a junk-value `dif` on "is this place a DVR" would make
  every statement carry the discharge. A `Prop`-class is neither. Mathlib's `FunctionField` is
  still not used, for part 1's reason (it presupposes a chosen `Algebra (RatFunc k) F`), and
  `Algebra.IsFunctionField k (RatFunc k)` is an **instance**, so the class is not vacuous.
  Separability is in the class because Mathlib has **no Krull–Akizuki**, so
  `integralClosure.isDedekindDomain` is the only route to a Dedekind chart and it wants
  `Algebra.IsSeparable`; in characteristic zero instance search supplies it, but only once
  `FiniteDimensional` (or `Algebra.IsAlgebraic`) is already there — `CharZero k` alone is not
  enough.
- `RingTheory/OrderOfVanishing/Noetherian.lean` — **the order function, and it is Mathlib's**.
  Mathlib already has the order of vanishing: `Ring.ord R x = Module.length R (R⧸(x))`,
  `Ring.ordFrac R : K →*₀ ℤᵐ⁰` on the fraction field, and `AlgebraicGeometry.Scheme.ord`, which
  is `ordFrac` of a stalk read through `WithZero.unzeroD` into `ℤ`. `Ring.ordFracInt` is that
  same unwrapping at the ring level. **A first draft defined the order from
  `FractionalIdeal.count` instead and was thrown away**: it would have been a fourth
  presentation of the same notion. The rewrite was also *shorter*, because
  `Ring.ordFrac_eq_valuation_inv` and `IsDiscreteValuationRing.exists_lift_of_le_one` give
  `0 ≤ ordFracInt R x ↔ x ∈ (algebraMap R K).range` in four lines.
- `NumberTheory/FunctionField/Place.lean` (extended) — `Place.ord`, `Place.degree` (the degree
  of the residue field over the constants), the `Algebra k ↥p.asValuationSubring` instance, and
  `IsDiscreteValuationRing ↥p.asValuationSubring` as an **instance** under the class. The
  `ht`-parametrized versions are still there, renamed `…_of_transcendental`.
  The useful shape of the order is the pair `ord p x < 0 ↔ x ∉ p` and `0 < ord p x ↔ x⁻¹ ∉ p`;
  everything about zeros and poles goes through those two, not through a valuation.
- `NumberTheory/FunctionField/Divisor.lean` — finiteness of the support, `Divisor`, `divisor`,
  `principalDivisors`, `Divisor.deg`. The finiteness proof **needs no comparison of `ord` with
  an ideal multiplicity**: write `x = a/b` over a chart `B`; if `x ∉ O_v` then `b ∈ v.asIdeal`
  (else `b` is a unit of `O_v` and `x = a·b⁻¹ ∈ O_v`), and symmetrically for `x⁻¹`, so the
  support sits inside the primes dividing `(a)` or `(b)`, finite by `Ideal.finite_factors`. The
  one new Mathlib-level lemma this needs is
  `HeightOneSpectrum.inv_algebraMap_mem_valuationSubringAtPrime_iff` (added to
  `ToMathlib/RingTheory/DedekindDomain/AdicValuation/Valuation.lean`).
- `FieldTheory/SeparableDegree.lean` — the instance `Algebra.IsSeparable ↥(⊤ : IntermediateField
  F E) E`, which is what `Algebra.IsFunctionField k (RatFunc k)` needs after `RatFunc.adjoin_X`.

**One code-review finding declined on the record, do not re-raise without new evidence:** the
`@[simp]` on `HeightOneSpectrum.mem_valuationSubringAtPrime_iff`, which rewrites a subring
membership into `v.valuation K x ≤ 1` and is not confluent with the `@[simp]` lemmas about
`Place.asValuationSubring`. Mathlib marks the analogous `Valuation.mem_valuationSubring_iff`
`@[simp]`, so that is the upstream normal form and a `ToMathlib/` lemma should match it; the
attribute to reconsider, if it ever bites, is the one on this library's own `Place` wrapper.

### M2, part 3 — the degree of a principal divisor: **M2's mathematics is done**
(`records/20260922_013530`, third follow-up)

`FunctionField.deg_divisor` (Stichtenoth I.4.11) is proved, and with it M2's last theorem. Four
more `ToMathlib/` modules, all unconditional (`#print axioms` gives
`[propext, Classical.choice, Quot.sound]`):

- `RingTheory/Valuation/Discrete/Basic.lean` — **the missing comparison, in its right
  generality**: `Valuation.eq_of_valuationSubring_eq`, a *surjective* `ℤᵐ⁰`-valued valuation on
  a field is determined by its valuation subring. Mathlib's
  `Valuation.isEquiv_iff_valuationSubring` gets only to `IsEquiv`; the normalization is the
  content, and the proof is four lines of `WithZero.log`: both valuations are read additively,
  the hypothesis says they have the same nonnegative cone, dividing by a power of a
  `w₁`-uniformizer shows `w₂ = w₁ ^ c`, and surjectivity of `w₂` forces `c = 1`.
- `RingTheory/Valuation/Discrete/IsDiscreteValuationRing.lean` —
  `valuation_maximalIdeal_valuationSubringAtPrime`: the adic valuation of `R_v` *is* the
  `v`-adic valuation. **This is "localization does not change a multiplicity"**, and neither of
  the two routes the previous record recorded (`Associates.count`, `Module.length`) was needed:
  both valuations have valuation subring `R_v` — one by
  `valuationSubringAtPrime_eq_valuationSubring`, the other by
  `IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring` — and both are surjective, so
  the lemma above applies. It cannot live in `AdicValuation/Valuation.lean`, because
  `IsDiscreteValuationRing.maximalIdeal` is defined in the destination,
  `Valuation/Discrete/IsDiscreteValuationRing.lean`, which imports `AdicValuation/Valuation.lean`.
- `NumberTheory/FunctionField.lean` — `FiniteDimensional.adjoin_of_transcendental`: a function
  field of one variable is finite over **every** non-constant element. This is Mathlib's own
  `FunctionField.finiteDimensional_of_adjoin_transcendental` with the chosen rational subfield
  removed from the statement; Mathlib's proof goes through unchanged, so the merge costs
  nothing and Mathlib's lemma becomes the case `x = X`. It is what lets `deg_divisor` be stated
  for an arbitrary `x` rather than for the class's own separating element.
- `NumberTheory/FunctionField/RiemannRoch.lean` — the first step of M3, in `04-theorem-4-1-riemann-roch.md`.

`Chart.lean` gained the AKLB structure of a chart over its polynomial subring (the instances
`Algebra k[t] (chart k t)`, the scalar towers, `IsIntegralClosure`, `Algebra.IsIntegral` and
`FaithfulSMul` — instance search does not see through the definition of `chart`, so they are
restated), the *origin* `adjoinOrigin k t = (t) ⊆ k[t]` with its irreducibility, maximality and
`finrank k (k[t] ⧸ (t)) = 1`, and finiteness, freeness and `finrank k[t] (chart k t) =
[F : k(t)]` (`IsIntegralClosure.rank`). `Place.lean` gained `ord_add` (the ultrametric
inequality), `ord_ofHeightOneSpectrum` (the order *is* `-log` of the adic valuation),
`ord_ofHeightOneSpectrum_algebraMap`, `ord_pos_iff_mem_asIdeal` and
`degree_ofHeightOneSpectrum` (the degree of a place is the residue degree of the prime, by
`IsLocalization.AtPrime.equivQuotMaximalIdeal`).

**The proof of `deg_divisor` uses `Ideal.sum_ramification_inertia_eq_finrank`, not the Dedekind
`Ideal.sum_ramification_inertia` the plan named**: Mathlib's general form
(`RingTheory/RamificationInertia/Basic.lean`, for any finite flat extension of a domain) already
says `∑ e_q f_q = finrank R S`, which is exactly the count wanted, and `IsIntegralClosure.rank`
turns `finrank k[t] (chart k t)` into `[F : k(t)]`. The zeros of `t` are then put in bijection
with `(t).primesOver (chart k t)` — a place with `ord_p t > 0` contains `t`, hence contains the
whole chart, hence is one of its primes, and that prime lies over `(t)` because `(t)` is
maximal — with `e_q = ord` and `f_q = Place.degree`, the latter through
`finrank k (B ⧸ q) = finrank k (k[t] ⧸ (t)) · finrank (k[t] ⧸ (t)) (B ⧸ q)` and
`finrank k (k[t] ⧸ (t)) = 1`. The poles are the zeros of `t⁻¹` and `k⟮t⁻¹⟯ = k⟮t⟯`, so the two
counts are the same number and cancel. **No separate treatment of the pole divisor is needed**,
which is what Stichtenoth's I.4.11 spends its length on.

`deg_divisor` is stated with `[CharZero k]`; `deg_divisor_of_transcendental` is the general form,
with `FiniteDimensional ↥k⟮x⟯ F` (free, by the new lemma) and `Algebra.IsSeparable ↥k⟮x⟯ F` (free
in characteristic zero, otherwise F. K. Schmidt's theorem or Krull–Akizuki, neither in Mathlib)
as instance hypotheses. Constants are handled separately by `divisor_eq_zero_of_isAlgebraic`: an
algebraic element and its inverse are integral over `k`, so they lie in every place.
