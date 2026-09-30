---
paths:
  - "ToMathlib/RingTheory/KrullDimension/Maximal.lean"
  - "ToMathlib/RingTheory/KrullDimension/Unramified.lean"
  - "ToMathlib/RingTheory/Derivation/Flow.lean"
  - "ToMathlib/RingTheory/Derivation/Basic.lean"
  - "ToMathlib/RingTheory/TensorProduct/DualNumber.lean"
  - "ToMathlib/RingTheory/TensorProduct/UniversalSection.lean"
  - "ToMathlib/Algebra/DualNumber.lean"
  - "ToMathlib/RingTheory/Kaehler/DualNumber.lean"
  - "ToMathlib/Algebra/Module/SpanRank.lean"
  - "ToMathlib/RingTheory/Localization/Away/Basic.lean"
  - "ToMathlib/RingTheory/Spectrum/Prime/FreeLocus.lean"
  - "ToMathlib/LinearAlgebra/Dual/Lemmas.lean"
  - "ToMathlib/FieldTheory/IsAlgClosed/Basic.lean"
  - "ToMathlib/NumberTheory/FunctionField/GeneralDivisor.lean"
  - "ToMathlib/NumberTheory/FunctionField/Rigidity.lean"
  - "ToMathlib/NumberTheory/FunctionField/LocalModel.lean"
  - "ToMathlib/NumberTheory/FunctionField/Dominance.lean"
  - "ToMathlib/NumberTheory/FunctionField/Divisible.lean"
  - "ToMathlib/NumberTheory/FunctionField/Divisible/Real.lean"
  - "ToMathlib/NumberTheory/FunctionField/Defs.lean"
  - "ToMathlib/NumberTheory/FunctionField/Place.lean"
  - "ToMathlib/NumberTheory/FunctionField/Divisor.lean"
  - "ToMathlib/NumberTheory/FunctionField/Picard.lean"
  - "HeltonVinnikov/Hanselka.lean"
  - "papers/chapter-22/**"
  - "papers/chapter-23/**"
  - "papers/chapter-24/**"
---
# The Helton–Vinnikov subproject, 7: proving Theorem 4.1 — the divisibility (G5–G7), and M6's audit

### G5, first half (a–d) — full height, Kähler dominance, the σ-lemma, the good point: **done** (`records/20260922_013530`, twentieth follow-up)

Five new `ToMathlib/` modules and three extended ones, about 850 lines, all unconditional
(`#print axioms` on the twenty headline declarations gives `[propext, Classical.choice, Quot.sound]`).
G5e — the local model and the rigidity computation — is the other half; it is done too (next
section). Five things to keep.

- **Full height is Noether normalization plus going down, and Mathlib has both halves**
  (`RingTheory/KrullDimension/Maximal.lean`): `Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown`
  (Matsumura 13.B) with the `Algebra.HasGoingDown` instance for an integral extension of the UFD
  `k[X₁..X_d]`, the last summand zero by incomparability, and `height = d` for maximal ideals of
  the polynomial ring by induction through `Polynomial.height_eq_height_add_one`. The
  dimension-count corollary is **Krull's bound at a maximal ideal**
  (`Ideal.exists_mem_minimalPrimes_le_and_le_ringKrullDim_quotient`): if `I ≤ 𝔪` needs `c`
  generators in `R_𝔪`, some component of `V(I)` through `𝔪` has dimension `≥ dim R - c`. It
  keeps the number of generators *local*, which is what a locally free universal divisor gives.
  The tensor-product route (chains in `A ⊗ B` from chains in the factors) was designed and
  rejected as longer.
- **Dominance from one point needs no fibre-dimension theory**
  (`RingTheory/KrullDimension/Unramified.lean`), exactly as the audit predicted: `κ(w) ⊗ Ω[B⁄A] = 0`
  at one *prime* `w` (maximality is not used) makes `Frac B` formally unramified over `A`
  (support of a finite module closed under specialization; `Ω` localizes), hence algebraic over
  `A` (`Algebra.FormallyUnramified.finite_of_free` over `Frac A`), hence `dim B = dim (image of A)`
  by G1's `ringKrullDim_eq_add_trdeg`, and `dim A ≤ dim B` forces the kernel to vanish
  (`ringKrullDim_quotient_succ_le_of_ne_bot`). The middle step is stated for an abstract subring.
- **The σ-lemma is the flow of a derivation, developed for a general square-zero element**
  (`RingTheory/Derivation/Flow.lean`, `RingTheory/TensorProduct/DualNumber.lean`, and the sections
  `Flow`/`DualNumber` of `TensorProduct/PointIdeal.lean`): `a ↦ 1 ⊗ a + ε ⊗ δ a` is an
  automorphism of `R ⊗[k] O` with inverse the flow of `-δ`, a point moved to first order in the
  direction `x ∘ δ` is the constant point composed with the flow, so
  `pointIdeal xε = comap (flow δ) (𝔪ₓ (R ⊗ O))`, products and powers follow through the inverse
  flow, and at `R = k[ε]`: `1 ⊗ h + ε ⊗ η ∈ ∏ pointIdeal(xεᵢ)^{eᵢ} ↔ h ∈ ∏ 𝔪ᵢ^{eᵢ} ∧ η + δ h ∈ ∏ 𝔪ᵢ^{eᵢ}`.
  **`DualNumber k` is an instance diamond** (`TrivSqZeroExt.semiring` against
  `CommSemiring.toSemiring TrivSqZeroExt.commSemiring`): `IsScalarTower k k[ε] k[ε]` is not found
  (now an instance in `ToMathlib/Algebra/DualNumber.lean`), `smul` lemmas do not fire on
  `k[ε] ⊗[k] O`, and
  `Ideal.map_mul`/`mapHom` fail for maps into it while `Ideal.map`/`comap` work — so keep the dual
  numbers to the last decoding step, and do everything else over an abstract `R`. G5e must do the
  same: its `k[ε]`-points should be handled as `R`-points of a general `R` wherever possible.
- **The good point is Riemann–Roch alone** (`NumberTheory/FunctionField/GeneralDivisor.lean`):
  `exists_injective_riemannRochDim_sumPlaces_eq_one` gives, off any finite set, `g` distinct
  places whose sum has `ℓ = 1`, one place at a time — if every admissible `p` had
  `L(E) ⊊ L(E + p)` then `2g` of them would give `ℓ(E + ∑ pᵢ) ≥ 2g + 1` against the sharp value
  `deg E + 2g + 1 - g ≤ 2g`. Needed on the way: **a function field of one variable in
  characteristic zero has infinitely many places** (`Place.instInfinite`, the zeros of `t - a`),
  `ℓ(E + ∑ pᵢ) ≥ ℓ(E) + N` for `N` distinct places at which the space grows
  (`riemannRochDim_add_sumPlaces_ge`), and `sumPlaces` moved down from `Incidence.lean` to
  `Divisor.lean` (one universe there, `Type*` here).
- **G5e built what the spike asked for, with the changes recorded in the next section.**

### G5e — the local model, the rigidity and the dominance: **done, and G5 is complete** (`records/20260922_013530`, twenty-first follow-up)

Ten new `ToMathlib/` modules (2 086 lines) and thirteen extended ones, all unconditional
(`#print axioms` on thirty-two declarations gives `[propext, Classical.choice, Quot.sound]`).
**The theorem is `FunctionField.exists_isIncidence`** (`NumberTheory/FunctionField/Dominance.lean`):
for `A = nB₀ + R₀` with `B₀`, `R₀` disjoint sums of `g` distinct places of `ℓ = 1`, `n ≥ 2`, and
**every** `ng`-tuple `d` of places there are `b, r` with `nB + R ∼ A ∼ R + D` — the projection of
the incidence reaches every closed point of `X^{ng}`, whence `D ∼ nB`. Seven things to keep.

- **The local lemma is where the `n` comes out as a factor** (`NumberTheory/FunctionField/Rigidity.lean`,
  `le_ord_and_iff_of_le_ord`): at a `k`-point `x` of the chart with uniformizer `π`, if `y` has
  order `e ≥ 1` and `z y + δ y` vanishes to order `e` then `z` has at most a simple pole at `x`,
  and it is regular there iff `x(δ π) = 0` — since `y ≡ a π^e mod 𝔪^{e+1}` gives
  `δ y ≡ e a π^{e-1} δπ mod 𝔪^e` (`Derivation.mem_pow_of_mem_pow_succ`, the cotangent line
  `span {π} ⊔ P² = P` and `P^e ≤ (π^e) ⊔ P^{e+1}` in `DedekindDomain/Ideal/Lemmas.lean`). The
  hypothesis is in `poleSpace` form because `ord 0 = 0` makes the order form false at `z = 0`.
  **`rigidity`** then runs G0a's computation in `F`: `η'` regular on `D₀` puts `η'/f₀ ∈ L(R₀) = k`,
  the tangent vectors at `r₀` vanish, `η` has at most simple poles on `B₀` so `η ∈ L(B₀) = k`, and
  the tangent vectors at `b₀` vanish because `n ≠ 0`.
- **First-order points are derivations into the residue field, and the cotangent criterion is
  stated for first-order points** (`RingTheory/Kaehler/DualNumber.lean`):
  `subsingleton_residueField_tensorProduct_kaehler_of_forall_algHom_eq` says `κ(z) ⊗ Ω[B⁄A] = 0`
  at a `k`-point `z` as soon as every `ζ : B →ₐ[k] k[ε]` over `z` constant on `A` is the constant
  point; derivations with prescribed tangent values at finitely many points come from the
  projectivity of `Ω` (`Derivation.exists_compDer_eq`, `Module.projective_lifting_property`) and
  a function that is `1` at one point and `0` at the others.
- **The local model is Mathlib-general** (`RingTheory/TensorProduct/UniversalSection.lean`): over
  `S[Xⱼ]` the universal section `∑ Xⱼ ⊗ βⱼ` of a space `V → O` of functions evaluates on a
  **free** universal divisor to `m` coordinates (`sectionIdeal`), the chart `λ(u) = 1` is one more
  equation (`chartIdeal`), the points over **any** `k`-algebra `T` are "the section at `ζ` lies in
  the universal divisor at `ζ`" (`sectionIdeal_le_ker_iff`, which reads `k`-points and `k[ε]`-points
  alike), and the incidence of two conditions has `≤ m₁ + m₂ + 2` generators, so Krull's bound
  gives a component through any `k`-point of dimension `≥ dim S + #vars - (m₁ + m₂ + 2)`.
  Freeness is bought by localizing at one element per divisor
  (`RingTheory/Spectrum/Prime/FreeLocus.lean`, `exists_notMem_and_nonempty_basis_localizationAway` in
  `DedekindDomain/PointIdeal.lean`); the dimension survives (`ringKrullDim_localizationAway`).
- **The dominance theorem is stated over an abstract neighbourhood**
  (`exists_mem_minimalPrimes_incidenceIdeal_and_comap_eq_bot`): a finitely generated domain `S'`
  of dimension `2g + ng` with coordinate points `x'ᵢ`, the `k`-point `w'` of the good point, the map
  `ρ'` of the `d`-coordinates, two bases, two normalising functionals, and the one hypothesis that
  maps `S' → k[ε]` are determined by their restrictions to the `x'ᵢ`. Its instantiation on the
  two-step localization of `O^{⊗(g+g+ng)}` (`chartPowLeft_bot_mem_image_closure_tuplePoints`)
  carries all the plumbing and none of the mathematics — keep that split.
- **No irreducibility of `X^{ng}` is needed** (G4b had left it open): the chart `D₊(t)^{ng}` is
  chosen **after** the target `d`, with `t` vanishing at none of the places of `b₀, r₀, d₀, d`
  (`exists_forall_ord_eq_neg`); every point of the chart specialises from its generic point
  (`mem_closure_chartPowLeft_bot`), the generic point lies in the closed set
  `pr(closure(incidence))`, and `exists_mem_tuplePoints_of_mem_image_closure` finishes. The zero
  locus of the component goes into the closure of the incidence because a zero locus in a
  Jacobson space is the closure of its closed points, which are `k`-points
  (`image_zeroLocus_subset_closure_tuplePoints`).
- **What G6 must still supply**: `b₀`, `r₀` from `exists_injective_riemannRochDim_sumPlaces_eq_one`
  twice (the second avoiding the first) — `f₀` and `d₀` it does **not** have to supply, since
  `exists_isIncidence` calls `exists_good_section` itself —, the reduction of a class of degree
  zero to one of degree `ng` (add `n` times a place of degree one, apply `exists_isIncidence`,
  subtract), the cases **`g = 0`** (excluded by `hA : 2g + 1 ≤ deg A` for `A = nB₀ + R₀`; there
  every class of degree zero is principal by Riemann–Roch) and `n = 1`, and **a change of
  universe**: `exists_isIncidence` (like all of `Incidence.lean`, `LocalModel.lean`,
  `Rigidity.lean` and `Dominance.lean`) takes `k F : Type u` in one universe, because `Spec ↧k`
  and `Proj R(A)` have to be schemes of one universe, while `isPicZeroDivisible` quantifies over
  `k F : Type*` independently — so G6 has to transport the statement, e.g. along the copy
  `(algebraMap k F).range ≃ k` of the constants inside `F`.
- **Two traps that cost the most time, both in
  `.claude/mathlib-pitfalls/09-dominance-and-divisibility.md`**: `set` of a type or
  a term that occurs in the types of existing hypotheses shadows them and makes elaboration
  diverge (a `local notation` mentioning section variables is the clean substitute, here
  `ModelRing[S']`), and rewriting backwards with a lemma whose proof argument depends on the
  rewritten term (`rw [← algHomOfNeZero_comp w hw]`) is "motive is not type correct" — compose
  forward.

### G6 — the divisibility: **done, and the `sorry` is gone** (`records/20260922_013530`, twenty-second follow-up)

Two new `ToMathlib/` modules (`NumberTheory/FunctionField/Divisible.lean`,
`FieldTheory/IsAlgClosed/Basic.lean`) and five extended ones (`Defs.lean`, `Place.lean`,
`Divisor.lean`, `Picard.lean`, `GeneralDivisor.lean`), about 330 lines, all unconditional.
**The theorem is `FunctionField.isPicZeroDivisible (k F : Type*)`**, for `k` and `F` in
arbitrary universes; `HeltonVinnikov.isPicZeroDivisible` is **deleted** (it would have been a
verbatim alias) and `classGroup_exists_pow_eq` applies the `ToMathlib` theorem directly (since
the code review after G7 it is itself in `ToMathlib/`, as `ClassGroup.exists_pow_eq_of_isAlgClosed`).
`#print axioms FiniteFree.exists_symm_pencil` gives `[propext, Classical.choice, Quot.sound]`,
and so does every headline theorem; `grep -w sorry` finds no term in the package. Five things to
keep.

- **The count at the level of classes** (`exists_nsmul_mk_sumPlaces_eq`): for `n ≥ 2`, `g ≥ 1`
  and `D ≥ 0` of degree `ng`, take `b₀`, `r₀` from the good-point lemma twice (the second
  avoiding `Set.range b₀`), `A = nB₀ + R₀` — `deg A = ng + g ≥ 2g + 1` is `nlinarith` from
  `n ≥ 2`, `g ≥ 1` — write `D = sumPlaces d` (`exists_sumPlaces_eq`), and `exists_isIncidence`
  gives `nB + R ∼ A ∼ R + D`, so `n • [B] = [D]` by cancelling `[R]`. The good-point lemma
  `exists_injective_riemannRochDim_sumPlaces_eq_one` was **generalized** from `Fin (genus).toNat`
  to `Fin g` for every `(g : ℤ) ≤ genus` — its `suffices` already proved that — which spares every
  consumer a `Fin.cast`.
- **The reduction** (`isPicZeroDivisible_aux`, private, `k F : Type u`): `n = 1` is `one_nsmul`;
  genus zero is `Pic.exists_nonneg_mk_eq` (a class of degree `≥ g` contains an effective divisor,
  Riemann's inequality) at degree zero, where the effective divisor is `0`; otherwise shift by
  `(ng) • [p]` for any place `p` (degree one), take an effective representative of degree `ng`,
  count, and shift back: `c = n • ([B] - g • [p])`.
- **The change of universe is along `⊥ : IntermediateField k F`**, the copy of `k` inside `F`,
  which lives in the universe of `F`: `IntermediateField.isAlgClosed_bot` (from the
  universe-free `IsAlgClosed.of_ringEquiv'`), `CharZero ↥⊥` (Mathlib's instance),
  `Algebra.IsFunctionField.bot` (the separating element stays transcendental by
  `Transcendental.ringHom_of_comp_eq`, and `⊥⟮t⟯ = k⟮t⟯` by `restrictScalars_adjoin_eq_sup`), and
  then **the places, divisors and Picard group of `F` do not see the presentation of the
  constants**: for `[Algebra k k'] [IsScalarTower k k' F]` with `algebraMap k k'` onto,
  `Place.equivOfSurjective : Place k F ≃ Place k' F` preserves the valuation subring (hence
  `ord`, by `rfl`), `Divisor.congr` is `Finsupp.domCongr` of it (compatible with `divisor`,
  `principalDivisors` and, over algebraically closed constants, `deg`), `Pic.congr` is
  `QuotientAddGroup.congr`, and `isPicZeroDivisible_iff_of_surjective` transports the
  divisibility both ways. The alternative — `ULift` both fields — was rejected: it needs an
  `Algebra (ULift k) (ULift F)` and a transport of everything along a ring isomorphism of `F`,
  where the `⊥` route keeps `F` fixed.
- **In Mathlib's vocabulary** the theorem is the instance `Pic0.instDivisibleBy : DivisibleBy
  ↥(Pic0 k F) ℕ`, from `divisibleByOfSMulRightSurj` and `deg_eq_zero_of_nsmul_eq` (the root of a
  class of degree zero has degree zero).
- **Bookkeeping left to G7**, and done there (next section): the book's assumption boxes, the
  comparator's second config, and the passages of these notes, the book and the Lean docstrings
  that still described the `sorry` as open.

### G7 — the bookkeeping: **done** (`records/20260922_013530`, twenty-third follow-up)

No Lean statement or proof changed; the census is unchanged at 163 / 957 / 151 (the code
review after G7 deleted `Module.exists_dual_apply_eq_one`, a restatement of Mathlib's
`Module.Projective.exists_dual_eq_one`, which brought it to 163 / 956 / 151). What changed:

- **The book.** The Helton–Vinnikov assumption box of chapter 14 §2.1 is a milestone box now,
  `ms:hv-thm` (`HeltonVinnikov/Statement.lean`, `\statusdonesessions`), on the model of
  `ms:walsh-thm` and `ms:fujie-thm`; `ms:hv-hanselka` lost its orange `colback`/`colframe` and,
  like `ms:hv-classgroup` and `ms:defect`, has a `\statusdonesessions` line in place of
  `\statusreduced`; no box uses `\statusreduced` or `\statusassumed` any more (the macros stay
  in `preamble.tex`, unused, for the next assumption if there is one), and the only orange box
  left is chapter 1's policy box. The dependency figure's Helton–Vinnikov node is blue. The
  prose that called the `sorry` open — chapter 14 §1, §2.1, §2.3, §2.4, §3.4 (opening, both
  boxes, the closing narrative), §3.5, chapter 15 §1.3 (opening, "What was left", "The route that
  was taken instead", the close), chapter 13 §2.3, chapter 1 §2.3, §2.4, §3.1, §4.3, chapter 3
  §4.3's table, chapter 2's ninth step, chapter 7 §3's leannote, A.1.2's row H, A.1.3's rows for
  `Statement.lean`, `ClassGroup.lean` and the comparator files, and A.2.1's status paragraph and
  five rows — is in the past tense, and the displayed statement of the divisibility in §3.4 is
  the actual `FunctionField.isPicZeroDivisible`. **Rule followed:** a discharged assumption's
  history stays in the book, in the past tense, because the records it cites are still the place
  where the reasoning lives; nothing was deleted. (All of this is the previous edition, now
  frozen in `papers/old/`; the current book tells no history — `.claude/book.md`.)
- **The comparator.** `Comparator.theorem_1_1_eq_9_symmetric` is in `comparator/config.json`,
  which now names sixteen results; `comparator/config-assumption.json` is deleted, and
  `run.sh`, `comparator/README.md`, the two module docstrings, `README.md`, `.claude/comparator.md`
  and `.claude/commands.md` say so. `./comparator/run.sh` passes on the sixteen (`Your solution is
  okay!`, kernel replay accepted) with `propext`, `Quot.sound`, `Classical.choice` permitted.
- **The notes and the Lean docstrings.** The opening paragraph of these notes, their
  Hanselka.lean description, their H-chain remarks and the heading of the programme; the
  chapter-6 axiom count now in `.claude/chapter-status/01-chapters-4-to-7.md`; `CLAUDE.md`'s table row; and three docstrings that still spoke in the
  present tense — `exists_symm_pencil` in `Curve/Defect.lean`, the module docstring of
  `Curve/Stam.lean` (two places) and of `HeltonVinnikov/HermitianStatement.lean`.

### After G7: the code review, and the two changes it left to the user (`records/20260922_013530`, twenty-fourth and twenty-fifth follow-ups)

The code review of the whole project found no proof defect; its fixes are listed in the record.
It left two changes to the user, who asked for both. Census after them: **164 / 959 / 151**.

- **The class-group forms of Theorem 4.1 are in `ToMathlib/`.** Once proved,
  `classGroup_exists_pow_eq` and `classGroup_exists_pow_eq_of_isSquare_neg_one` were statements
  about Mathlib's own objects sitting in `HeltonVinnikov/Hanselka.lean`, against the placement
  rule. They are now `ClassGroup.exists_pow_eq_of_isAlgClosed`, beside
  `FunctionField.isPicZeroDivisible` in `NumberTheory/FunctionField/Divisible.lean` (which now
  imports `ClassGroup.lean`), and `ClassGroup.exists_pow_eq_of_isSquare_neg_one` in the new
  `NumberTheory/FunctionField/Divisible/Real.lean`, a file of its own so that the function-field
  files do not import `Mathlib/Analysis/Complex/Polynomial/Basic.lean`. `Hanselka.lean` keeps the
  `Complexification` section, `classGroupDivisible` and `hanselka`. No alias was left behind.
- **The change of constants needs no algebraically closed constants.** `Divisor.deg_congr` and
  `Pic.deg_congr`, and with them `isPicZeroDivisible_iff_of_surjective`, carried
  `[IsAlgClosed k] [IsAlgClosed k']` because their proofs read every degree as one.
  `Place.degree_equivOfSurjective` removes the need: a ring map out of a field is injective, so
  `k → k'` is bijective, and Mathlib's `Algebra.finrank_eq_of_equiv_equiv` gives the residue
  field the same dimension over both. `Divisor.deg_congr` now assumes only the scalar tower, not
  even that `F` is a function field. The trap this hit is in
  `.claude/mathlib-pitfalls/09-dominance-and-divisibility.md`.

### M6's audit itself, kept for reference (the "M6" section of `05-theorem-4-1-dimension-and-curve.md` points here)

**The obstruction is one thing, not seven.** Fixing the divisor class and varying it are the only
two positions, and each has a price. *Fix the class* and the keystone becomes: inside
`Sym^{ng} X` (dimension `ng`) the linear system `|D|` has dimension `ng-g` and the locus of
`n`-th multiples `nB` has dimension `g`, so the intersection has **expected dimension zero** and
its non-emptiness is an **intersection number**, namely `n^{2g} = #Pic⁰[n]` — Poincaré's formula,
the cohomology of the Jacobian. (For `n=2`, `g=1`: two curves on the surface `Sym²X` meeting in
four points, `#E[2]`.) *Vary the class* — the plan's incidence variety
`W = {(B,D) : D ∼ nB}` — and no intersection number appears, because `pr₂` is then a map between
varieties of the same dimension `ng` and surjectivity follows from properness plus one finite
fibre; but `W` must be **closed in the product**, which is upper semicontinuity of `h⁰`, i.e.
the family. There is no third position.

**The three candidates, tested.** (1) *Ordinary powers instead of symmetric powers* addresses the
wrong obstruction: closedness of `W` is a statement about the family, not about the ambient
space, so it is unchanged by the swap — and the swap costs the irreducibility of `W`, the
preimage of an irreducible set under a quotient by a finite group being equidimensional but
usually reducible (`{p₀+x} ⊆ Sym²X` pulls back to `({p₀}×X) ∪ (X×{p₀})`). Quotients are in any
case the cheapest part: **the symmetric power of an *affine* scheme is `Spec ((A^{⊗d})^{S_d})`**
and needs no quotient-scheme theory (`Algebra.IsInvariant` and `PiTensorProduct` are both in
Mathlib; only Noether's finiteness of invariants and the gluing are missing). (2) *Fixed-class
linear systems* is the dead end above. In elementary form the statement is worth knowing, since
it needs no `Pic` quotient and no scheme and is expressible in this library's own vocabulary:
*for `D` effective of degree `ng`, some `h ≠ 0` in `L(D)` has `div h + D` an `n`-th multiple in
the monoid of effective divisors.* (3) *Building the family by hand* needs a base that does not
exist, and in coordinates reduces to the same semicontinuity. **A fourth route was checked and is
also blocked**: the application only needs the class group of an *affine* chart, where Chevalley
would replace properness, but the two-step "constructible dense subset of a group" argument needs
to translate a linear system by a *generic* class, which is a dimension count over the Picard
variety. Do not try the affine shortcut again.

**The substrate at v4.34.0.** Present: `Scheme.Hom.isClosedMap` from `UniversallyClosed`, and
`IsProper (Proj.toSpecZero 𝒜)` for `Algebra.FiniteType (𝒜 0) A`. Absent: **any** dimension of a
scheme (`topologicalKrullDim` has ten lemmas; `Algebra.trdeg` is never compared with
`ringKrullDim`; no dimension of a product, no fibre-dimension theorem, no semicontinuity
anywhere in the 49 571 lines of `Mathlib/AlgebraicGeometry/`), `ℙⁿ`, any curve as a projective
scheme (`Scheme.GlueData` has no binary helper and no worked example), symmetric powers of
schemes, and the family. **Correct one earlier claim**: "coherent sheaves do not exist" is too
strong — `X.Modules = SheafOfModules X.ringCatSheaf`, `SheafOfModules.IsQuasicoherent`,
`IsLocallyFree` and `M.tilde` all exist; what does not exist is a single theorem computing with
them, an invertible sheaf, `O(D)`, cohomology, `h⁰` or base change.

**Cost, calibrated.** Seven missing pieces, 10 000–23 500 lines of new general-purpose algebraic
geometry — a quarter to a half of Mathlib's entire `AlgebraicGeometry/`, none of it specific to
this problem.

**What M3 bought.** `riemannRochDim_eq_of_le_deg`, the sharp `ℓ(D) = deg D + 1 - g` for
`deg D ≥ 2g-1`, is exactly what makes the fibres of `pr₁` equidimensional, and it is the one
keystone input that is in place. The function-field development — 11 modules, 3 284 lines, 201
lemmas, 42 definitions, a third of `ToMathlib`'s lemmas — stands on its own: **Mathlib has no
Riemann–Roch of any kind**. The productive successor to M7 is upstreaming
`ToMathlib/NumberTheory/FunctionField/`, not more geometry — but **the user ruled while planning
M5 that Riemann–Roch is not to be prepared for upstream now**, so that is a recommendation to be
reopened with them, not a milestone to start.
