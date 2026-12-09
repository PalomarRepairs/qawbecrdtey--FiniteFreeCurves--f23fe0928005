---
paths:
  - "ToMathlib/RingTheory/KrullDimension/Integral.lean"
  - "ToMathlib/RingTheory/KrullDimension/TranscendenceDegree.lean"
  - "ToMathlib/RingTheory/KrullDimension/NonZeroDivisors.lean"
  - "ToMathlib/RingTheory/AlgebraicIndependent/TranscendenceBasis.lean"
  - "ToMathlib/Algebra/DirectSum/Module.lean"
  - "ToMathlib/Algebra/DirectSum/Internal.lean"
  - "ToMathlib/NumberTheory/FunctionField/Affine.lean"
  - "ToMathlib/NumberTheory/FunctionField/BasePointFree.lean"
  - "ToMathlib/NumberTheory/FunctionField/SectionRing.lean"
  - "ToMathlib/NumberTheory/FunctionField/Proj.lean"
  - "ToMathlib/NumberTheory/FunctionField/Incidence.lean"
  - "ToMathlib/NumberTheory/FunctionField/Dominance.lean"
---
# The Helton–Vinnikov subproject, 5: proving Theorem 4.1 — the verdict, the curve, the spike (M5–S)

### M5 — **done**: the pin moved to Mathlib v4.34.0 (`records/20260922_013530`, ninth follow-up)

(Since then it moved to v4.34.1, v4.35.0 and v4.36.0; the current pin is in `.claude/commands.md`.)

The one authorised `lake update` has been used and is spent (`.claude/commands.md`). The pin
moved from `v4.33.1` to **`v4.34.0`** — the most recent stable release, tagged 2026-09-15 — in
one session, at the cost of **eight compile failures** across thirty-three thousand lines, which
arrived in four waves, each unblocked by the previous one. Everything else was a deprecation
warning: Lean core's `if_pos`/`if_neg`/`dif_pos`/`dif_neg`/`if_true` became
`ite_eq_left`/`ite_eq_right`/`dite_eq_left`/`dite_eq_right`/`ite_true` (122 occurrences, 26
files), and `Mathlib.Data.Real.Basic` became `Mathlib.Basic.Real.Basic`. Mathlib's new top-level
`Mathlib/Basic/` folder also moved `Logic/Nontrivial/` into it, so
`ToMathlib/Logic/Nontrivial/Basic.lean` is now `ToMathlib/Basic/Nontrivial/Basic.lean`. Every
rename is in the record; those still worth knowing are in `.claude/mathlib-pitfalls/06-pin-moves.md`.

**Nothing changed meaning.** Of the 159 Mathlib modules this repository imports directly, nine
have a changed `def`/`structure` line in the v4.33.1..v4.34.0 diff and all nine are additions,
an attribute or the deletion of deprecated aliases; none of the Mathlib constants the
comparator's statements mention is touched anywhere in the diff. `#print axioms` gives the same
score as before — `sorryAx` reaches `exists_symm_pencil` and `exists_represents_and_eigenbasis`
and nothing else — and the comparator re-certifies the fifteen unconditional results from a
fresh text export. One statement got strictly *stronger*: five of
`FractionalIdeal.IsNarrowSquare`'s lemmas shed `[IsDedekindDomain A]`, which the newly stricter
`unusedSectionVars` linter pointed out.

**A second move, `v4.34.0` → `v4.34.1`, on 2026-09-27** (twenty-eighth follow-up), by the
user's instruction to use the most recent Mathlib. A patch release: Mathlib's sources are
identical (its one commit is the toolchain line), Lean 4.34.1 is three runtime fixes, and no
source of this repository changed. Details in that record.

### M6 — **done; verdict NO-GO, and the user reopened M7 anyway** (`records/20260922_013530`)

The feasibility spike audited the keystone against the pinned Mathlib and tested the three
reformulations that might have avoided the family of Riemann–Roch spaces. Its verdict was that
M7 as then specified was a different project, not a hard milestone. **The user read that verdict
and chose to continue**, so M7 is reopened as the chain **G0–G7** in
`~/.claude/plans/let-s-remove-the-sorry-expressive-dongarra.md`, rearchitected around three
simplifications: the **section ring** `⊕_m L(mA)` (the curve is `Proj` of something M3 already
built — no gluing, no `ℙⁿ`, and properness free from Mathlib), the **fixed-space trick**
`L(A-E) ⊆ L(A)` (the family becomes a map to a Grassmannian — no coherent sheaves, no
semicontinuity), and **ring-level dimension theory** (Mathlib already has Chevalley for rings;
only `ringKrullDim = trdeg` is missing). **Do not re-offer the off-ramp.** The audit itself,
which stands and is not to be re-derived, is the last section of
`07-theorem-4-1-divisibility.md`.

**G0a is done and returned GO**, and it removed the second keystone. M6 said the dimension count
needs one non-empty *finite* fibre of `pr₂`, i.e. the finiteness of `Pic⁰[n]`, for which every
published proof uses the Jacobian as an abelian variety. **That input is not needed**: finiteness
at *one point* suffices, and it is a first-order statement. With `B₀ = p₁+…+p_g` reduced of degree
`g` and `ℓ(B₀) = 1`, a family `B_t` with `nB_t ∼ nB₀` has `f_t ∈ L(nB₀)` — a *fixed* space, since
`div f_t + nB₀ = nB_t ≥ 0` — and locally `f_t = ((z-a_i(t))/z)^n h_t`, so
`u = (d/dt)f_t|_0 = -nα_i/z + regular`: **the `n` comes out as a factor, not as a pole order**, so
`u ∈ L(B₀) = k`, so `nα_i = 0`, so `α_i = 0` in characteristic zero. Hence zero tangent space at
one point, hence (by upper semicontinuity of fibre dimension) a finite generic fibre and
`dim pr₂(W) = ng`. `B₀` **must be reduced** — a splitting multiplicity-`m` point gives only
`Σ_j m_{ij}α_{ij} = 0` — and such a `B₀` exists by `ℓ(B₀)=1 ⟺ i(B₀)=0` plus a one-point-at-a-time
construction using that the adeles split over distinct places. **A consequence reverses M6**:
ordinary powers are now *wanted*, since a first-order deformation of a point of `X^g` is `g` pairs
(place, tangent vector) with the tangent vector `𝔪_p/𝔪_p²` from the DVR the library already has;
so the incidence variety is `W ⊆ X^g × Sym^{ng}X` and only the target needs a symmetric power.
**Three routes were tested and are not needed** — the Riemann–Hurwitz bound on `n`-divisible
members of a pencil (correct, but it does not promote past a pencil), the logarithmic derivative
(injective in characteristic zero, but its target is an extension of `Pic⁰` by `H⁰(Ω)` and gives
nothing new), and finiteness of `Pic⁰[n]` itself, cleanest as
`Pic⁰[n] ≅ {f : every valuation of f is divisible by n}/(F^*)^n`. Do not retry them.

**G0b is done too, and its verdict is that the question was moot.** The determinantal locus
`Γ_d = {V ≤ L(NA) : codim V = d ∧ dim(L(A)·V) ≤ ℓ((N+1)A) - d}` cannot be shown to equal
`{L(NA-E)}` with the Castelnuovo/Hopf bound: that bound is the linear Kneser theorem
`dim(V·W) ≥ dim V + dim W - 1`, and against what is needed its **slack is exactly `g`** — sharp
in genus zero, where `Γ_d` *is* the catalecticant locus, and never otherwise; the sharp statement
in that shape is Gotzmann persistence. **But `Sym^d X` does not have to be cut out by equations
at all**: what the chain needs is that it be closed, irreducible and of dimension `ng`, and that
comes free from defining `Sym^m X` as the **image** of `X^m → Gr(ℓ(M)-m, L(M))`,
`q ↦ L(M - Σqᵢ)` — the image of a projective variety is closed, `X^m` is irreducible, and the map
is finite onto its image because `E` is the base divisor of `L(M-E)`. So G3 collapses to that one
morphism (in a chart, division with remainder by `∏(t-tᵢ)`), and no quotient scheme, no
determinantal equations and no addition map `Sym^i × Sym^j → Sym^{i+j}` are needed.

**The tool that is right is the base-point-free pencil trick**, and it was not budgeted for: for
`u₁, u₂ ∈ L(A)` with no common zero the kernel of `(f,g) ↦ u₁f + u₂g` on `L(D) ⊕ L(D)` is
`L(D-A)`, so `dim(⟨u₁,u₂⟩·L(D)) = 2ℓ(D) - ℓ(D-A) = ℓ(A+D)` **on the nose** when
`deg(D-A) ≥ 2g-1`. Hence `L(A)·L(D) = L(A+D)` for `deg D ≥ deg A + 2g-1` with no vector bundles,
no `H¹` vanishing and no Castelnuovo–Mumford regularity, and hence `R(A) = ⊕_m L(mA)` is finitely
generated **in degrees 1 and 2**. It is *not* generated in degree one by this route — that would
need `g = 0` — and **G2 must not assume it is**, since `Proj` is defined for any graded ring and
`IsProper (Proj.toSpecZero 𝒜)` asks only for `Algebra.FiniteType (𝒜 0) A`.

G0b's deliverable is six theorems proved in scratch Lean (full text in the record): **(S1b)** no
place is a base point of `L(D)` for `2g ≤ deg D`; **(S1c)** `L(M-E) ≤ L(M-E') ↔ E' ≤ E`, the
injectivity that makes the Grassmannian picture faithful; **(S2)** `z • L(D + div z) = L(D)` as a
`Submodule.map`, which makes `[f] ↦ f·L(M-nB)` a morphism linear in `f`; **(S3)** the transporter
`{h : h·L(M-B) ⊆ L(M)} = L(B)`, which realises the family `B ↦ L(nB)` as a constant-rank kernel
inside a fixed `Hom`; **(S4)** `φ` is multiplication by a field element iff `φ(v)w = φ(w)v`, so
multiplicativity is a *linear* condition; **(S5)** the pencil trick itself. Two small library
gaps found in passing, **both since closed**: `FunctionField.Place.ord_neg` and
`Ring.ordFracInt_neg` did not exist (they do now), and (S2) was duplicated inside the proof of
`riemannRochDim_add_divisor` (it is now `map_mulLeft_riemannRochSpace`, which that proof uses).
**One route tested and rejected**: replacing `Sym^{ng}X` by `X^{ng}` in the *target* — the lower
bound `dim W ≥ ng` needs the fibre parametrised by `ℙ(L(nB))`, and the divisor-of-a-function map
lands in `Sym^{ng}X`, ordering the points of a divisor not being algebraic. G0a's reversal
applies to the **source** `X^g` only.

### G1 — dimension theory of finitely generated algebras: **done** (`records/20260922_013530`)

Four `ToMathlib/` modules, all unconditional, and the whole of it upstreamable on its own — it
mentions no curve, no divisor and no function field. **The audit's estimate (1 200–2 000 lines)
was far off: the substrate was already there and the milestone cost a few dozen lines.**

* `RingTheory/KrullDimension/Integral.lean` (rewritten) — **`ringKrullDim_eq_of_isIntegral`: the
  Krull dimension is *unchanged* along an injective integral ring extension.** The two halves are
  `ringKrullDim_le_of_hasGoingUp` (going up plus surjectivity of `Spec S → Spec R` lifts a chain
  of primes; stated for `Algebra.HasGoingUp`, because that is all the proof uses) and
  `ringKrullDim_le_of_isIntegral` (incomparability makes `PrimeSpectrum.comap` strictly monotone;
  **no injectivity needed**). Mathlib gained both inputs at v4.34.0 —
  `Ideal.exists_ltSeries_of_hasGoingUp` in `Mathlib/RingTheory/Ideal/HasGoingUp.lean` and
  `Algebra.IsIntegral.comap_surjective` in `Mathlib/RingTheory/Spectrum/Prime/Topology.lean`, the
  second of which must **not** be restated. This **replaces** `Ring.KrullDimLE.one_of_isIntegral`,
  which proved the case `n = 1` for domains by hand; the equality is stronger and has no
  hypothesis on zero divisors, and `ToMathlib/NumberTheory/FunctionField/Affine.lean` was rewired
  onto it.
* `RingTheory/KrullDimension/TranscendenceDegree.lean` (new) — **the dimension theorem**,
  `ringKrullDim_eq_trdeg`: for a domain `A` of finite type over a field `k`,
  `ringKrullDim A = Cardinal.toENat (Algebra.trdeg k A)`. Noether normalization
  (`exists_finite_inj_algHom_of_fg`) presents `A` as finite over `k[x₁..x_s]`; the invariance
  above gives `dim A = dim k[x] = s` through
  `MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`; and the images of the variables are a
  transcendence basis, so `trdeg k A = s` too. Corollaries:
  `IsTranscendenceBasis.ringKrullDim_eq` (a finite transcendence basis computes the dimension),
  `ringKrullDim_eq_trdeg_of_isFractionRing` and `ringKrullDim_eq_of_isFractionRing` (**the
  dimension is a birational invariant**), `finiteRingKrullDim`, `ringKrullDim_le_of_injective`,
  and **`ringKrullDim_eq_add_trdeg`: `dim B = dim A + trdeg_A B` for `A ⊆ B` finitely generated
  domains over `k`** — the fibre-dimension theorem for a dominant morphism, which here is just the
  additivity of the transcendence degree in a tower and needs *no height theory*.
* `RingTheory/AlgebraicIndependent/TranscendenceBasis.lean` (new) — a localization, in particular
  a fraction field, has the transcendence degree of the ring it localizes; the special case of
  `trdeg_add_eq` where the upper step is algebraic (`IsLocalization.isAlgebraic`).
* `RingTheory/KrullDimension/NonZeroDivisors.lean` (new) — over a domain,
  `dim (R ⧸ I) + 1 ≤ dim R` for `I ≠ ⊥`. Mathlib has only the case `I = (r)` with `r` a
  non-zero-divisor; a general nonzero `I` contains such an `r` and `R ⧸ I` is a quotient of
  `R ⧸ (r)`. Geometrically: a proper closed subscheme of an integral scheme is strictly smaller.

**Two cross-checks were run and pass**, and they are the reason to trust the statement: the
dimension theorem applied to `MvPolynomial (Fin n) k` returns `n`, which Mathlib computes
independently through Krull's height theorem; and `ringKrullDim_eq_add_trdeg` with `B = A[X]`
returns `dim A + 1`, which is Mathlib's `Polynomial.ringKrullDim_of_isNoetherianRing`, again by an
unrelated route.

**What G1 deliberately does not contain** is the *hard* half of fibre dimension — the dimension
formula `height p + dim (A ⧸ p) = dim A` for a finitely generated domain (catenarity), and lower
bounds on the dimension of a *special* fibre. Neither follows from `dim = trdeg`, both need height
theory, and neither is needed until a milestone asks for it. **G5 must say which form it needs
before any of it is built.**

### G2 — the curve as a `Proj`: **done**, the places being exactly the closed points
(`records/20260922_013530`)

Five `ToMathlib/` modules, all unconditional. What G2 asked for was the section ring, `Proj` of
it, properness, and the identification of its closed points with `Place k F` and of its function
field with `F`. When this section was written everything but the *converse* half of the point
identification was done; G2b below has since done that half too.

* `NumberTheory/FunctionField/BasePointFree.lean` — **the tool**, and it is G0b's (S5).
  `exists_ord_eq_neg`: a place of small degree is no base point of `L(D)` (`ℓ(D-p) < ℓ(D)` once
  `deg D ≥ 2g-1+deg p`), with the `IsAlgClosed` form `exists_ord_eq_neg_of_le_deg` for
  `2g ≤ deg D`. `exists_pencil`: **a base-point-free pencil exists** once `2g ≤ deg A` — one
  section is arbitrary, the other has to miss the finitely many zeros of the first, and a vector
  space over an infinite field is not a finite union of proper subspaces (Mathlib's
  `Submodule.exists_forall_notMem_of_forall_ne_top`; do **not** rebuild it).
  `eq_mul_of_mul_add_mul_eq_zero`: **the pencil trick**, the kernel of `(f,g) ↦ u₁f + u₂g` on
  `L(D) ⊕ L(D)` is `L(D-A)` — its only hypothesis is the coprimality, `u_i ∈ L(A)` is not used.
  `riemannRochSpace_mul_eq_of_le_deg`: **projective normality**, `L(A)·L(D) = L(A+D)` for
  `2g ≤ deg A` and `deg D ≥ deg A + 2g - 1`, by the dimension count `2ℓ(D) - ℓ(D-A) = ℓ(A+D)`.
  The *pencil* no longer suffices in small degree — at `D = A` its image has dimension
  `ℓ(2A) - g` — which is why the section ring is proved generated in degrees 1 **and 2**. (This
  note used to say that `L(A)² = L(2A)` "would force `g = 0`"; that is false — for
  `deg A ≥ 2g + 1` it holds, Castelnuovo–Mattuck–Mumford — it is only out of reach of one pencil.)
* `NumberTheory/FunctionField/SectionRing.lean` — **the section ring**, realised *inside `F[X]`*
  as `{p : ∀ m, p.coeff m ∈ L(mA)}`. That model is what makes the grading the decomposition of a
  polynomial into monomials, the multiplication ordinary polynomial multiplication, and `R(A)` a
  **domain for free**. `GradedAlgebra (sectionGrading k A)` is an instance;
  `coe_decompose_sectionGrading` is the lemma that makes the (opaque, `chooseDecomposition`-built)
  decomposition computable and is what every statement about homogeneous ideals goes through;
  `finrank_sectionGrading` identifies the `m`-th piece with `L(mA)`; `sectionGrading_zero` and
  `sectionGradingZeroEquiv` are `R(A)₀ = k`; `fg_sectionAlgebra` is finite generation in degrees
  one and two; `exists_div_eq_of_deg_pos` is **the function field is `F`** (every element of `F`
  is a ratio of two sections of the same `mA`).
* `NumberTheory/FunctionField/Proj.lean` — `curve k A := Proj (sectionGrading k A)`,
  `curveToSpec` and **`isProper_curveToSpec`**: the curve is proper over `k`, from Mathlib's
  `IsProper (Proj.toSpecZero 𝒜)` plus `Algebra.FiniteType (𝒜 0) A`. **No elimination theory, no
  `ℙⁿ`, no gluing, and degree-one generation is never assumed.** Also `vanishingIdeal k A p`, the
  sections vanishing at a place (`L(mA - p)` in degree `m`), proved homogeneous, prime and
  relevant, hence `toProjectiveSpectrum`, and `toProjectiveSpectrum_injective`.
* `Algebra/DirectSum/Module.lean`, `Algebra/DirectSum/Internal.lean` — two general lemmas Mathlib
  lacks: an independent family of submodules decomposes the submodule it spans (the `Set.univ`
  case of `isInternal_biSup_submodule_of_iSupIndep`, which is the case a `GradedRing` needs), and
  the base ring, `𝒜 0` and `A` form a scalar tower (which is how `Algebra.FiniteType (𝒜 0) A`
  follows from `Algebra.FiniteType k A`).

**Three cross-checks pass**: the `m`-th graded piece has dimension `m·deg A + 1 - g` for `m ≥ 1`
(the Hilbert function of a curve of genus `g`, reached through the grading and not through
`riemannRochSpace`), the degree-zero piece has dimension one, and the vanishing ideal is
`L(mA - p)` in each degree.

**G2b — closed points are places — is done too** (`records/20260922_013530`, fifteenth
follow-up), in `Proj.lean` with a small homogeneous-element API in `SectionRing.lean`, 330 lines,
unconditional. **No affine chart was needed**, and the chart route recorded here before
(`projIsoSpec`, `R(A)⁰_f` as a ring of functions, `exists_chart_eq_range`) is superseded:
`FunctionField.ratioSubring k A x` is the subring of `F` of ratios `a / b` of two sections of one
`mA` with `b Xᵐ ∉ x` (mathematically the stalk at `x` inside `F`), `ratioIdeal` its proper ideal
of ratios with `a Xᵐ ∈ x`, and **Mathlib's `Ideal.image_subset_nonunits_valuationSubring`**
puts them inside a valuation ring with the ideal in the non-units — which is a place once
`x ≠ 0`. A homogeneous `t Xᵐ ∈ x` then vanishes there by one order estimate against a
`c X^d ∉ x` of positive degree (`exists_le_vanishingIdeal`). With the order-reflecting
`eq_of_vanishingIdeal_le` (vanishing ideals of distinct places are incomparable, already in
degree one) that gives `isClosed_toProjectiveSpectrum`,
`exists_eq_toProjectiveSpectrum_of_isClosed` and **`placeEquivClosedPoints : Place k F ≃
closedPoints (curve k A)`**, stated for the scheme — Mathlib's `Proj` is `@[expose]`d, so its
carrier is `ProjectiveSpectrum` by `rfl`. **Composed with Mathlib's `pointEquivClosedPoint` the
places are the `k`-points of the curve** (checked in scratch); that is the form G3 will use.
The optional "every point is generic or closed" (from `dim R(A) = 2`) was not built: nothing
needs it.

### After G2: the audit of v4.34.0 for G3–G6, and the user's two decisions (2026-09-23)

A planning session between G2 and G2b audited the pinned Mathlib for what G3–G6 need. **Read
this before designing G3.**

- **G5 needs no fibre-dimension theory.** `Surjective.of_universallyClosed_of_isDominant` (an
  instance, `Morphisms/UniversallyClosed.lean`) with `UniversallyClosed.of_comp_of_isSeparated`
  makes a morphism from a proper `k`-scheme to a separated one surjective once dominant; and
  dominance is ring-level — if `Ω[B⁄A]` vanishes at the good point it vanishes at the generic
  point (`Module.mem_support_mono`, `mem_support_iff_nontrivial_residueField_tensorProduct`),
  `Frac B` is formally unramified over `Frac (A ⧸ ker)` (`KaehlerDifferential.isLocalizedModule_map`,
  `FormallyUnramified.of_restrictScalars`), hence **finite**
  (`Algebra.FormallyUnramified.finite_of_free`, any characteristic, under `EssFiniteType`), and
  G1's `dim = trdeg` plus the strict drop `ringKrullDim_quotient_succ_le_of_ne_bot` force
  `ker = 0`. What is left of G5 is G0a's rigidity, as "no nonzero `A`-derivation `B → κ(w)`".
- **G3/G4 were under-costed.** Absent: `ℙⁿ` and the Grassmannian as schemes
  (`RingTheory/Grassmannian.lean` is the functor only, quotient convention), maps into a `Proj`
  other than `Proj.map` of a degree-preserving graded hom and the trivial-bundle
  `fromOfGlobalSections`, n-fold products (binary `pullback` and `Over S` only), "integral of
  finite type over an algebraically closed field ⇒ `GeometricallyIntegral`" (Mathlib's own
  `Group/Abelian.lean` takes `IsIntegral (G ⊗ G).left` as a *hypothesis*), the map of function
  fields of a dominant morphism, any dimension of a scheme. **The incidence
  `P = {(B,[f]) : f ∈ L(nB)}` with `φ(B,[f]) = nB + div f` has no buildable design** — the
  plan's "projective bundle over `X^g`" names an object Mathlib cannot build. The old remaining
  estimate (3 100–5 300 lines) is withdrawn. (*Superseded by S below: the incidence is rebuilt
  with ordered tuples and the fixed space `L(A)`, and needs neither `P` nor `φ`.*)
- Present and useful: `GeometricallyIntegral` with `IsIntegral (pullback f g)`, `IsProper` of
  products and composites, ZMT, Chevalley for schemes, Artin–Tate (`fg_of_fg_of_fg`),
  `Algebra.IsInvariant.isIntegral`/`exists_smul_of_under_eq` (invariant rings of finite groups),
  exterior powers with minors (`exteriorPower.ιMultiDual_apply_ιMulti`).
- **The user decided**: the order is **G2b (done), then a construction spike S — scratch Lean
  only — for G3–G5, then G3–G6 as S redesigns them**; and the general algebraic-geometry gaps are
  filled **in Mathlib's own generality** (fibre products in `Over (Spec k)`, geometric
  integrality, quotients by finite groups), not by bespoke curve-specific graded rings. S's
  agenda is in the plan file; its crux is the incidence and `φ`, together with the local rings
  the rigidity computation needs.

### S — the construction spike: **done, verdict GO**, with a design that needs no symmetric power
(`records/20260922_013530`, sixteenth follow-up)

Scratch Lean only (five files, all elaborating at v4.34.0; the plan file has the design in full,
the record has the statements). **Do not re-open `Sym^N X`, quotients by `S_N`, Grassmannians,
`ℙⁿ` or projective bundles for this programme: none of them is needed.**

- **Fix the curve's own divisor.** `A := nB₀ + R₀` with `B₀`, `R₀` disjoint sums of `g` distinct
  places and `ℓ(B₀) = ℓ(R₀) = 1`; then `deg A = ng + g ≥ 2g + 1` (for `n ≥ 2`, `g ≥ 1`),
  `ℓ(A) = ng + 1`, and `X := curve k A`. `D ∼ nB` iff some `R` of degree `g` has
  `nB + R ∼ A ∼ R + D` (conversely any effective `R ∼ A - D`). Both conditions are "an ordered
  divisor is the zero divisor of a section of the **fixed** `L(A)`", so the incidence is a set of
  ordered tuples in the fibre power `X^g × X^g × X^{ng}` and its projection to `X^{ng}` is onto
  (on closed points) iff every class of degree `ng` is `n` times one of degree `g`. The auxiliary
  `R` is what moves the varying family `B ↦ L(nB)` into the one fixed space; without it the
  incidence `{(b, d) : nB ∼ D}` has no closedness proof short of the family.
- **Closedness** needs only semicontinuity of `dim (coker ⊗ κ)` for a finitely generated module,
  on charts `D₊(s)`, `s ∈ L(A)` (with `h ↦ h/s` from `L(A)` into the chart ring, compatible with
  vanishing — for charts of degree `e ≥ 2` it is not, which is why only degree-one charts are
  used), the ideal of a point `pointIdeal x = ker (R ⊗ O → R)` and their products; a proved
  closure lemma glues the charts; properness of `X^{2g}` does the projection.
- **Dominance** is at one point, by Krull (`ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank`,
  local) plus full height of maximal ideals for the lower bound `ng`, and a rigidity statement in
  first-order form (`rigidity` in `S5.lean`: a `k[ε]`-deformation of `(b₀, r₀)` with `d₀` fixed
  moves nothing). The key trick is the **σ-lemma**: for a derivation `δ` of the chart ring, the
  automorphism `1 - εδ` of `O[ε]` carries `(ker x)[ε]` onto the ideal of the moved point, so
  membership in a product of powers of point ideals is read off with `δ`. Principal parts then
  land in `L(B₀) = k` and `L(R₀) = k`. Only `n ≠ 0` is used there.
- **G0a's good point needs no Weil differentials**: with `ℓ(E) = 1`, `deg E < g`, only finitely
  many places `p` have `ℓ(E + p) = 2`, since `N` such give `ℓ(E + Σpᵢ) ≥ N + 1` against the sharp
  `ℓ = deg + 1 - g ≤ N`.
- **Statements corrected while spiking** (the rule "check the statement, not only its type"):
  `rank Ω[O⁄k] = 1` for the chart ring is false for `s = 0` (the ring is `k`) — it needs
  `s ≠ 0`, `s ∈ L(A)`; and "the closure's closed points are the set" is false for an arbitrary set
  of tuples — it needs the chart-wise closed description as a hypothesis.
- **Fallback, recorded:** Chevalley (`PrimeSpectrum.isConstructible_comap_image`) plus
  `isClosed_of_stableUnderSpecialization_of_isConstructible` plus the valuative criterion of `X`
  coordinate by coordinate gives the same closedness with no fibre products at all. It is not the
  user's chosen style; use it only if the fibre-power plumbing (G3b) proves heavy.
- **Re-costed:** G3 1 250–2 200, G4 1 200–2 200, G5 1 650–3 150, G6 300–600 — **4 400–8 150
  lines remaining**, every piece with a design and a statement checked in scratch.
