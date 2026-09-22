# Session 20260921_131407 — how to remove the `sorry`

## Prompt

> Let's discuss on how to remove the `sorry`.

A discussion-and-planning session, run in plan mode. No Lean file of the package was changed;
the deliverables are this record, an approved plan
(`~/.claude/plans/let-s-discuss-on-how-scalable-koala.md`) and one measurement, described below,
made in the scratchpad.

## The `sorry`

`HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:99`), Hanselka's
Theorem 4.1. Chain: `classGroup_exists_pow_eq` → `classGroup_exists_pow_eq_of_isSquare_neg_one`
(`k := ℂ`) → `classGroupDivisible` (`R := ComplexNormalization f`, `n := 2`) →
`IsClassGroupDivisible` → `hanselka` → `FiniteFree.heltonVinnikov` → `Curve/Defect.lean`. Four
declarations reach `sorryAx`: `exists_symm_pencil`, `exists_represents_and_eigenbasis`,
`defect_nonneg`, `defect_eq_zero_iff`; everything else that is conditional is conditional through
the last two.

## What was established

### 1. The work is confined to one file

Everything downstream of the assumption consumes `IsClassGroupDivisible` (`Main.lean:64`), and
`classGroupDivisible` is proved in `Hanselka.lean` alone. **A new proof of Theorem 4.1 touches
`Hanselka.lean` and nothing else in the package.** Confirmed by reading the chain.

### 2. Theorem 4.1 is two statements, and only one is the classical theorem

Hanselka's proof (read in full from the arXiv source of 1610.06634 this session) is four lines,
entirely by citation:

* (i) `Cl A` is a quotient of `Cl⁰K`, `K = Frac A` — his own sentence, one line;
* (ii) `Cl⁰K` is divisible — cited to **Frey**, *On the structure of the class group of a function
  field*, Arch. Math. 33 (1979) 33–40 (`doi:10.1007/BF01222722`, Zbl 0426.14011), described as
  "a direct proof … holds even in positive characteristic"; with Griffiths–Harris §2.2 (analytic)
  and Mumford, *Abelian Varieties*, p. 42 (Weil) as the geometric alternatives. **No Lang, no
  Milne**, and no self-contained argument in Hanselka.

Splitting the assumption along that line is a deliverable in itself: step (i) is formalizable once
there is a places-and-degree API, and only step (ii) is the theorem nobody has.

Corollary 4.2 (also read verbatim) uses 4.1 **twice** — directly when `ℂ ⊆ A`, and via
`Cl(A ⊗_ℝ ℂ)` otherwise — through the ideal-norm map `Cl B → Cl₊A`, and only `2`-divisibility.

### 3. Mathlib still has nothing (re-verified against the pinned v4.33.1)

`grep -rni genus` → 0 hits. No Riemann–Roch, no divisors on a scheme (only
`AlgebraicGeometry/AlgebraicCycle/Basic.lean`, 79 lines, proper pushforward only, plus
`Scheme.ord`), no Picard group of a scheme, no abelian varieties, no Jacobian, no `E[n]` and no
multiplication-by-`n` for elliptic curves (`Point.toClass` is proved **injective only** — there is
no `toClass_surjective`), and **no dimension theory for finitely generated algebras** (`dim = trdeg`
absent), which independently kills the "Jacobian is an algebraic group, so `[n]` is surjective by a
dimension count" route.

Present and reusable: `ValuationSubring K`, `IsDedekindDomain.HeightOneSpectrum`,
`FractionalIdeal.count` with `finprod_heightOneSpectrum_factorization'`, `FunctionField` and
`FunctionField.ringOfIntegers` with its `IsDedekindDomain` instance, `ClassGroup` with
`mk0_surjective`, `ClassGroup.extendedHom` (new, `RingTheory/ClassGroup/ExtendedHom.lean` —
**with neither surjectivity nor a kernel description**, so the localization sequence
`Cl A ↠ Cl A_S` is missing and worth adding), `CommRing.Pic` with `ClassGroup.equivPic`,
`RingTheory/DedekindDomain/{SInteger,SelmerGroup,FiniteAdeleRing}.lean`,
`GroupTheory/Divisible.lean` (`DivisibleBy`/`RootableBy`, `divisibleByOfSMulRightSurj`,
`QuotientAddGroup.divisibleBy`, `Function.Surjective.divisibleBy`), and
`IsAlgClosed.eval_surjective`.

### 4. There is a great deal outside Mathlib, and it is very recent

| project | licence | toolchain | state |
|---|---|---|---|
| `vaca22/riemann-roch-function-fields` | Apache-2.0 | v4.31.0 | 36 modules, ~11.9k lines, **zero `sorry`**; places, divisors, degree, genus, adeles, Weil differentials, Riemann–Roch. **No `Cl⁰`.** |
| `Vilin97/lean-pool` PR #411 (merged 2026-09-11) | Apache-2.0 | **v4.34.0-rc1** | the same development already ported forward; fixes the `inertiaDeg` change |
| `TauCetiProject/TauCeti` | Apache-2.0 | v4.34.0-rc2 | merged on `main`: Weil divisors on schemes, `Cl(X) ≃+ Pic X` (#7438), degree, **`Pic⁰ X = ker deg`, `Cl⁰(X) ≅ Pic⁰(X)`, `Pic X / Pic⁰ X ≅ ℤ`** (#7803), genus, **Riemann–Roch for a proper curve** (#7715, #7717); function-field lane has `Cl⁰(F)` and **degree-one places ≅ `Cl⁰(F)`** (#6912) and "`Cl⁰(F) ≅ ClassGroup R` for the finite-places-at-infinity case" — which *is* Hanselka's step (i) |
| `AxelDlv00/LeanAlgebraicGeometry` | Apache-2.0 | v4.31.0 | large, active, but **not sorry-free**: 9 `sorry`s in `Challenge.lean`, two confirmed mathematical gaps in its own review brief, "0 acceptance edges closed" |
| `SteveWmoc/riemann-roch` | MIT | **v4.33.1** | P¹ twisting sheaves only; README says Riemann–Roch itself is not formalized |
| mathlib4 #41621 | — | — | draft "Conditional Riemann-Roch", +6379/−35, merge conflicts, stalled since 2026-08-14 |

**Negative result, searched four ways and worth recording:** no statement of the form
"multiplication by `n` is surjective on `Pic⁰`" or "`Pic⁰` is divisible" exists anywhere — not in
Mathlib, not in its PR queue, not in TauCeti, not in the Jacobian-challenge repos. The nearest
things are TauCeti #7455 (`[n] : E[n²] ↠ E[n]`, elliptic and torsion only), #7531 (a *torsion
bound* for a numerical type, not divisibility), #1411 (the endomorphism `[n]` is *defined*) and
#7803 (`eulerDegreeHom_surjective` — surjectivity of the *degree* onto `ℤ`). TauCeti's own
`JacobianChallenge/STATUS.md` says "No layer is complete, and neither the Picard scheme nor the
Jacobian has been constructed", with Layer D (Picard functor and representability) untouched, and
`AxelDlv00` is stalled at exactly that point. Caveat for any reuse: essentially all of this
material is AI-authored and labelled as such.

## The measurement: what porting the function-field development actually costs

The import closure of `RiemannRoch/CoordinateFree/Divisor.lean` — everything needed for `Div K`,
`deg`, `principalDivisor` and hence `Cl⁰ K` — is **8 modules, 2,568 lines**: `Divisor` (235),
`SeparableRelNorm` (185), `Place` (629), `FunctionField/Divisor` (645), `Basic` (85),
`LocalResidue` (104), `PlaceEquiv` (465), `CoordinateFree/Divisor` (220). Riemann–Roch itself is
16 modules and 6,753 lines.

The v4.31.0 sources were compiled against this project's Mathlib v4.33.1 in the scratchpad
(`LEAN_PATH=$(lake env printenv LEAN_PATH):$PORT` and the explicit toolchain binary
`~/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean`; `lake env lean` from the scratchpad
picks the *default* elan toolchain and fails with "incompatible header", which is a trap worth
remembering). Result:

* `RiemannRoch/Divisor.lean` — **compiles clean, 0 errors, 0 warnings**;
* `RiemannRoch/SeparableRelNorm.lean` — **7 errors**: six `error(lean.synthInstanceFailed)` (the
  first is `failed to synthesize CommRing ↥P` at line 42) and one failed `rewrite`;
* the other six modules could not be measured: they fail only with "object file … does not exist",
  the cascade from `SeparableRelNorm`.

The one rewrite failure was diagnosed and fixed: `Ideal.inertiaDeg_algebra_tower` is deprecated at
v4.33.1, and the replacement `Ideal.inertiaDeg_tower`
(`Mathlib/RingTheory/RamificationInertia/Inertia.lean:125`) has a **different shape** —
`r.inertiaDeg R = q.inertiaDeg R * r.inertiaDeg S`, indexed by the upstairs ideal and the
downstairs *ring*, where the old one was indexed by two ideals (`p.inertiaDeg' q`). Patching
`inertiaDeg_algebra_tower p P Q` to `inertiaDeg_tower (R := R) P Q` makes that rewrite fire; the
six instance failures remain and are the real porting work in that module.

**Trap for anyone repeating this count:** `grep -c 'error:'` undercounts. Lean 4.33 emits
`error(lean.synthInstanceFailed):` for instance failures, which does not match `error:`; use
`grep -cE '\berror(\(|:)'`. The first pass of this session reported "1 error per module" for
exactly that reason.

**Conclusion of the measurement:** the port is ordinary work, not foundation-building, but it
should start from the **lean-pool v4.34.0-rc1 copy** rather than the v4.31.0 original — that fork
has already done the `inertiaDeg`/`ramificationIdx` migration that the v4.31 sources fail on here.

## The plan that was approved

Five milestones, in `~/.claude/plans/let-s-discuss-on-how-scalable-koala.md`:

* **M0** route decision — blocked on obtaining Frey 1979, which is behind Springer's paywall and
  bot challenge (zbMATH has the record but no review text, and no citing open-access paper found
  describes the proof). This is the one thing the session could not do; it needs library access.
* **M1** port the places/divisors/degree closure into `ToMathlib/`.
* **M2** formalize `Cl⁰ K ↠ Cl A` and restate the `sorry` as Frey's theorem — the checkpoint at
  which the work has delivered something even if M3 never finishes.
* **M3** divisibility of `Cl⁰ K` — the theorem; branch decided at M0.
* **M4** rewire `Hanselka.lean`, `README.md`, book chapter 14, Appendix A and `CLAUDE.md`.

## Frey's theorem: the paper, obtained and read in full

**Frey 1979 was obtained by the user** (KAIST access) and is in the repository as
`papers/On the structure of the class group of a function field.pdf` — Gerhard Frey, *On the
structure of the class group of a function field*, Arch. Math. **33** (1979) 33–40, 8 pages,
received 25 June 1979. It extracts cleanly with `pypdf` (the OCR is 1979-vintage: `iv` for `p`,
`~` for various accents, `C(F)` sometimes as `C(~V)` or `C(iv)`; the mathematics is readable
throughout). This closes M0. **The last remaining question of the plan is answered, and the
answer is negative.**

**Frey's Theorem 2 is the last line of the paper:** *"C(F · K̄) is a divisible group."* `C(F)` is
the group of divisor classes of degree 0; `K̄` is the algebraic closure of the constant field. So
it is exactly `Cl⁰K` divisible, for `K` algebraically closed — Hanselka's Theorem 2.3 verbatim,
and exactly what M3 needs. Hanselka's characterisation of it is also exactly right: the paper's
own introduction says *"Here we want to give an elementary proof that uses only the theorem of
Riemann-Roch and the 'easy' part of the reduction theory"*, and explains that it goes *"a little
bit towards the p-adic analytic theory of abelian varieties (without using the algebraic group
structure of the class group)"*. **There is no Jacobian variety in it.** The citation was sound.

**And the shape inferred last session from the bibliography alone was right:** settle the finite
field case, then transport by reduction and specialization. That inference is now confirmed, and
so is what it costs.

### The proof, and its four ingredients

Frey proves the stronger Theorem 1 (`C(F·K̄)_m ≅ (ℤ/m)^{2g}` for `m` prime to `char K`) and gets
divisibility as a consequence of §§2–3. The architecture, for our case (`k` algebraically closed
of characteristic **zero**, so `m` is always prime to `char k` and the `m = p^r` branch — the one
Frey says needs *"a non-trivial lifting theorem for curves"*, Popp LNM 176 — is never entered):

1. **§2, finite constant fields.** `C(F·𝔽̄_q)` is torsion with `m`-torsion `(ℤ/m)^{2g}`, hence
   divisible away from `p`. Two inputs, both quoted as facts: **(1) surjectivity of the norm map
   on class groups for a finite constant field extension — "Class field theory, cf. Artin–Tate"**;
   and **(2) the factorization `∏(1 - β_i^…)` of the zeta function of `F/k` into `2g` algebraic
   integers**, "that part of the theory of the Zeta-function which can easily be proved with the
   help of the Riemann-Roch-theorem" (Eichler; Rosen 1973).
2. **§3, local constant fields.** `μ : C(F) → C(F₀)` is the reduction map of **Lamprecht,
   *Restabbildung von Divisoren*, Arch. Math. 8 (1957)**; it is onto (**Mattuck**, Crelle 200).
   **Lemma 1:** `C₀ = ker μ` is *uniquely* divisible by every `m` prime to the residue
   characteristic, because `C₀ = lim← C₀/C_μ` is a compact pro-`p`-group. The filtration is built
   by hand from `L(nP) ∩ O_v(x,y)` and its truncations mod `p^{μ+1}`, and the proof rests on the
   compactness of those spaces. Divisibility then assembles as: `μ(c) = m·d₀` in `C(F₀·k̄)` by
   step 1, lift `d₀`, and `c - md ∈ C₀` is uniquely `m`-divisible.
3. **§4, Lemma 4 — the step that carries characteristic zero.** Every finitely generated `K₀` can
   be embedded in a local field `K_v` with residue characteristic prime to `m` such that `F·K_v`
   has *good reduction*. Proof: realise `F` as the function field of **a plane projective curve
   with only ordinary double points**; good reduction ⟺ the reduced curve has the same number and
   types of singularities (Popp); translate that into the non-vanishing of finitely many
   polynomials `c_j(t₁,…,t_n,α)`; then approximate `p`-adically.
4. **§4, Lemmas 2 and 3 — descent.** `C(F₀·K̄₀)_m = C(F·K̄)_m` by a specialization argument
   ("if `f·g^m` is never defined over `K̄₀` we get infinitely many specializations"), and
   `|C(F₀·K̄₀)_m| ≤ m^{2g}` by injecting into the finite-field case.

### Verdict: Frey is not a formalization route

Every one of the four is absent from the pinned Mathlib, checked directly:

| Frey needs | Mathlib v4.33.1 |
|---|---|
| zeta function of a function field over `𝔽_q` | **nothing** — no `zetaFunction` anywhere under `NumberTheory/`; `FunctionField.lean` and `ClassNumber/FunctionField.lean` give only `classNumber` and `classNumber_eq_one_iff` |
| class field theory (norm surjectivity on `Cl`) | **nothing** — the phrase "class field theory" does not occur in Mathlib; no Artin map, no reciprocity outside quadratic reciprocity |
| Lamprecht's reduction map on divisors | **nothing** — no "reduction map" in `RingTheory/`, `NumberTheory/` or `AlgebraicGeometry/` |
| good reduction of a curve; nodal plane models | only `WeierstrassCurve.HasGoodReduction` (elliptic curves, via `Δ`), `AlgebraicGeometry/EllipticCurve/Reduction.lean` |
| abelian varieties, Picard functor | **nothing** — no file mentions "abelian variety"; no `PicardScheme` |

So Frey's proof is elementary in the sense he means — it constructs no Jacobian — but it is not
elementary in the sense that matters here. It trades the Picard scheme for **the function-field
zeta function, global class field theory, Lamprecht's reduction theory, and Popp's good-reduction
criterion**, and Mathlib has none of the four. Each is a multi-session project on its own;
together they are larger than the Jacobian route they were meant to avoid, and much larger than
the ~2.6k-line M1 port.

**M0's conclusion: M3 is out of reach by every route now known.** The three geometric routes
(abelian-variety isogeny, Abel–Jacobi over ℂ, étale cohomology) were rejected in
`records/20260917_180012`; the real-closed-field route (Knebusch/Gross–Harris) was shown above to
use `J = 2J` rather than avoid it; and Frey, the one claimed exception in the literature, is now
read and costs more than what it avoids. **The plan should stop after M2.**

**But Hanselka's PhD thesis is open access and says far more than the arXiv paper**
(Univ. Konstanz 2015, *Characteristic Polynomials of Selfadjoint Matrices*,
`https://d-nb.info/1112605010/34`). Its §2.2 is one theorem and one citation-proof, verbatim:

> "The following theorem is one of the most important results used in this thesis. Moreover it is
> the only really nonelementary one that actually enters in the proof of Corollary 3.23.
> **Theorem 2.3.** Let k be algebraically closed and K|k a function field. Then Cℓ⁰K is divisible.
> *Proof:* See [Fre79, Theorem 2] for a direct proof of that fact **without the construction of
> the Jacobian variety** of the curve, corresponding to K. […] See also [Mum70], particularly
> page 42 fact (iv) for the divisibility by every number coprime to the char k."

So the target inside Frey is **Theorem 2**, and Hanselka asserts it avoids the Jacobian. That
assertion could not be verified. What could be verified is Frey's complete bibliography (zbMATH,
9 items): Artin–Tate *Class field theory*; Eichler; **Hasse 1934** (complex multiplication and the
Riemann hypothesis in function fields); **Lamprecht, *Restabbildung von Divisoren*, Arch. Math. 8
(1957)**; **Mattuck, *Reduction mod p of p-adic divisor classes*, Crelle 200 (1958)**; Mumford
*Abelian varieties*; **Popp**, *Fundamentalgruppen algebraischer Mannigfaltigkeiten*, LNM 176;
**Rosen**, *The asymptotic behaviour of the class group of a function field over a finite field*;
Weil, *Variétés abéliennes et courbes algébriques*. MRCLASS is `12A90 (14H40 — Jacobians, Prym
varieties)`. No Riemann–Roch-centric reference. The shape those references suggest — settle
`k = 𝔽̄_q` from the finite-field theory, then transport to arbitrary algebraically closed `k` by
reduction and lifting of divisor classes — is consistent with "holds even in positive
characteristic", but it is **inference, not fact**, and must not be recorded as more.

Two further checks worth keeping:

* **No function-field textbook states it.** Stichtenoth, Rosen, Chevalley, Villa Salvador and
  Artin–Tate all develop divisor class groups over *finite* constant fields, where `Cl⁰` is finite
  and therefore emphatically not divisible. The statement is structurally out of scope for that
  whole tradition — which is also why the sorry-free Lean function-field developments do not have
  it.
* **Over `𝔽̄_p` there is a soft argument** (`Cl⁰` is torsion, `Cl⁰[n] ≅ (ℤ/n)^{2g}`, so the
  ℓ-primary parts are `(ℚ_ℓ/ℤ_ℓ)^{2g}`) that **collapses over `ℂ`**, where `Cl⁰` contains a
  `ℚ`-vector space of rank `|k|` and is nowhere near torsion. So "torsion counting" cannot be
  bootstrapped to characteristic zero without a specialization step — exactly what
  Lamprecht/Mattuck are for.

### The better lead: Hecke's theorem and its geometric analogue

The chain does not need full 2-divisibility of `Cl⁰`; it needs **one class — the codifferent's —
to be a square**. Hanselka's thesis states exactly that as a separate theorem with a completely
different proof:

* **Theorem 2.12 (Hecke).** For `𝒪` the ring of integers of a number field,
  `[Δ(𝒪|ℤ)] ∈ 2·Cℓ𝒪`. Proof cited to **W. Scharlau, *Quadratic and Hermitian Forms*
  (Grundlehren 270), Ch. VI, Theorem 7.3** — a *quadratic-forms / trace-form* argument, not a
  Jacobian one.
* **Theorem 2.11, the geometric analogue over a real closed base:** `[Δ(L|K)] ∈ h·CℓK`, cited to
  **M. Knebusch, *On algebraic curves over real closed fields I, II*, Math. Z. 150 (1976) 49–70 and
  151 (1976) 189–205 (Theorem 5.2 in II)**, and to **Gross–Harris, *Real algebraic curves*,
  Ann. Sci. ÉNS 14 (1981), Corollary 4.3** ("the canonical class `k` is divisible by 2 in
  `Pic(ℝ)`").

The base field here is `ℝ`, which *is* real closed — so Theorem 2.11 is stated in this project's
setting.

**Knebusch was then read, and the lead closes.** Math. Z. 150 (1976) 49–70 has a free Göttingen
scan (`https://gdz.sub.uni-goettingen.de/id/PPN266833020_0150`, printed pp. 49–70 = scan images
`00000055`–`00000076`; the IIIF image API serves single pages, e.g.
`https://images.sub.uni-goettingen.de/iiif/image/gdz:PPN266833020_0150:00000068/full/1600,/0/default.jpg`,
and the scan has no text layer, so pages must be read as images). The theorem is in **part I**,
not part II — part II begins at §8, and the section numbering runs continuously across the two
papers. Verbatim, p. 62, §5 "Orientations":

> **(5.2) Theorem.** `[Ω_X]` *lies in* `2 Pic(X)`.

That is precisely "the canonical class is a square". Its proof has two halves:

* `λ([Ω_X]) = 0`, where `λ' : Div(X) → (ℤ/2ℤ)^r` sends `𝔞` to `(ε_i)` with
  `ε_i = Σ_{P ∈ γ_i} ord_P 𝔞 mod 2` — this half is the residue theorem, elementary;
* **`λ : Pic(X)/2Pic(X) → (ℤ/2ℤ)^r` is injective**, which is Knebusch's Theorem (5.1), and whose
  proof reads, verbatim: "we identify `Pic₀(X)` with the group `J^G` of `G`-invariant points of
  the Jacobian `J = Pic₀(X̄)`. Now `2 Pic₀(X)` is contained in the subgroup `N(J)` of norms of `J`.
  **On the other hand `J = 2J` [Mu, p. 42]**."

So the real-closed-field route lands on **exactly the same input** — Mumford, *Abelian Varieties*,
p. 42, the divisibility of the Jacobian over the algebraically closed field — plus Geyer's
Theorem (4.2) for the count `#H⁰(J) = 2^{r−1}`. **Knebusch does not avoid Theorem 4.1; he uses
it.** Gross–Harris Cor. 4.3 was also read (`http://www.numdam.org/item/ASENS_1981_4_14_2_157_0.pdf`,
p. 164) and is likewise topological and Jacobian-based.

The Hecke half (thesis Theorem 2.12, Scharlau Ch. VI Thm 7.3) remains a genuinely different,
trace-form proof, but it is stated for **rings of integers of number fields**, where the tools are
Hilbert symbols and reciprocity; nothing found suggests it transfers to a function field over a
real closed base, and Knebusch — who is the person who proved the geometric analogue — did not
transfer it.

**Net effect: this lead is closed.** Every accessible route to "the codifferent class is a square"
— Knebusch, Gross–Harris, the theta-characteristic literature (Mumford 1971 p. 181: the set of
theta characteristics "is a principal homogeneous space over `J₂`", non-emptiness inherited, never
proved; Harris 1982 via the Weil pairing on `J₂`) — funnels into `J = 2J`. **Frey's Theorem 2 is
the only claimed exception in the literature, and it could not be read.** That is the single fact
M3 now turns on.

None of this re-opens the elementary-substitute search that `records/20260917_180012` closed
(whether `1/f'(t̄)` is a sum of squares times a square for a smooth curve — it is not); it is a
different question, asked and answered negatively.

### On `n = 2` and theta characteristics

Applying 2-divisibility to the canonical class is exactly "a theta characteristic exists", and the
classical literature does **not** construct them elementarily. Plaumann–Vinzant (arXiv:1207.7047,
§1) verbatim: "Dixon's approach is to relate symmetric determinantal representations to families of
contact curves. However, **explicitly proving the existence of such curves is very difficult.
Dixon refers to the theory of theta functions** (specifically the existence of a non-vanishing even
theta characteristic)." Mumford (Ann. ÉNS 1971, p. 181) says only that the set of theta
characteristics "is a principal homogeneous space over `J₂`" — non-emptiness is inherited from
divisibility, never proved. Harris (Trans. AMS 271 (1982)) runs on the Weil pairing on `J₂`.
Ishitsuka–Ito (arXiv:1412.8336, §4.2) show a smooth plane conic over a general field has a theta
characteristic iff it has a rational point, so the algebraically-closed hypothesis is load-bearing
and there is no combinatorial dodge.

The one genuinely elementary case is **degree 4**: the contact curve is a bitangent line, `2D₀ ~ H`
with `K = O(1)`, and the existence of the 28 bitangents of a smooth quartic has a classical
Plücker-formula proof. For odd `d`, `θ = O((d−3)/2)` is explicit by adjunction. For even `d ≥ 6`
no elementary construction was found.

## Two fallbacks, weighed and recorded

**A. The Hermitian pencil — the book's reason for dismissing it does not survive.** `defect`
(`Curve/Defect.lean:159`) is defined from the root map alone, and every step of
`defect_eq_offDiagEnergy` — `diag_eq_jacobian`, `trace_mul_self_eq_of_represents`,
`Matrix.sum_sq_apply_conj` — transfers verbatim to a Hermitian pencil in a unitary eigenbasis,
with `∑_{i≠j}|B_{ij}|²` as the off-diagonal energy. Mathlib has the Hermitian spectral theorem
(`Matrix.IsHermitian.eigenvectorUnitary`, `Mathlib/Analysis/Matrix/Spectrum.lean`) and
`ToMathlib/Analysis/Matrix/Spectrum.lean` already states its trace lemmas for `IsHermitian`;
`Represents` occurs in only three modules, so a Hermitian parallel is contained. The book says
"the paper needs real symmetric matrices, because the off-diagonal energy of Theorem 1.1 is
computed in a real orthonormal eigenbasis" (`papers/chapter-14/section-3/subsection-2.tex`) —
that is true of the *statement* of Theorem 1.1 but not of `defect_nonneg` or `defect_eq_zero_iff`,
which are what the rest of the package consumes.

Sizing, from Hanselka §7 read in full: **§7 is a sketch, not a theorem** — no numbered statement,
and its pivotal claim, "Namely Δ̃ is already a Hermitian square, i.e., there exists a fractional
B̃-ideal I such that I\*I = Δ̃", is asserted with no proof and no cross-reference. Its
justification is in the Introduction's outline step (5): the ramification points are nonreal and
come in conjugate pairs, so `Δ = J̄J` — i.e. his Corollary 3.5 plus Lemma 2.3, **both already
formalized here** (`ms:hv-unramified`, `RealRootedFamily.not_dvd_differentIdeal`, and Mathlib's
`not_dvd_differentIdeal_iff`). What the Hermitian route would still need: a Hermitian analogue of
Bender's lemma (`ms:hv-codifferent`), the **Hermitian Harder–Djoković** — which Hanselka only
cites, to Djoković, *Hermitian matrices over polynomial rings*, J. Algebra 43 (1976) 359–374 —
and a Hermitian `Curve/Pencil.lean`. The theorem delivered is older and independently known
(Dubrovin 1985, Vinnikov 1993, Plaumann–Vinzant 2013, Grinshpan–Kaliuzhnyi-Verbovetskyi–Vinnikov–Woerdeman 2016).

**Sizing (after Frey was read).** Since M0 closed M3, the user's "decide after sizing" answer on
the Hermitian input comes due, so the gain was measured exactly against `Curve/Defect.lean`. The
four `sorryAx` declarations are `exists_symm_pencil` (l. 116), `exists_represents_and_eigenbasis`
(l. 148), `defect_nonneg` (l. 228) and `defect_eq_zero_iff` (l. 266). The last two each open with
`obtain ⟨A, B, U, hB, hrep, hU, hdiag⟩ := exists_represents_and_eigenbasis α β u v` and then quote
`defect_eq_offDiagEnergy`, which **already takes the representation as a hypothesis and is
unconditional**. So the Hermitian route needs, and only needs:

* `exists_herm_pencil` — Hanselka §7, whose pivotal input `Δ̃ = J̄J` is free from absence of real
  ramification, i.e. from `ms:hv-unramified`, **already formalized here**;
* `trace_mul_self_eq_of_represents` Hermitian: `(B * Bᴴ).trace = ∑|B_ij|²`, valid because
  `y•A + t•B` is Hermitian with real eigenvalues for real `y, t`;
* `Matrix.sum_sq_apply_conj` Hermitian: unitary invariance of the Frobenius norm;
* `diag_eq_jacobian` Hermitian: the same first-order eigenvalue perturbation, with `diag (Uᴴ B U)`
  real;
* `splitsIntoLines_of_offDiagEnergy_eq_zero` Hermitian: a diagonal `Uᴴ B U` is Hermitian, so its
  entries are real and the lines are real.

Then **`defect_nonneg` and `defect_eq_zero_iff` become unconditional**, and with them Corollary 3.2,
Corollary 1.3, every inequality and equality case of chapter 8, and the four `optimalDirection`
theorems of chapter 11.

**It does not remove the `sorry`.** `heltonVinnikov` is the *real symmetric* statement; the
Hermitian theorem is a different one, and Hanselka needs Theorem 4.1 exactly to descend from
`Δ̃ = J̄J` (a Hermitian square, free) to `Δ = c I²` with `c` a sum of squares (a real square,
needing the class-group correction). What changes is *what rests on* the `sorry`: afterwards
nothing in the main library would, except the two statements asserting that a real symmetric
pencil exists. The cost is a Hermitian Bender's lemma, **Hermitian Harder–Djoković** (Djoković
1976, *Hermitian matrices over polynomial rings*, J. Algebra 43, 359–374 — comparable in size to
`ms:hv-harder`, which took three `ToMathlib/` modules), and a Hermitian `Curve/Pencil.lean`.

**B. A representation-free proof of `0 ≤ defect`.** `sum_sq_balance_sortedRoots_conv`
(`Convolution/Moments.lean:248`, unconditional) makes `t ↦ ‖γ°(t)‖²` exactly quadratic along
`t ↦ (α + t•u, β + t•v)`, so `defect = ⟨γ°, (γ°)''⟩`; after centering (`J_L 1 = J_R 1 = 1` and
column sums 1) the claim is exactly `‖J_L u° + J_R v°‖² ≤ ‖u°‖² + ‖v°‖²` — "Ω is a contraction on
the separately centered sphere", which is Corollary 1.3. Checked by hand at `n = 2`: with
`α = (−a,a)`, `β = (−b,b)` the output is `γ = (−√(a²+b²), √(a²+b²))` and
`defect = (aδv − bδu)²/(2(a²+b²))`, pure Cauchy–Schwarz, vanishing exactly on the radial line —
which matches the split locus. At `n = 3` it should follow from the existing closed formula
`sum_sq_jacobian_three` (`Outlook/Stability.lean`), since `Jw` there is pinned by `sum_jacobian`,
`sum_mul_balance_jacobian` and `sum_sq_mul_balance_jacobian`. General `n` needs
`⟨(γ°)^k, Jw⟩` for `k ≥ 3`, where `sum_pow_mul_balance_jacobian`'s hypothesis fails — central
moments stop adding at the fourth — so it would have to go through the finite free cumulants, and
the resulting bordered-Hankel positivity may be equivalent to the representation itself. The user
is not aware of a representation-free proof. Open research question, not a plan item.

## The Hermitian route: decided, and spec'd

The user chose Fallback A after M0 closed M3. The thesis (Hanselka, *Characteristic Polynomials of
Selfadjoint Matrices*, Konstanz 2015, `https://d-nb.info/1112605010/34`, 132 pp., downloaded to the
scratchpad as `thesis.pdf`/`thesis.txt`) turns out to carry a **full** Hermitian development, not
the one-paragraph sketch of arXiv §7. It is `*`-graded throughout: chapter 1 does involutions,
`*`-orderings, `*`-real valuations and Hermitian forms, and the main theorems are stated for
`k ∈ {ℝ, ℂ}` at once, the real symmetric case being the trivial involution.

### The pivotal step is *easy*, not merely unjustified

The plan recorded arXiv §7's claim "`Δ̃` is already a Hermitian square" as asserted with no
justification. The thesis gives it, and the reason is better than expected. Thesis p. 49:

> **2-Divisibility in the Narrow Class Group.** The following is based on Theorem 2.3 in the case
> `k = ℝ` … **The fact that the case `k = ℂ` is trivial, makes the proof of existence of Hermitian
> representations much more elementary.**
>
> **Theorem 2.4.** … for any divisor `D ∈ (Div K)*` we have `[D]⁺ ∈ im h⁺` if and only if
> (a) either `S(ℝ) ≠ ∅` and `D` is even in all real points, (b) or `S(ℝ) = ∅`, `k = ℝ` and
> `4 | deg D`, (c) or `S(ℝ) = ∅` and `k = ℂ`.

with proof, for `k = ℂ`: *"Also obvious is the case `k = ℂ`"* and *"(c) In this case we obviously
have `(Div K)* = h(Div K)`."* **The mathematical reason:** `h = 1 + *`, and for `k = ℂ` the
involution is *nontrivial*, so it pairs `P` with `P*` and merely halves the multiplicity at the
`*`-fixed primes — a `*`-invariant divisor that is even at the fixed primes is `h(E)` **on the
nose, as a divisor**, with no class group anywhere. For `k = ℝ` the involution is trivial, `h = 2`,
and one needs genuine 2-divisibility, i.e. Theorem 2.3 = Frey. Thesis §4.4 says the same from the
other side: *"Another case where the theory behind Theorem 2.11 is not required is the case of real
rooted and hyperbolic polynomials, since there is no real ramification at all."*

**So the Hermitian route does not weaken Theorem 4.1 — it never needs it.** And the hypothesis it
does need, "`Δ̃` is even at every `*`-fixed prime", is **already proved in this package**:
`count_codifferent_eq_zero` (`HeltonVinnikov/ClassGroup.lean:101`) gives order `0`, via
`ms:hv-unramified`.

**The `*`-fixed primes are exactly the primes over real points.** `B̃ = B[i]`, `B̃|B` is quadratic,
and a prime `p` of `B` splits iff `-1` is a square in `κ(p)`; `κ(p)` is a finite extension of `ℝ`,
so `κ(p) ∈ {ℝ, ℂ}`, and `P* = P` ⟺ `κ(p) = ℝ` ⟺ `p` lies over a real point. That is precisely the
dichotomy `exists_algebraMap_X_sub_C_mem` (`ClassGroup.lean:120`) already formalizes.

### Thesis §4.1 — read, and it does *not* change the framing

*"if `S₁ = A + iB ∈ Herₙ(ℂ[x])` is a spectral representation of `f ∈ ℝ[x]`, then
`S₂ := [[A, −B], [B, A]] ∈ Sym₂ₙ(ℝ[x])` is a spectral representation of `f²`."* That is the
[PV13, Cor. 5.1] doubling and it delivers `f²`, not `f` — so it is not a back door to the real
symmetric theorem, and the package keeps its one `sorry`. What changes is what rests on it.

### Milestone plan

| # | where | content |
|---|---|---|
| **H1** — **done**, see the follow-up section | `ToMathlib/RingTheory/DedekindDomain/HermitianSquare.lean` and three transport modules below it | For a Dedekind domain `S` with a ring involution `σ` and a nonzero fractional ideal `Δ` with `σΔ = Δ` and `count v Δ` even whenever `σv = v`: `∃ I ≠ 0, σI * I = Δ`. **Pure ideal theory, no class group.** |
| **H2** — **done**, see the follow-up section; the file is `HermitianSquare.lean`, not `HermitianClassGroup.lean`, because no class group occurs in it | `HeltonVinnikov/HermitianSquare.lean` | Instantiate at `B̃ = ComplexNormalization f`: the `*`-fixed primes are those over real points, where `ms:hv-unramified` applies. Yields `Δ̃ = I* I`. |
| **H3** — **done**, see the follow-up section; three modules, not one (`ToMathlib/FieldTheory/RatFunc/Complex.lean`, `HeltonVinnikov/ComplexCodifferent.lean`, `HeltonVinnikov/HermitianCodifferent.lean`) | `HeltonVinnikov/HermitianCodifferent.lean` | Hermitian Bender: the Hermitian trace form `(a,b) ↦ Tr(a*b)` restricted to `I` is unimodular. Mirrors `ms:hv-codifferent`; model is `FractionalIdeal.dualSubmodule_eq_self_iff`. Also closes H2's gap: `Δ·B[i] = Δ(B[i]|ℂ[x])`. |
| **H4** — **done**, see the follow-up section; **no `HermitianHarder.lean` was written in `ToMathlib/`**: the four modules of `ms:hv-harder` were moved to `ToMathlib/LinearAlgebra/SesquilinearForm/` and generalized from bilinear to sesquilinear instead, so the real and the Hermitian theorem are one theorem. The instantiation is `HeltonVinnikov/HermitianHarder.lean` | `ToMathlib/LinearAlgebra/SesquilinearForm/Harder.lean`, `HeltonVinnikov/HermitianHarder.lean` | Hermitian Harder–Djoković (thesis Cor. 1.25; Djoković 1976): a unimodular Hermitian form over `k[x]` is pseudo-Euclidean `⟨±1,…,±1⟩`; positive definiteness at one real point pins every sign to `+1`. Mirrors `ms:hv-harder` and its three `ToMathlib/` modules. |
| **H5** — **done**, see the follow-up section; the conclusion is written `Mᵀ.map Polynomial.complexConjEnd = M`, `Matrix.conjTranspose`'s own definition with `star` replaced, since Mathlib has no `Star` on `Polynomial` | `HeltonVinnikov/HermitianMain.lean` | Assembly: `∃ M ∈ Herₙ(ℂ[x])`, `M.charpoly = f`. |
| **H6** — **done**, see the follow-up section; two modules in `HeltonVinnikov/` (`HermitianDegree.lean`, `HermitianStatement.lean`), one in `ToMathlib/`, and `Curve/Pencil.lean` and `Curve/Defect.lean` generalized in place from real symmetric to Hermitian over `RCLike` | `HeltonVinnikov/HermitianStatement.lean`, `Curve/` | Degree bound (`∑ᵢⱼ Sᵢⱼ conj Sᵢⱼ = coeff(n−1)² − 2coeff(n−2)`, the same Frobenius route as `Degree.lean`), rehomogenisation, a Hermitian `Represents`, and the rewiring of `defect_nonneg` / `defect_eq_zero_iff`. |
| **H7** | book, README, `CLAUDE.md` | M4, plus the new milestone boxes. |

### Design decisions taken up front

* **The involution is an explicit `RingEquiv`, not a `StarRing` instance.** Installing `Star` on a
  concrete ring that already carries `Algebra ℝ` risks exactly the instance displacement recorded
  for `Algebra.complexToReal`; and `ToMathlib/` states things over the weakest hypotheses anyway.
* **No conjugate-fractional-ideal API has to be built — Mathlib already has it.** The first
  estimate here was ~100 lines, on the grounds that `FractionalIdeal.map`/`mapEquiv` take an
  `R`-**algebra** map with the base fixed pointwise while `σ` moves `B̃`. That was wrong:
  **`FractionalIdeal.ringEquivOfRingEquiv K L (f : R ≃+* S) : FractionalIdeal R⁰ K ≃+*
  FractionalIdeal S⁰ L`** (`Mathlib/RingTheory/FractionalIdeal/Operations.lean:953`) transports
  along a *base ring equivalence*, via `semilinearEquivOfRingEquiv`, and being a `RingEquiv` it
  gives `map_mul` for free. Its base-field companion is
  `IsFractionRing.ringEquivOfRingEquiv` (`Localization/FractionRing.lean:433`), with
  `ringEquivOfRingEquiv_refl`, `_symm`, `_comp` and a monoid hom `ringEquivOfRingEquivHom`. So the
  involution enters as a plain `σ : A ≃+* A` with `∀ a, σ (σ a) = a`, and `conj σ` is an
  abbreviation for Mathlib's transport.
* **The prescribed-valuation construction is `count_finsuppProd`**
  (`Mathlib/RingTheory/DedekindDomain/Factorization.lean:512`), with
  `finprod_heightOneSpectrum_factorization'` (l. 557) to recover an ideal from its counts. The
  orbit transversal is got from a classical `LinearOrder` on `HeightOneSpectrum`:
  `exps v = if σv = v then count v Δ / 2 else if v < σv then count v Δ else 0`. (The alternative,
  well-founded induction peeling one non-fixed prime off the support at a time, also works and
  needs no order; take it if the order route fights the finsupp.)
* **`count` of a conjugate** is got by transporting `finprod_heightOneSpectrum_factorization'`
  through the ring equiv and reading the exponents back off with `count_finprod` (l. 521):
  `count w (conj σ I) = count (σ⁻¹ w) I`. No new uniqueness lemma is needed.
* **The statements were typechecked before committing to the design** (project method, CLAUDE.md;
  scratch file `scratchpad/spec/H1.lean` run through `lake env lean` *from inside the project* —
  from outside it picks the default elan toolchain and dies with "incompatible header"). All four
  H1 declarations — `HeightOneSpectrum.mapEquiv`, `conj`, `conj_coeIdeal`, `count_conj`,
  `exists_conj_mul_eq` — elaborate with no errors, only the expected `sorry` warnings.
* **`I* I` versus the relative norm.** `I·σI = N(I)·B̃`, so H1 could be phrased as "`Δ` is a
  relative norm". Not taken: Mathlib's `Ideal.relNorm` has no such identity, so it would be a
  detour, not a shortcut.

## Dead ends and things not to repeat

* **Plaumann–Vinzant is not a route to the real symmetric theorem.** Their "elementary approach"
  (JSC 57 (2013) 48–60) delivers **Hermitian** matrices, by their own abstract, and rests on
  Bézout's theorem for plane curves, which Mathlib also lacks. The book already records the
  smoothness obstacle; the Hermitian-only conclusion is the more decisive one.
* **The elementary-substitute search stays closed.** `records/20260917_180012` records that for a
  smooth curve `Δ = (1/f'(t̄))` is principal but `f'` alternates in sign along the branches over a
  real point, so what is missing is exactly the correction by a divisor class. Nothing found this
  session changes that; the note should be amended rather than deleted when M4 rewrites the prose.
* **Riemann–Roch alone cannot give divisibility**, so any account that only cites RR has a hidden
  input: divisibility by `n` needs, given effective `F` of degree `ng`, an effective `G` of degree
  `g` with `nG ∼ F`, and inside `Sym^{ng}X` the system `|F|` has dimension `ng − g` against the
  `g`-dimensional locus `{nG}` — expected intersection dimension `0`, so non-emptiness is an
  intersection number, not a dimension count. This is why `vaca22`'s sorry-free Riemann–Roch
  contains nothing about `Cl⁰`.
* **Weakening the hypothesis does not help**, re-confirmed: `hdiv` is applied
  (`ToMathlib/RingTheory/DedekindDomain/NarrowClassGroup.lean:222`) only to classes of *primes* of
  `B[i]` over nonreal points, but squares form a subgroup and primes generate, so that is the same
  statement as 2-divisibility — as `records/20260917_180012` already said.
* **Do not turn the real form back into a direct `ℂ` application**, and do not install
  `Algebra ℂ (ComplexCurveField f)` on the concrete ring when M2/M3 are written:
  `Algebra.complexToReal` (priority 900) displaces `Subalgebra.algebra'` (priority 500).

## Mathlib names looked for this session

Found: `Ideal.inertiaDeg_tower`, `Ideal.inertiaDeg'_eq_inertiaDeg`, `ValuationSubring`,
`ClassGroup.extendedHom`, `CommRing.Pic`, `ClassGroup.equivPic`, `Matrix.IsHermitian.eigenvectorUnitary`
and `Mathlib/Analysis/Matrix/Spectrum.lean`, `Set.integer` (S-integers),
`IsDedekindDomain.selmerGroup`, `Mathlib/RingTheory/DedekindDomain/FiniteAdeleRing.lean`,
`divisibleByOfSMulRightSurj`, `QuotientAddGroup.divisibleBy`, `Function.Surjective.divisibleBy`,
`IsAlgClosed.eval_surjective`, `finite_of_finite_type_of_isJacobsonRing` (Zariski's lemma).

Missing: everything in §3 above, plus — worth adding to `ToMathlib/` independently of this
project — surjectivity of `ClassGroup.extendedHom` for a localization and the description of its
kernel, and exactness of the Selmer sequence (a `TODO` in Mathlib's own
`SelmerGroup.lean`).

## Open `sorry`s

Unchanged: exactly one, `HeltonVinnikov.classGroup_exists_pow_eq`
(`HeltonVinnikov/Hanselka.lean:99`). No Lean file of the package was edited under this prompt;
the follow-up prompt below adds four `ToMathlib/` modules and edits nothing else.

# Follow-up prompt — H1

> Now work on H1. Please take special care of the correctness of definitions and theorems along
> with code quality as the codebase is getting large.

## What was written

Four `ToMathlib/` modules, **376 lines** (about half of it docstrings), all four registered in
`ToMathlib.lean`. Nothing in `FiniteFreeCurves/`, `Walsh/`, `Fujie/` or `HeltonVinnikov/` was
touched; `lake build` is clean
(3935 jobs, no errors, no linter warnings) and the package's `sorry` count is still exactly one.

| module | destined for | content |
|---|---|---|
| `RingTheory/DedekindDomain/Ideal/Lemmas.lean` | the same Mathlib file, where `HeightOneSpectrum` is defined | `HeightOneSpectrum.map σ v` (the image of a height-one prime under `σ : A ≃+* B`), `mapEquiv`, `map_refl`/`map_map`/`map_symm_map`/`map_map_symm`/`map_injective`/`map_involutive` |
| `RingTheory/FractionalIdeal/Operations.lean` | the same Mathlib file, where `ringEquivOfRingEquiv` is defined | `mem_ringEquivOfRingEquiv`, `ringEquivOfRingEquiv_coeIdeal`, `ringEquivOfRingEquiv_involutive` |
| `RingTheory/DedekindDomain/Factorization.lean` | the same Mathlib file, where `count` is defined | `eq_of_forall_count_eq`, `count_ringEquivOfRingEquiv` |
| `RingTheory/DedekindDomain/HermitianSquare.lean` | a new Mathlib file | `count_ringEquivOfRingEquiv_of_involutive`, **`exists_ringEquivOfRingEquiv_mul_eq`**, `exists_ringEquivOfRingEquiv_mul_eq_iff`, and two `private` combinatorial helpers |

The theorem H1 was spec'd to deliver:

```lean
theorem exists_ringEquivOfRingEquiv_mul_eq (hσ : Function.Involutive σ) (hΔ : Δ ≠ 0)
    (hinv : ringEquivOfRingEquiv F F σ Δ = Δ)
    (heven : ∀ v : HeightOneSpectrum A, v.map σ = v → Even (count F v Δ)) :
    ∃ I : FractionalIdeal A⁰ F, I ≠ 0 ∧ ringEquivOfRingEquiv F F σ I * I = Δ
```

## Correctness: what was done beyond "it compiles"

* **The statement is proved sharp, not merely sufficient.** `exists_ringEquivOfRingEquiv_mul_eq_iff`
  is the full characterization — a nonzero `Δ` is `σ(I)·I` **iff** it is `σ`-invariant and even at
  the `σ`-fixed primes. So neither hypothesis is stronger than the truth, and neither is vacuous
  (`Δ = 1` satisfies both). `hΔ : Δ ≠ 0` is genuinely load-bearing in the `iff`: at `Δ = 0` the
  right-hand side holds (`σ(0) = 0`, `count v 0 = 0` is even) and the left-hand side fails.
* **Two smoke tests, run in the scratchpad.** Instantiating at `σ = RingEquiv.refl A` recovers the
  classical statements in both directions: a nonzero fractional ideal with all orders even
  `IsSquare`, and a square has even order everywhere. Both go through in four lines, which is the
  cheapest evidence that the orbit bookkeeping is not off by a factor of two.
* **`#print axioms`** on all five public theorems: `[propext, Classical.choice, Quot.sound]` — no
  `sorryAx`.
* **Hypotheses minimised**, per `CLAUDE.md`. `HeightOneSpectrum A` needs only `[CommRing A]`
  (the structure is `@[nolint unusedArguments]` in its Dedekind instance), so the whole transport
  module is stated over commutative rings, with no `IsDedekindDomain` anywhere — the
  `unusedSectionVars` linter is what pointed this out. `count_ringEquivOfRingEquiv` needs no
  `I ≠ 0`: both sides vanish at `I = 0`.

## The proof, and the one real design question

The mathematics is unique factorization and nothing else. `σ` acts on `HeightOneSpectrum A` with
orbits of size one or two; `σΔ = Δ` makes `count · Δ` constant on each orbit, so on a two-element
orbit `{v, σv}` the whole exponent goes on `v` and none on `σv`, and at a fixed prime it is halved
— which is where `Even` is used. Then `eq_of_forall_count_eq` finishes.

**The one real question was how to choose a distinguished element in each two-element orbit**, a
use of choice that has to be *constant on orbits*, so no pointwise `Classical.choice` will do.
Three options were weighed:

1. **A `LinearOrder` on `HeightOneSpectrum A`** and `exps v = … if v < σ v …`. Rejected: the only
   source of one is `WellOrderingRel`, which lives in `Mathlib/SetTheory/Cardinal/Order.lean` —
   an absurd import for a `RingTheory/DedekindDomain` file, and the merge cost would be real.
2. **Well-founded induction peeling one orbit off the finite support at a time.** Works, needs no
   order, but the exponent function changes at each step, so the induction has to generalise over
   `Δ`; measured at roughly twice the lines.
3. **Taken: `Quotient.out` for the orbit relation.** `v ≈ w ↔ v = w ∨ v = σ w` is an equivalence
   relation in eight lines, and `c v := (Quotient.mk s v).out = v` is a transversal: `Quotient.mk_out`
   gives `o v ∈ {v, σ v}` and `⟦σ v⟧ = ⟦v⟧` gives `o (σ v) = o v`, whence exactly one of `c v`,
   `c (σ v)` unless `σ v = v`. That is `exists_transversal`; `exists_add_comp_eq` then builds
   `f v = if σ v = v then e v / 2 else if c v then e v else 0`. Both are `private` — they are
   proof infrastructure with one user, and `ToMathlib/` already has five other `private theorem`s.

## Mathlib names, found and missing

**Found and used:** `Ideal.map_isPrime_of_equiv` (an *instance*, so `map`'s `isPrime` field is one
term), `Ideal.map_eq_bot_iff_of_injective`, `RingEquiv.coe_ringHom_refl` / `coe_ringHom_trans`,
`RingEquiv.self_trans_symm` / `symm_trans_self` (**not** `@[simp]`, which is why `map_symm_map` and
`map_map_symm` earn their own `@[simp]`), `RingEquiv.symm_apply_eq`,
`FractionalIdeal.ringEquivOfRingEquiv` with `_apply_val`, `_trans_apply`, `_refl`, `_spanSingleton`,
`IsFractionRing.ringEquivOfRingEquiv` / `semilinearEquivOfRingEquiv` and their `_algebraMap`
lemmas, `FractionalIdeal.count_finprod` / `count_finsuppProd` / `count_mul` / `count_zero` /
`finite_factors` / `finprod_heightOneSpectrum_factorization'` / `coeIdeal_ne_zero`,
`Ideal.mem_map_iff_of_surjective`, `MulEquivClass.map_finprod`, `finprod_comp_equiv`, `map_zpow₀`,
`EmbeddingLike.map_ne_zero_iff`, `Set.Finite.preimage`, `Finset.prod_ne_zero_iff`,
`finprod_eq_prod_of_mulSupport_subset`, `Quotient.mk_out` / `Quotient.sound` / `Quotient.out`.

**Missing from Mathlib, hence the four modules:** any functoriality of `HeightOneSpectrum` at all
(`grep` for `HeightOneSpectrum` with `map`/`comap`/`equiv` finds only `Rat.HeightOneSpectrum.primesEquiv`
and the number-field `equivHeightOneSpectrum`); `ringEquivOfRingEquiv` applied to an integral ideal;
any `count` of a transported ideal; and the rigidity `eq_of_forall_count_eq` (Mathlib proves
`I = ∏ᶠ v, v ^ count v I` but never draws the corollary that the orders determine the ideal).

## Traps hit, for the next session

* **`rw [ringEquivOfRingEquiv_apply_val]` does not fire** on a goal produced by `← mem_coe`: the
  two `↑` are different coercions and Mathlib states those lemmas under
  `set_option backward.isDefEq.respectTransparency.types false`. The cure is to state the
  submodule equation as a `have` with the type ascribed — `(↑(…) : Submodule B F') = …` — and `rw`
  with *that*.
* **`open IsDedekindDomain.HeightOneSpectrum` inside `namespace FractionalIdeal` is a trap**:
  `map`, `map_symm_map`, `map_involutive` all collide with `FractionalIdeal`'s own names, and the
  first symptom was `map_symm_map` resolving to the `AlgEquiv` version and failing to rewrite.
  Qualify instead; `v.map σ` is unambiguous through dot notation.
* **`refine ⟨fun v ↦ P v, ?_, ?_⟩` leaves the goals beta-unreduced**, so `rw` inside them fails
  with "did not find an occurrence"; the same bit `simp only [h0, zpow_zero]` versus
  `rw [h0, zpow_zero]` under a `Function.mulSupport` binder. Term-mode (`congrArg`, `Eq.trans`)
  sidesteps it entirely and is what `exists_transversal` uses.
* **A section `variable (F F' : Type*)` makes `F` an explicit argument** of every lemma that
  mentions it, so `ringEquivOfRingEquiv_involutive F hσ I`, not `… hσ I` — the error is the
  confusing "argument `hσ` … is expected to have type `Type ?u`".
* `set_option … in` still goes **before** the docstring (already in `CLAUDE.md`; hit again).
* `lake env lean` on a file whose `ToMathlib` dependency has never been built fails with
  "object file … does not exist" (already in `CLAUDE.md`; hit again) — build the dependency, or
  `lake build` the module itself.
* `lia` proves `(k + k) / 2 + (k + k) / 2 = k + k` over `ℤ` without help, so `Even` needs no
  `Int.ediv_mul_cancel` gymnastics.

## Census and what is owed

`CLAUDE.md`'s `ToMathlib/` census is updated in the same session: **ninety modules, two hundred
and seventy-one lemmas and sixteen definitions** (recomputed mechanically, `^theorem` outside
comments, which does not count `private theorem`). `FiniteFreeCurves/` still imports thirty-five
`ToMathlib` modules — unchanged, since nothing downstream consumes H1 yet.

**Owed to H7, deliberately not done now:** the book. Appendix A.1.3's file table and the chapter-2
`ToMathlib` census both drift by four modules, but the coherent unit of book work is the H1–H7
milestone boxes together with the chapter 14 §3 prose, and adding file rows for a milestone the
book does not yet describe would be worse than leaving them. H7 must therefore visit: Appendix
A.1.3, the chapter-2 census, the `ms:hv-classgroup` box
(`papers/chapter-14/section-3/subsection-4.tex:670`), the "a word on size" paragraph (ll. 877–903),
the missing "fourth proof" open question owed to `papers/chapter-15/section-1/`, `README.md` and
Appendix A.1.1/A.2.1.

## Open `sorry`s after H1

Still exactly one: `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:99`).
H1 does not touch it and was never going to — the Hermitian route's whole point is that the
chain it feeds never needs Theorem 4.1.

# Follow-up prompt — H2

> Now work on H2. Please take special care of the correctness of definitions and theorems along
> with code quality as the codebase is getting large.

## What was written

One new module of the subproject, plus two small moves into existing ones.

| module | lines | content |
|---|---|---|
| `HeltonVinnikov/HermitianSquare.lean` (new) | 305 | `conjField`, `conj`, `sqrtNegOne`, `conjIdeal`, `complexCodifferent`, the fixed-prime dichotomy and **`exists_conj_mul_eq_complexCodifferent`** |
| `HeltonVinnikov/Codifferent.lean` | +5 | `isUnit_two` |
| `HeltonVinnikov/ClassGroup.lean` | +3 / −7 | the `IsFractionRing (ComplexNormalization f) (ComplexCurveField f)` instance; the inline six-line proof that `2` is a unit replaced by `isUnit_two` |

The theorem:

```lean
theorem exists_conj_mul_eq_complexCodifferent (hf : f.Monic) (hr : RealRootedFamily f) :
    ∃ I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f), I ≠ 0 ∧
      conjIdeal f I * I = complexCodifferent f
```

with `conjIdeal f = FractionalIdeal.ringEquivOfRingEquiv _ _ (conj f)` and
`complexCodifferent f = FractionalIdeal.extendedHom _ _ (codifferent f)`, i.e. `Δ(B|ℝ[x]) · B[i]`.
**It is unconditional**: `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for every
one of the module's eight public theorems, including the main one. The hypotheses `hf`/`hr` enter
only through `RealRootedFamily.not_dvd_differentIdeal` (Milestone `ms:hv-unramified`).

## The mathematics, and why it is short

Three facts are fed to H1's `FractionalIdeal.exists_ringEquivOfRingEquiv_mul_eq`.

1. **`conj` is an involution of `B[i]` fixing `B`.** Built as
   `AdjoinRoot.liftAlgHom` sending `i ↦ -i`, packaged with `AlgEquiv.ofAlgHom` (the map is its own
   inverse), then restricted to the integral closure with Mathlib's
   **`AlgEquiv.mapIntegralClosure`** — which exists, so no `Subalgebra.map` bookkeeping was needed.
2. **`Δ·B[i]` is `*`-invariant.** `Δ` is the inverse of the different, so
   `complexCodifferent * (𝔡·B[i]) = 1`; the extended different is `*`-invariant because it comes
   from `B`, which `*` fixes pointwise (`Ideal.map_map` plus
   `conj ∘ algebraMap B B[i] = algebraMap B B[i]`); applying `conjIdeal` to the product identity
   and cancelling gives the invariance. **No inverse is ever pushed through a ring hom** — see the
   traps below.
3. **Its order at a `*`-fixed prime is `0`.** Let `V* = V` and `v = V ∩ B`. If `-1 ≡ c²` mod `v`
   then `(i − c)(i + c) = −1 − c² ∈ V`, so one factor `x` lies in `V`; but
   `x − x* = 2i` in *both* cases, and `2i` is a unit of `B[i]`, so `V = ⊤`, contradiction. Hence
   `−1` is not a square in `κ(v)`, so `exists_algebraMap_X_sub_C_mem` puts `v` over a real point
   `x − a`, where `ms:hv-unramified` says `v ∤ 𝔡`. Then `V ∤ 𝔡·B[i]`, because `𝔡·B[i] ⊆ V` would
   give `𝔡 ⊆ V ∩ B = v` (`Ideal.map_le_iff_le_comap`), and the order is `0`.

That the two cases of step 3 collapse to the *same* element `2i` (rather than needing `2c ∈ V`,
then `c ∈ V`, then `i ∈ V`) is what makes the proof eight lines instead of twenty.

## Correctness: what was done beyond "it compiles"

* **The involution is proved not to be the identity**, `conj_sqrtNegOne_ne : conj f (sqrtNegOne f)
  ≠ sqrtNegOne f`. This is not decoration. With `conj = id` the main theorem would still be
  *provable* — every prime is then fixed and the proof gives order `0` at all of them — but it
  would be asserting `Δ̃ = I²`, the real statement, which is exactly what needs the class group. So
  a wrong `conj` is invisible to the theorem, and the lemma is the only thing that rules it out.
  It also *is* the mathematical reason the route works, and the docstring says so.
* **The sharp form applies verbatim.** H1's `exists_ringEquivOfRingEquiv_mul_eq_iff` was
  instantiated at `conj f` in a scratch file: for any nonzero `Δ`, `∃ I ≠ 0, I* I = Δ` **iff**
  `Δ* = Δ` and the order at every `*`-fixed prime is even. So the two hypotheses supplied here are
  necessary as well as sufficient — the statement is not accidentally weak.
* **The statement was re-read with every abbreviation unfolded** (`conjIdeal`,
  `complexCodifferent`, `codifferent` all expanded by hand in a scratch `example`), and it
  typechecks against `exists_conj_mul_eq_complexCodifferent`. `abbrev`s hide a lot; this is the
  cheap way to see what was actually proved.
* **Simp confluence** checked for the five new `@[simp]` lemmas: the two routes from
  `↑(conj f (sqrtNegOne f))` (via `conj_sqrtNegOne` or via `coe_conj` + `coe_sqrtNegOne` +
  `conjField_root`) agree, and `simp` closes both.
* **No name collides.** A script comparing every `theorem`/`def` name across `HeltonVinnikov/`
  caught `isIntegral_root`, which `Main.lean` already uses for "`t̄` is integral over `ℝ[x]`";
  ours is now `isIntegral_root_X_sq_add_one`. The collision is invisible when building the module
  alone — it surfaces only when the subproject root module imports both.

## The one honest gap, and where it belongs

`complexCodifferent` is *defined* as `Δ(B|ℝ[x]) · B[i]`, not as the codifferent of `B[i] | ℂ[x]`,
which is what the Hermitian trace form of H3 is dual for. The two agree:

    𝔡(B[i]|ℂ[x]) = 𝔡(B[i]|ℝ[x]) = 𝔡(B[i]|B) · 𝔡(B|ℝ[x])·B[i] = 𝔡(B|ℝ[x])·B[i],

both intermediate differents being trivial because `ℂ[x] = ℝ[x][i]` and `B[i] = B[i]` are étale
(`disc = −4`, a unit). Mathlib has the transitivity,
`IsDedekindDomain.differentIdeal_eq_differentIdeal_mul_differentIdeal`. **It is not proved here**,
because it needs `ℂ[x]`, `RatFunc ℂ` and the AKLB instances for them installed on the concrete
rings — a chunk of plumbing of the size of `Codifferent.lean`'s — and nothing in H2 depends on it.
H3 needs it and should do it. The module docstring states this explicitly rather than letting the
name `complexCodifferent` imply more than is proved.

Deciding this took most of the design time. The alternative was to build the `ℂ[x]` tower now and
define `Δ̃` intrinsically, which is the "right" definition; it was rejected because (a) H2's own
three hypotheses are provable without it, (b) the `ℂ[x]`-structure is exactly what H3 needs anyway
and would be built twice, and (c) `Algebra ℂ` on a concrete ring that already carries `Algebra ℝ`
is the recorded `Algebra.complexToReal` trap, so that plumbing wants a milestone's care, not a
corner of this one.

## Design decisions

* **The file is `HermitianSquare.lean`, not the plan's `HermitianClassGroup.lean`.** There is no
  class group in it, and a name that says otherwise would be actively misleading about the one
  thing the milestone is for. It also matches its `ToMathlib/` counterpart.
* **`conj` is a bare `RingEquiv`, `conjField` a bare `AlgEquiv`** — no `Star`/`StarRing` instance,
  for the `Algebra.complexToReal` displacement reason recorded in `CLAUDE.md`, and because H1 is
  stated for a `σ : A ≃+* A`.
* **`conjIdeal` is an `abbrev`** for `ringEquivOfRingEquiv _ _ (conj f)`, so that the milestone's
  statement reads `conjIdeal f I * I = complexCodifferent f` rather than a 100-character term.
  Being reducible, H1's lemmas still apply to it by `exact`; `rw` needs a `show` first.
* **`isUnit_two` moved down to `Codifferent.lean`**, where `Normalization f` is defined, and
  `ClassGroup.lean`'s six-line inline proof of the same fact deleted in favour of it. The new
  proof is three lines (`2 = algebraMap (C 2)` and `Polynomial.isUnit_C`) instead of the old
  `IsUnit.of_mul_eq_one` with an explicit `C 2⁻¹` inverse.
* **`IsFractionRing (ComplexNormalization f) (ComplexCurveField f)` went to `ClassGroup.lean`**,
  beside the other four `ComplexNormalization` instances, not into the new module: a reader
  looking for what is known about that ring should find it in one place.

## Mathlib names, found and missing

Found and used, all of which would have cost real work to rebuild:

* **`AlgEquiv.mapIntegralClosure`** (`RingTheory/IntegralClosure/IsIntegralClosure/Basic.lean`) —
  an `AlgEquiv` of the ambient ring restricts to the integral closures. With
  `AlgHom.mapIntegralClosure` and `integralClosure_map_algEquiv` beside it.
* **`IsDedekindDomain.HeightOneSpectrum.under A w`** (`DedekindDomain/Ideal/Lemmas.lean:1221`,
  `@[simps]`) — the prime below, for `[Algebra.IsIntegral A B]`. Do not rebuild it.
* **`FractionalIdeal.extendedHom L B`** (`FractionalIdeal/Extended.lean`) — extension of a
  fractional ideal along `A ⊆ B` as a `RingHom`, with `extendedHom_eq_zero_iff` and
  `extendedHom_coeIdeal_eq_map`. It needs `[IsTorsionFree A B]` and **no `IsScalarTower`**.
* `AdjoinRoot.liftAlgHom` with `liftAlgHom_root` and `AdjoinRoot.algHom_ext`;
  `FractionalIdeal.coe_ideal_mul_inv`; `Ideal.map_eq_bot_iff_of_injective`;
  `Ideal.eq_top_of_isUnit_mem`; `Ideal.dvd_iff_le`; `Ideal.map_le_iff_le_comap`;
  `monic_X_pow_add_C`; `Polynomial.isUnit_C`.

Found and deliberately *not* used yet:
`IsDedekindDomain.differentIdeal_eq_differentIdeal_mul_differentIdeal` (transitivity of the
different, `DedekindDomain/Different.lean:569`) — it is what H3 will need for the gap above.

Missing, and worth noting for a later session: there is **no `count` of an extended fractional
ideal** (`count V (extendedHom I) = e(V/v) · count v I`) anywhere in Mathlib. H2 does not need it
— the argument goes through the product identity `Δ̃ · (𝔡·B[i]) = 1` instead — but it is the
natural lemma and would be a good `ToMathlib/` addition if a later milestone wants it.

## Traps hit, for the next session

* **`inv_mul_cancel₀` does not fire on `FractionalIdeal (Normalization f)⁰ (CurveField f)`,
  although it fires for an abstract Dedekind domain.** The `Inv` in the goal is
  `FractionalIdeal.instInvNonZeroDivisors`; the one in `inv_mul_cancel₀` comes from the
  `FractionalIdeal.semifield` instance, and over the *concrete* ring Lean will not identify them
  (`apply` reports the two `Inv.inv`s side by side; the `GroupWithZero` instance itself is found,
  `inferInstance` succeeds). `map_inv₀` fails the same way. **Use
  `FractionalIdeal.coe_ideal_mul_inv` and phrase the argument with products**: `Δ * 𝔡 = 1`
  instead of `Δ = 𝔡⁻¹`. Uniqueness of the
  inverse is then `mul_right_cancel₀`, which does work, the `Mul` and `Zero` being the
  `CommSemiring` ones.
* **`rw` will not see through an `abbrev`.** `rw [codifferent_eq_inv_differentIdeal]` finds
  nothing in a goal displayed as `complexCodifferent f`; a `change` to the unfolded form first
  fixes it — and it must be `change`, not `show`, or `linter.style.show` fires.
* **`rw [← extendedHom_coeIdeal_eq_map]` leaves `K` a metavariable** (the fraction field of the
  *source* ring is invisible on the right-hand side). Pass `(K := CurveField f)`.
* **`pow_two` rewrites the `X ^ 2` inside the polynomial `X ^ 2 + 1`**, and the motive is then
  not type-correct because a `Fact (Irreducible (X ^ 2 + 1))` instance depends on it. State the
  square as a term, `(pow_two _).trans (root_mul_root f)`; that is what `root_sq` is for.
* **`mul_neg` and `simp` do not fire on `a * -b` in a `Subalgebra`** (`simp` reports "made no
  progress"); `ring` does. Use `rw [show a * -b = -(a * b) by ring]`.
* **`IsUnit.of_mul_eq_one` takes only the cofactor and the proof**, not both factors.
* A `theorem` declared while `variable (f)` is in force takes `f` explicitly even when quoted
  from a later `variable {f}` section — `map_differentIdeal_ne_bot f`, not
  `map_differentIdeal_ne_bot`.
* **Default heartbeats are not enough for two declarations** and the failure is not a timeout
  message but `failed to synthesize FaithfulSMul …` / `failed to synthesize AddMonoidHomClass …`:
  the nested integral closures `B[i] ⊆ L(i)` over `B ⊆ L` make instance search slow, exactly as
  `ClassGroup.lean` already records. `set_option synthInstance.maxHeartbeats 1000000 in` (and
  `maxHeartbeats` for one of them) with the explanatory comment **between** the two `set_option`
  lines, which is where `linter.style.setOption` wants it.
* **A scratch file that re-opens a `namespace` does not re-open its `variable`s.** Appending a
  second `namespace HeltonVinnikov … end` block to a working draft produced eleven bogus
  `failed to synthesize Fact (Irreducible …)` errors.
* `lake env lean` does not apply `lakefile.toml`'s options, so a draft that passes there can still
  fail three ways under `lake build`: the linters, the heartbeat budgets, and duplicate names.
  All three happened this time.

## Census and what is owed

`CLAUDE.md`'s `ToMathlib/` census is **unchanged** — H2 adds no `ToMathlib` module. `CLAUDE.md`'s
`HeltonVinnikov/` paragraph gained a compact description of the Hermitian chain and of what H1 and
H2 deliver, since a later session needs to know the module exists and what it does *not* prove.

**Still owed to H7, deliberately not done now:** everything in the book, as listed under H1's
"Census and what is owed", plus a milestone box for H2 itself.

## Open `sorry`s after H2

Still exactly one: `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:99`).
`lake build` from clean: 3936 jobs, no errors, one warning — that `sorry`. Nothing in H1 or H2
reaches `sorryAx`, and nothing downstream changed: the real chain
(`ClassGroup.lean` → `Main.lean` → `Hanselka.lean`) is untouched apart from the two moves above.

---

# Follow-up prompt — H3

> Now work on H3. Please take special care of the correctness of definitions and theorems along
> with code quality as the codebase is getting large.

H3 is the Hermitian counterpart of `ms:hv-codifferent`, and it also owes H2's one deliberate gap:
that `Δ·B[i]`, defined there as an *extension*, really is the codifferent of `B[i] | ℂ[x]`, which
is what a Hermitian trace form is dual for. Both are done, in three modules.

| module | lines | what it holds |
|---|---|---|
| `ToMathlib/FieldTheory/RatFunc/Complex.lean` (new) | 349 | the complex line over the real one: `ℂ[x] \| ℝ[x]` and `ℂ(x) \| ℝ(x)` |
| `ToMathlib/RingTheory/DedekindDomain/Different.lean` (+35) | 216 | three lemmas: a trivial different, its codifferent, and the dual of `I` without `I⁻¹` |
| `HeltonVinnikov/ComplexCodifferent.lean` (new) | 254 | `ℂ[x]` and `ℂ(x)` inside `L(i)`, the AKLB instances, and `Δ·B[i] = Δ(B[i]\|ℂ[x])` |
| `HeltonVinnikov/HermitianCodifferent.lean` (new) | 345 | the Hermitian trace form and Bender's lemma for it |

The milestone theorem:

```lean
theorem bijective_hermTraceFormToDual
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) :
    Function.Bijective (hermTraceFormToDual h)
```

and the gap:

```lean
theorem complexCodifferent_eq_dual : complexCodifferent f = dual ℂ[X] (RatFunc ℂ)
    (1 : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f))
```

**Everything is unconditional**: `#print axioms` on all seventy new public declarations gives
`[propext, Classical.choice, Quot.sound]`.

## The mathematics

**The gap.** `Δ(B[i] | ℝ[x])` can be computed along either of two towers, and Mathlib has
transitivity of the *codifferent* directly — `FractionalIdeal.dual_eq_dual_mul_dual`, which is
much cheaper to apply than `differentIdeal_eq_differentIdeal_mul_differentIdeal` because it does
not drag in `Algebra.IsSeparable (FractionRing A) (FractionRing C)` and the `FractionRing.liftAlgebra`
local instances. Along `ℝ[x] ⊆ B ⊆ B[i]` it gives `Δ(B[i]|ℝ[x]) = Δ(B[i]|B) · Δ·B[i]`, and along
`ℝ[x] ⊆ ℂ[x] ⊆ B[i]` it gives `Δ(B[i]|ℝ[x]) = Δ(B[i]|ℂ[x]) · (Δ(ℂ[x]|ℝ[x])·B[i])`. Both
intermediate codifferents are `1`, because both intermediate extensions adjoin a square root of
`-1` to a ring in which `2` is invertible: `L(i) = L[i]`, the minimal polynomial of `i` is
`X² + 1`, and its derivative at `i` is `2i`, a unit — so `aeval_derivative_mem_differentIdeal`
plus `Ideal.eq_top_of_isUnit_mem` gives `𝔡 = ⊤` in one line each. Hence
`Δ·B[i] = Δ(B[i]|ℂ[x])`.

**Bender, Hermitian.** With `h(a,b) = Tr_{L(i)|ℂ(x)}(a* b)`, the Hermitian dual of `I` is the
`*`-twist of the ordinary trace dual, so unimodularity is *pure ideal arithmetic*: the trace dual
of `I` is `J` exactly when `J·I = Δ`, and H2 delivers `I*·I = Δ`, so the trace dual of `I` is `I*`
(`dual_eq_conjIdeal`). Conjugation is then a bijection `I → dual I`, and composing it with the
perfect pairing of a lattice with its dual (`dualSubmoduleToDual_bijective`, the `ToMathlib/`
resolution of Mathlib's own TODO, already used by the real chain) gives the milestone. So the
Hermitian half of Bender needs **no new duality theory at all** — only the observation that
`{z : Tr(z* I) ⊆ ℂ[x]}` is `σ` applied to `{z : Tr(z I) ⊆ ℂ[x]}`.

**The complex line.** Everything about `ℂ[x] | ℝ[x]` and `ℂ(x) | ℝ(x)` comes from one
decomposition, `p = a + i b` with `a` and `b` real, proved by `Polynomial.induction_on'` over
monomials (`z = z.re + i z.im`), with uniqueness by comparing coefficients. From it: the basis
`1, i` of `ℂ[x]` over `ℝ[x]` and — after clearing a denominator with its conjugate, `p/q = p q̄ / q q̄`
with `q q̄` real — of `ℂ(x)` over `ℝ(x)`, whence `[ℂ(x) : ℝ(x)] = 2`; that `ℝ(x)` is formally real
(if `-1 = c²` then `(i − c)(i + c) = 0`, so `i` is in `ℝ(x)`, against the independence of `1, i`);
irreducibility of `X² + 1`; `Algebra.adjoin (RatFunc ℝ) {i} = ⊤`; and the minimal polynomial of
`i` over `ℝ[x]`, by `minpoly.isIntegrallyClosed_eq_field_fractions` and `Polynomial.map_injective`.

**`ℂ[x]` inside `L(i)`.** `Complex.liftAux` sends `i` to the adjoined root, `Polynomial.eval₂`
extends it to `ℂ[x]` with `X ↦ x`, and the map is injective because for `p ≠ 0` the product
`p · p̄` is a nonzero polynomial *with real coefficients* (`Polynomial.lifts_iff_coeff_lifts` and
`Complex.conj_eq_iff_real`) whose image is the image of `p` times something, and `ℝ[x] → L(i)` is
injective since it factors through the field `ℝ(x)`. `IsFractionRing.lift` then gives `ℂ(x)`.
`[L(i) : ℂ(x)] = deg_t f` because the complexification doubles both `[L(i) : ℝ(x)]` and
`[ℂ(x) : ℝ(x)]`.

## Correctness: what was done beyond "it compiles"

* **`#print axioms` on all seventy new public declarations** → `[propext, Classical.choice,
  Quot.sound]`. No `sorryAx`. The package's `sorry` count is unchanged at one.
* **The definitions are pinned by checkable equations, and those equations were checked.** A
  scratch file (`scratchpad/h3/check.lean`) proves, from the library and nothing else:
  the gap theorem with every `abbrev` written out by hand (`extendedHom … (dual ℝ[X] (RatFunc ℝ) 1)
  = dual ℂ[X] (RatFunc ℂ) 1`); that `complexLattice I` really is `I` (`Iff.rfl`); that
  `hermTraceForm` is the *unique* `ℂ[x]`-element with `algebraMap c = Tr(a* b)`, so the choice
  hidden in `dualSubmoduleParing` is harmless; that the diagonal of the form is conjugation-fixed;
  and that `[ℂ(x):ℝ(x)] = 2` and `[L(i):ℂ(x)] = deg_t f`. The `ℂ[x]`-structure on `L(i)` is pinned
  by two `@[simp]` lemmas, `algebraMap_complexPolynomial_C` (`z ↦ z`) and
  `algebraMap_complexPolynomial_X` (`X ↦ x`), added for exactly that reason.
* **The conjugation is proved not to be the identity**, twice:
  `RatFunc.complexConj_complexI_ne` and, in the check file, the same for `ℂ[x]`. This is the H2
  guard repeated: with a trivial conjugation every statement here would still be *provable* — it
  would just be the symmetric bilinear theory wearing a Hermitian name.
* **Simp confluence was checked, and it found two real defects.** `Polynomial.complexConj_apply`
  was `@[simp]`, which unfolded `complexConj` before `complexConj_algebraMap` could fire; and
  `complexConj_algebraMap`'s left-hand side mentions `algebraMap ℝ[X] ℂ[X]`, which `simp` unfolds
  to `Polynomial.map` because the instance is a `RingHom.toAlgebra`, so as a `@[simp]` lemma it
  could never fire at all. The first is no longer `@[simp]`; the second keeps its `rw`-friendly
  form and is mirrored by `Polynomial.complexConj_map_ofReal` in the simp-normal spelling.
* **No name collides.** A script comparing every `theorem`/`def`/`instance` name across
  `HeltonVinnikov/` reports 120 names, all distinct.
* `lake build` from clean: 3940 jobs, no errors, one warning — the documented `sorry`. No line
  over 100 characters in any Lean file.

## Design decisions

* **Three modules, not one.** The `ℝ[x] ⊆ ℂ[x] ⊆ ℂ(x)` material mentions no object of this
  project, so by the `ToMathlib/` rule it is not this project's mathematics; and the `f`-dependent
  tower is a different concept from the Hermitian form, so it gets its own module. The record's
  plan named one file; three is what "one concept per file" asks for.
* **Real `ℂ[X]` and `RatFunc ℂ`, not an `AdjoinRoot` stand-in.** The tempting cheap route is
  `ComplexRatFunc f := AdjoinRoot (X² + 1 : (RatFunc ℝ)[X])` and its integral closure: every AKLB
  instance would then come free from `integralClosure.*`, exactly as in `Codifferent.lean`, with
  no injectivity to prove and no new `Algebra` instance on a Mathlib type. It was rejected because
  CLAUDE.md's "use Mathlib's definition whenever one exists" outranks convenience, because H5 and
  H6 need actual `ℂ` at the end and the isomorphism would have to be built anyway, and because a
  theorem about a ring only *isomorphic* to `ℂ[x]` is a worse statement to leave in a library.
* **`Algebra ℝ[X] ℂ[X]` is a new global instance** — in `ToMathlib/`, for this one pair of rings.
  Mathlib has no `SMul ℝ[X] ℂ[X]` at all (checked), so nothing competes with it; the *generic*
  `Algebra R[X] S[X]` is what Mathlib cannot have, because at `S = R` it would clash with
  `Algebra.id R[X]` without being definitionally equal to it.
* **No `Star` instance anywhere.** Mathlib has none on `Polynomial`, so `Matrix.IsHermitian` is
  not available over `ℂ[x]`; and installing one on the concrete rings is the shape of the
  `Algebra.complexToReal` trap. The conjugations stay explicit `RingEquiv`s, as in H1 and H2,
  which also keeps them in the form `FractionalIdeal.ringEquivOfRingEquiv` wants.
* **`hermTraceFormToDual` is the primary object and `hermTraceForm` an `abbrev` for its
  application.** Linearity in the second argument is then `map_smul` on a `Module.Dual` element
  rather than a lemma, and unimodularity is a statement about a map, which is the shape H4 will
  consume — the same shape as `bijective_scaledTraceForm` in the real chain.
* **The fractional ideal `I` is a binder of every statement, not a section variable.** This is a
  performance decision with a large effect: see the traps below.

## What H3 does *not* do

It does not build a Hermitian analogue of `LinearMap.BilinForm` — no semilinear `BilinForm` type,
no `IsHermitian` predicate on forms. The form is a plain function with its four laws proved
separately, because the only consumer is H4 and the only thing H4 needs is a Gram matrix and the
bijection. If H4 turns out to want more structure, it should be added there, over variables.

It also does not state the form's additivity in the first argument; `hermTraceForm_smul_left` is
the one semilinearity law proved. Additivity is `map_add` on the underlying `dualSubmoduleToDual`
composed with conjugation, and is a two-line lemma whenever it is first needed.

## Mathlib names, found and missing

Found and used, several of which would have cost real work to rebuild:

* **`FractionalIdeal.dual_eq_dual_mul_dual`** — transitivity of the *codifferent*, in
  `DedekindDomain/Different.lean`. This is the lemma the H2 record expected to reach through
  `differentIdeal_eq_differentIdeal_mul_differentIdeal`; the codifferent form is strictly cheaper.
* **`aeval_derivative_mem_differentIdeal`** — `f'(x) ∈ 𝔡` when `L = K[x]`. With
  `Ideal.eq_top_of_isUnit_mem` this is the whole of "an étale quadratic extension has trivial
  different", in two lines.
* `minpoly.isIntegrallyClosed_eq_field_fractions`, `Polynomial.map_injective`,
  `minpoly.eq_of_irreducible_of_monic`, `AdjoinRoot.adjoinRoot_eq_top`, `AdjoinRoot.mk_self`.
* `Complex.liftAux`, `Complex.liftAux_apply_I`, `Complex.algHom_ext`, `Complex.conjAe`,
  `Complex.conj_eq_iff_real` — all in `Mathlib/LinearAlgebra/Complex/Module.lean` (not `Analysis`).
* `IsFractionRing.lift` with `lift_algebraMap`, `IsFractionRing.div_surjective`,
  `IsFractionRing.ringEquivOfRingEquiv` with `ringEquivOfRingEquiv_algebraMap`,
  `IsLocalization.ringHom_ext`, `IsIntegralClosure.of_isIntegrallyClosed` (an *instance*),
  `isIntegral_trans`, `IsIntegral.tower_top`, `Module.Finite.of_restrictScalars_finite`.
* `Polynomial.lifts_iff_coeff_lifts`, `Polynomial.mapEquiv`, `starRingAut`,
  `LinearIndependent.pair_iff`, `Submodule.mem_span_pair`, `Matrix.range_cons_cons_empty`,
  `RatFunc.mapRingHom`, `traceForm_nondegenerate`, `Algebra.trace_eq_of_equiv_equiv`.

Missing, and now in `ToMathlib/`:

* `Algebra R[X] S[X]` in any form, and any `Star` instance on `Polynomial`.
* Anything about `ℂ(x) | ℝ(x)` as a quadratic extension.
* `differentIdeal_eq_top_of_isUnit_aeval_derivative` and
  `FractionalIdeal.dual_one_eq_one_of_differentIdeal_eq_top` — the two-line packaging of the
  above, worth having because the pattern recurs.
* `FractionalIdeal.dual_eq_iff_mul_eq_dual_one` — "the trace dual of `I` is `J` iff `J I = Δ`".
  This exists to keep `I⁻¹` out of concrete proofs; see the traps.

Still missing and still not needed: `count` of an extended fractional ideal (noted in H2).

## Traps hit, for the next session

* **The positional arguments of `Mathlib/RingTheory/DedekindDomain/Different.lean` are
  `(A K L B)`, not `(A K B L)`.** The file opens with `variable (A K : Type*) {L : Type u} {B}`;
  a later `variable (A K B L)` changes only explicitness, not order. Passing them in the written
  order produces `failed to synthesize Field ↥(Normalization f)`.
* **A section `variable {I : FractionalIdeal …}` over these rings is catastrophic.** Its type is
  re-elaborated at each declaration, at the **default** heartbeat budget, which no
  `set_option … in` can raise, and one `Algebra` query over the nested integral closures costs
  11 s. Moving `I` into each statement's binders took the module from a 500-second *failure* to a
  46-second build. The general lesson: if a section variable's type is expensive, it is not a
  section variable.
* **Inside a declaration *named* `RatFunc.foo`, a bare `X` or `C` is `RatFunc.X`/`RatFunc.C`**,
  even with `open Polynomial` in force — a dotted declaration name opens its namespace exactly as
  `namespace` does. The symptom is a stuck `IsDomain ?m`, or a type error naming `ℂ⟮X⟯`.
* **`rw` of a lemma about `conjField f x` does not fire inside a goal that writes the same map
  through its `RingHom` coercion**, `↑(conjField f) x`. `Polynomial.ringHom_ext'` and
  `Polynomial.hom_eval₂` both produce such goals; `Polynomial.induction_on'` does not, and is the
  shorter proof anyway.
* **`inv_mul_cancel₀` still diverges over the concrete fractional ideals** (the H2 trap), now at
  two million heartbeats. `FractionalIdeal.dual_eq_iff_mul_eq_dual_one` was added to `ToMathlib/`
  so that the inverse is only ever unfolded in an abstract proof.
* **A `@[simp]` lemma whose left-hand side mentions `algebraMap` of a `RingHom.toAlgebra`
  instance can never fire**, because `simp` unfolds that `algebraMap` to the underlying map
  first; and a `@[simp]` *unfolding* lemma for a definition shadows every other `@[simp]` lemma
  with that head. Both were present here and both were found by a confluence check, not by the
  build.
* `IsLocalization.ringEquiv_ext` does not exist. `traceForm_nondegenerate` is root-namespace, not
  `Algebra.`. `Mathlib.Data.Complex.Module` does not exist; the file is
  `Mathlib/LinearAlgebra/Complex/Module.lean`.
* `Polynomial.derivative_X_pow` produces `C ((n : ℕ) : R)`, a `Nat.cast`, not `OfNat`; a `show`
  written with `(2 : R)` will not match.
* With two `set_option … in` stacked, the style linter wants the comment after the
  **`maxHeartbeats`** one, before `synthInstance.maxHeartbeats` — the order used in
  `HermitianSquare.lean`, and the opposite of what reads naturally.

## A performance note worth keeping

One `typeclass inference of Algebra` query over `(ComplexNormalization f, ComplexCurveField f)`
costs about 11 seconds, and one `CommRing` query about 6; this is pre-existing (it is the same
with and without H3's new instances) and is why every declaration in the two new
`HeltonVinnikov/` modules raises both heartbeat limits. Shortcut instances
(`instance : CommRing (ComplexNormalization f) := inferInstance`) were measured and do remove the
`CommRing` cost, but they were **not** added: a second `CommRing` instance on a type that already
has one is the kind of change that is cheap to make and expensive to debug, and the build is
tolerable without it. If a later milestone needs the speed, that is the lever.

## Census and what is owed

`CLAUDE.md` is updated: the `ToMathlib/` census is now **ninety-one modules, two hundred and
ninety-seven lemmas and twenty-one definitions** (recomputed mechanically), the directory census
gains `FieldTheory/RatFunc/`, the `HeltonVinnikov/` paragraph describes H3, and the pitfalls
paragraph gains everything in "Traps hit" above.

**Still owed to H7, deliberately not done now:** everything in the book, as listed under H1's and
H2's "Census and what is owed", plus milestone boxes for H2 and H3.

## Open `sorry`s after H3

Still exactly one: `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:99`).
`lake build` from clean: 3940 jobs, no errors, one warning — that `sorry`. Nothing in H1, H2 or
H3 reaches `sorryAx`, and the real chain (`ClassGroup.lean` → `Main.lean` → `Hanselka.lean`) is
untouched.

# Follow-up prompt — H4

## Prompt

> Now work on H4. Please take special care of the correctness of definitions and theorems along
> with code quality as the codebase is getting large.

H4 is the fourth milestone of the Hermitian chain spec'd in this record: the **Hermitian
Harder–Djoković theorem**, "a unimodular Hermitian form over `k[x]` is pseudo-Euclidean
`⟨±1, …, ±1⟩`; positive definiteness at one real point pins every sign to `+1`". It consumes
exactly H3's output.

## The decision that shaped the session: one theorem, not two

The plan said `ToMathlib/LinearAlgebra/BilinearForm/HermitianHarder.lean` — a Hermitian parallel
to the real `ms:hv-harder` chain, which is four modules and 742 lines of intricate reduction
theory. **That copy was not written.** Mathlib's sesquilinear-form API already *is* the Hermitian
one:

```lean
-- Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean
structure LinearMap.IsSymm (B : M →ₛₗ[I] M →ₗ[R] R) : Prop where
  protected eq : ∀ x y, I (B x y) = B y x
```

`σ (B x y) = B y x` with `B` linear in the second argument and `σ`-semilinear in the first is
the Hermitian condition; `σ = RingHom.id` is the symmetric bilinear one. And the rest of the
vocabulary the reduction uses is defined *from* the sesquilinear version, not beside it:
`LinearMap.BilinForm.orthogonal B N` is `N.orthogonalBilin B`, `BilinForm.iIsOrtho` is
`IsOrthoᵢ`, `BilinForm.restrict B W` is `domRestrict₁₂ B W W`, and `BilinForm.isSymm_iff` bridges
the two `IsSymm`. So the four modules were **moved to
`ToMathlib/LinearAlgebra/SesquilinearForm/` and generalized in place**, and the real chain kept
working through a two-line corollary.

That is the whole of H4's `ToMathlib/` work. What it cost, per module, was: the form's type; the
first argument's `map_smul → map_smulₛₗ`; `hB.eq x y` no longer being an equation of two values
of `B` but `σ (B x y) = B y x`; and **one new hypothesis**, `hσ : ∀ p, (σ p).degree = p.degree`,
which the degree bookkeeping of `IsDominant.snoc` needs when it compares a row of the Gram matrix
with a column.

## What was written

| module | lines (was) | content |
|---|---|---|
| `ToMathlib/LinearAlgebra/SesquilinearForm/DominantDiagonal.lean` | 215 (206) | Knus VII §2.1: families with dominant diagonal, independence, reduction modulo the family, constant diagonal and orthogonality when unimodular |
| `ToMathlib/LinearAlgebra/SesquilinearForm/Reduction.lean` | 213 (207) | Knus VII (2.2.1): Djoković's lexicographic descent |
| `ToMathlib/LinearAlgebra/SesquilinearForm/Orthogonal.lean` | 118 (104) | splitting off a vector of unit value; an isotropic vector of a unimodular form yields one of value `1` |
| `ToMathlib/LinearAlgebra/SesquilinearForm/Harder.lean` | 127 (104) | `LinearMap.exists_basis_isOrthoᵢ_isUnit`, and the bilinear corollary |
| `HeltonVinnikov/HermitianHarder.lean` | 214 (new) | the instantiation at `ℂ[x]` |
| `ToMathlib/FieldTheory/RatFunc/Complex.lean` | 365 (349) | `+ Polynomial.complexConjEnd`, `+ degree_complexConj` |
| `HeltonVinnikov/HermitianCodifferent.lean` | 361 (345) | `+ Module.Free`, `+ Module.Finite` for `complexLattice I` |

The four `ToMathlib/LinearAlgebra/BilinearForm/{DominantDiagonal,Reduction,Orthogonal,Harder}.lean`
are deleted; `DualLattice.lean` and `Properties.lean` stay there, because they are about bilinear
forms and nothing else.

### The theorem, in `ToMathlib/`

```lean
theorem LinearMap.exists_basis_isOrthoᵢ_isUnit {K : Type*} [Field K] [NeZero (2 : K)]
    {σ : K[X] →+* K[X]} {M : Type*} [AddCommGroup M] [Module K[X] M] [Module.Free K[X] M]
    [Module.Finite K[X] M] {B : M →ₛₗ[σ] M →ₗ[K[X]] K[X]} (hB : B.IsSymm)
    (hu : Function.Bijective B) (hσ : ∀ p : K[X], (σ p).degree = p.degree) :
    ∃ b : Basis (Fin (finrank K[X] M)) K[X] M, B.IsOrthoᵢ b ∧ ∀ i, IsUnit (B (b i) (b i))
```

and, keeping its name and its mathematical content so that `ms:hv-harder` and its consumer need
no proof change, `LinearMap.BilinForm.exists_basis_iIsOrtho_isUnit`, the case where `σ` is
`RingHom.id` (the proof is `exists_basis_isOrthoᵢ_isUnit (BilinForm.isSymm_iff.1 hB) hu fun _ ↦
rfl`). One spelling in it did have to change: `B.iIsOrtho b` no longer elaborates, because
`BilinForm` is an `abbrev` for `BilinMap R M R` and dot notation looks for `LinearMap.iIsOrtho`,
so the conclusion says `LinearMap.BilinForm.iIsOrtho B b`. The book's displayed statement tracks
that.

### The milestone, in `HeltonVinnikov/`

```lean
theorem exists_basis_hermTraceForm_eq_ite_one
    {I : FractionalIdeal (ComplexNormalization f)⁰ (ComplexCurveField f)}
    (h : conjIdeal f I * I = complexCodifferent f) {a : ℝ}
    (hpos : ∀ x, 0 ≤ ((hermTraceForm h x x).eval ((a : ℂ))).re) :
    ∃ b : Basis (Fin f.natDegree) ℂ[X] (complexLattice I),
      ∀ i j, hermTraceForm h (b i) (b j) = if i = j then 1 else 0
```

with two theorems before it: `exists_basis_hermTraceForm_eq_ite_C`, the diagonal a nonzero
**real** constant `C (d i : ℂ)`, and `exists_basis_hermTraceForm_eq_ite_sign`, the diagonal
`±1` — the *pseudo-Euclidean* normal form, which is Djoković's own statement and needs no
positivity hypothesis.

## The mathematics

Three things carry the milestone, and only the second is specific to the Hermitian case.

**The diagonal is real.** A diagonal entry `hermTraceForm h (b i) (b i)` is fixed by the
conjugation (`complexConj_hermTraceForm` at `a = b`), and it is a unit of `ℂ[x]`, i.e. `C z`
with `z ≠ 0`. `complexConj (C z) = C (conj z)` and `C` is injective, so `conj z = z`, so
`z = (d : ℂ)` with `d = z.re` real and nonzero.

**The diagonal normalizes to `±1`.** Rescaling `b i` by a unit `u` of
`ℂ[x]` — that is, by a nonzero complex constant — changes the diagonal entry to `σ(u) u d`, and
`σ(u) u = |u|²` ranges over *all* positive reals, so only the sign of `d` is an invariant:
`d ↦ d/|d| = ±1`, by `u = |d|^{-1/2}`. [**Corrected during H5's code review.** This paragraph
originally read "not to a square class … this is exactly where a Hermitian form parts company
with a symmetric one, whose diagonal is only pinned modulo squares", and that is false in this
setting: over `ℝ[x]` the units are `ℝ*`, whose squares are `ℝ_{>0}`, so the *symmetric*
diagonal is pinned to its sign too and `HeltonVinnikov/Harder.lean` rescales by `(√d)⁻¹` in
exactly the same way. The square-class obstruction is real only over a base whose squares are a
proper subgroup of its units. The docstrings of `HeltonVinnikov/HermitianHarder.lean` and the
`CLAUDE.md` paragraph carried the same error and were corrected with it.] Both steps go through
one helper,
`exists_basis_hermTraceForm_eq_ite_C_mul`, which rescales by an arbitrary nonzero real family
and multiplies the diagonal by its squares; `±1` and `+1` are two instances of it.

**Positivity at one real point pins the sign.** `hermTraceForm h x x` has real coefficients, so
its value at a real point is real; `0 ≤ (…).re` at `x = b i` reads `0 ≤ d i`, and with `d i ≠ 0`
that is `0 < d i`, whence `u = (d i)^{-1/2}`. This is the Hermitian analogue of the real
`exists_basis_scaledTraceForm_eq_ite_one`, and its hypothesis is what H5 owes, as `ms:hv-main`
owes the real one.

## Correctness: what was done beyond "it compiles"

The checks are in three places: `axioms.lean` and `checkC.lean` in the scratchpad, run with
`lake env lean`, and a temporary `HeltonVinnikov/Check.lean` built with `lake build` and then
deleted (a copy is in the scratchpad). The split is forced, not stylistic: a scratch file cannot
state the hypothesis `conjIdeal f I * I = complexCodifferent f` at all — see "Traps hit" — so
everything that mentions it had to be checked from inside the project.

**`#print axioms` on every new or moved public declaration** — the nineteen of
`ToMathlib/LinearAlgebra/SesquilinearForm/`, the three added to
`ToMathlib/FieldTheory/RatFunc/Complex.lean`, the nine of `HeltonVinnikov/HermitianHarder.lean`,
and `finrank_complexLattice` — reports `[propext, Classical.choice, Quot.sound]`, thirty-two for
thirty-two. The same file re-checks the two consumers of the *real* theorem,
`exists_basis_scaledTraceForm_eq_ite_C` and `_eq_ite_one` (still unconditional), and
`FiniteFree.heltonVinnikov` (still `sorryAx`, and nothing else has joined it).

**The conjugation is not the identity**, so none of this is the symmetric theorem wearing a
Hermitian name: `Polynomial.complexConjEnd ≠ RingHom.id ℂ[X]`, because `C i ↦ C (-i)`. H3 proved
the same guard for `ℂ(x)`; this is its `ℂ[x]` half, and it is the guard that matters here,
because `σ` is what the whole generalization turns on.

**Mathlib's `IsSymm` really is the Hermitian condition.** `LinearMap.isSymm_def` is quoted in the
check file as `B.IsSymm ↔ ∀ x y, σ (B x y) = B y x` for `B : M →ₛₗ[σ] M →ₗ[R] R`, so the reader
does not have to take the identification on trust.

**`hermForm` is H3's form and no other.** Checked in the project module:
`algebraMap ℂ[X] (RatFunc ℂ) (hermForm h a b)` is `Tr_{L(i)|ℂ(x)}(a* b)`, and the three laws hold
of it — conjugate-linear left, `ℂ[x]`-linear right, and Hermitian. This is what says that the
bundling into a `→ₛₗ` did not quietly change the form.

**The milestone with every abbreviation unfolded.** The same module derives, from
`exists_basis_hermTraceForm_eq_ite_one` and nothing else, that `I` — written out as
`(↑I).restrictScalars ℂ[X]`, not as `complexLattice I` — has a `ℂ[x]`-basis `b` of size
`deg_t f` with

```lean
Algebra.trace (RatFunc ℂ) (ComplexCurveField f) (conjField f (b i) * b j) = if i = j then 1 else 0
```

— no `hermTraceForm`, no `hermForm`, no `complexLattice`. The `±1` form is unfolded the same way.

**The real theorem is unchanged**, twice over: `HeltonVinnikov/Harder.lean` compiles with both
proofs untouched (only its import line moved), and `checkC.lean` — which needs none of the
concrete rings, so `lake env lean` handles it — restates
`LinearMap.BilinForm.exists_basis_iIsOrtho_isUnit` by hand in the shape `ms:hv-harder` displays.
`checkC.lean` also restates the sesquilinear theorem with `IsSymm` unfolded to
`∀ x y, σ (B x y) = B y x` and `IsOrthoᵢ` to `∀ i j, i ≠ j → B (b i) (b j) = 0`, so that what is
proved can be read without either definition.

**Simp confluence.** The two new `@[simp]` lemmas are `complexConjEnd_apply` (which normalizes
the `RingHom` form to the `RingEquiv` form, where all of H3's API lives — the opposite direction
would shadow it, which is the defect H3's own review found) and `degree_complexConj`. They are
confluent with H3's `complexConj_map_ofReal`: on `degree (complexConj (p.map ofReal))` both
routes give `degree (p.map ofReal)`. `example (p : ℂ[X]) : (complexConjEnd p).degree = p.degree :=
by simp` is in the check file.

**Mechanical.** `awk 'length > 100'` over every file touched; a name-collision scan over
`HeltonVinnikov/` (123 distinct names, the only repeat being the namespace `RealRootedFamily`);
`lake build` from the top, 3941 jobs, one warning; and `make` in `papers/` with all four guards,
plus a 400 dpi render of every page the session changed.

## Design decisions

**Generalize in place, do not copy.** Argued above. The alternative was 742 duplicated lines of
a proof nobody wants to maintain twice. The cost was re-verifying every one of those lines
against a changed form type, which the build does.

**Carry `hσ` as a hypothesis rather than prove it.** Every ring *automorphism* of `K[X]`
preserves degree (units are the nonzero constants, so `σ` restricts to a field automorphism of
`K`, and `σ X` must have degree `1` for `σ` to be onto). That is a true and pleasant lemma —
about 40 lines — but it is not needed: the two instantiations supply `hσ` in one line each
(`fun _ ↦ rfl` and `Polynomial.degree_complexConj`), and requiring `σ` to be bijective would
*narrow* the theorem for no gain. Recorded here so the next session does not rediscover the
question.

**`Polynomial.complexConjEnd` beside `Polynomial.complexConj`.** `M →ₛₗ[σ] N` wants a `RingHom`
and H3 defined the conjugation as a `RingEquiv` (which `complexConj_involutive` needs). Mathlib
has exactly this pair for `star`: `starRingAut` and `starRingEnd`. So the `RingHom` form is a
named definition, with `complexConjEnd_apply` as its `@[simp]` normalization back to
`complexConj`, where all the API lives.

**`hermForm` is a bundled map, `hermTraceForm` stays the vocabulary.** H3 deliberately left the
Hermitian form as a function with its laws proved separately, and said that H4 should add the
structure if it wanted it. It wanted it — `LinearMap.IsSymm` and `Function.Bijective B` are
stated about a bundled `B`. `hermForm h` is that bundle, its coercion is `hermTraceFormToDual h`
*by definition*, and every statement of the milestone is still phrased in `hermTraceForm`, so
nothing downstream has to learn a second name. The one law H3 had left unstated,
left-additivity, is `hermTraceForm_add_left`.

**Positivity as `0 ≤ (… .eval (a : ℂ)).re`, not as an order on `ℂ`.** Mathlib's `ComplexOrder`
would read better (`0 ≤ z`), but the value here is provably real and the `.re` form is what both
the proof (`(C (d i : ℂ)).eval a` has real part `d i`) and H5 will handle without importing a
scoped order instance.

## What H4 does *not* do

* **No Hermitian `Curve/Pencil.lean`, and no Gram-matrix lemma.** The sesquilinear analogue of
  `LinearMap.BilinForm.repr_eq_apply` (`ToMathlib/LinearAlgebra/Basis/Bilinear.lean`) is what H5
  opens with, and its variance — `b.repr x i = B (b i) x`, the *linear* slot second — should be
  fixed where it is used rather than guessed here.
* **No proof that `hpos` holds.** That is H5: over a real point `a` at which `f` splits over
  `ℝ((x-a))`, `L(i) ⊗ ℂ((x-a)) ≅ ∏ ℂ((x-a))` and `Tr(x̄x) = ∑ |xⱼ|² ≥ 0`. H4 takes it as a
  hypothesis exactly as `ms:hv-harder` takes the real one.
* **No `IsHermitian` predicate and no Hermitian matrix.** `Matrix.IsHermitian` needs a `Star`
  instance on `ℂ[X]`, which Mathlib does not have (recorded in H3); H5 will carry the
  conjugation explicitly, as everything in this chain does.
* **No change to the real chain.** `HeltonVinnikov/Harder.lean` is the same two theorems with
  the same proofs; only its import line and its docstring moved.

## Mathlib names, found and missing

**Found, and decisive:** `LinearMap.IsSymm` for `M →ₛₗ[I] M →ₗ[R] R` with `isSymm_def`,
`IsSymm.domRestrict` and `BilinForm.isSymm_iff`; `Submodule.orthogonalBilin` with
`mem_orthogonalBilin_iff`; `LinearMap.IsOrthoᵢ` with `isOrthoᵢ_def`; `LinearMap.domRestrict₁₂`
with `domRestrict₁₂_apply`; `LinearMap.map_smulₛₗ`. Also `Complex.conj_eq_iff_re`,
`Polynomial.C_injective`, `Polynomial.degree_map_eq_of_injective`, `Polynomial.isUnit_iff`,
`Basis.unitsSMul` with `unitsSMul_apply`, `Units.map`, `Module.finBasis`.

**Missing:** Harder's theorem and Djoković's reduction in *any* generality — which is why
`ToMathlib/LinearAlgebra/SesquilinearForm/` exists — and, as H3 already recorded, any `Star`
instance on `Polynomial`.

## Traps hit, for the next session

* **`LinearMap.BilinForm` is `protected`.** Inside `namespace LinearMap` the short name is out of
  scope, so a file that states a `BilinForm` corollary there needs `open LinearMap (BilinForm)`;
  and because `BilinForm R M` is an `abbrev` for `LinearMap.BilinMap R M R`, dot notation
  `B.iIsOrtho b` resolves to the nonexistent `LinearMap.iIsOrtho` — write
  `LinearMap.BilinForm.iIsOrtho B b`.
* **`Mathlib.LinearAlgebra.Dimension.StrongRankCondition` does not reach `Module.finBasis`.**
  That is `Mathlib/LinearAlgebra/Dimension/Free.lean`, which imports `StrongRankCondition` and
  `FreeModule/Finite/Basic.lean`, so importing `Free` alone is both necessary and enough. The old
  bilinear modules got `finBasis` transitively through `BilinearForm/Properties.lean`, which the
  sesquilinear ones no longer import; the symptom is `Unknown constant Module.finBasis`.
* **In the semilinear slot, `map_smul` must become `map_smulₛₗ`**, which produces `σ c • B x`.
  Everything in the *second* argument is unchanged, which is why the reduction theory — all of
  which computes with `B (v i) u` — generalized without touching a single degree argument.
* **`rw [← map_ofNat σ 2]` in a goal mentioning `⅟(2 : R)` is "motive is not type correct"**,
  because the `Invertible 2` instance argument of `⅟2` depends on the `2` being abstracted.
  Rewrite *forward* inside a `calc` step instead: `σ ⅟2 * 2 = σ (⅟2 * 2)` by
  `rw [map_mul, map_ofNat]`, then `invOf_mul_self`.
* **`simpa using LinearMap.congr_fun hy ⟨n, hn⟩` stops closing the restricted-form goal** once
  `B.restrict W` is spelled `B.domRestrict₁₂ W W`: `domRestrict₁₂_apply` is a `rfl` lemma but not
  a `simp` lemma, so it has to be passed.
* **A `refine` that supplies a function literal leaves later goals with an un-beta-reduced
  `(fun i ↦ e) i`.** `split_ifs` then reports "no if-then-else conditions to split" and `rw [← h]`
  cannot find its pattern, although both would work on the reduced form. `exact` closes such a
  goal by defeq, and a hypothesis of that shape is usable as `show P from h0`; rewriting the
  *other* side forward also works.
* **Check a merge cost transitively, with a script, not by reading headers.** Two of this
  session's first-draft claims were wrong the same way: `Mathlib/LinearAlgebra/SesquilinearForm/
  {Basic,Orthogonal}.lean` already reach `Mathlib.LinearAlgebra.Basis.Defs` (each has a closure of
  about 1020 modules), so `Basis.coord` and `Basis.repr` cost nothing. Twenty lines of Python that
  parse `^import` and take a transitive closure settle every such question in a second.
* **`pgrep -f <pattern>` and `pkill -f <pattern>` match the calling shell's own command line.**
  `pkill -f "h4/check.lean"` killed the tool call that issued it (exit code 144, taking the
  background job with it), and `until ! pgrep -f "checkA.lean"; do sleep 10; done` inside a script
  whose command line contains `checkA.lean` never terminates — the script waits for itself. Match
  on the interpreter instead (`ps -C lean`), or on a pattern the wrapper does not contain.
* **`\lean{}` is `\path`, so a Greek letter inside it is a glyph risk**; write the sentence so the
  letter is text-mode math *outside* the macro — "the case in which $\sigma$ is
  \lean{RingHom.id}", not `\lean{sigma = RingHom.id}`.
* **A scratch file under `lake env lean` cannot even state the milestone's hypothesis.**
  Elaborating the binder `(h : conjIdeal f I * I = complexCodifferent f)` makes `isDefEq` diverge
  at two million heartbeats there — the failure is in the *binder*, at the `conjIdeal`, not in
  anything the example goes on to say — while the same statement elaborates in seconds inside the
  project. The cause is the recorded difference that **`lake env lean` does not apply
  `lakefile.toml`'s `leanOptions`**, here `maxSynthPendingDepth = 3`; the recorded instance of it
  had `lake build` being the stricter of the two, and this is the other direction. So over these
  rings, check a restatement in a **temporary module inside `HeltonVinnikov/`**, built with
  `lake build HeltonVinnikov.Check` and deleted afterwards. `#print axioms` is unaffected, because
  it re-elaborates nothing, and so is anything that does not mention the concrete rings.

## Census and what is owed

`CLAUDE.md` is updated: the `ToMathlib/` census is now **ninety-one modules, three hundred lemmas
and twenty-two definitions** (recomputed mechanically; the module count is unchanged because four
modules moved rather than appeared, and the previous "two hundred and ninety-seven" was a
transcription slip — the rule counts `^theorem` *and* `^lemma`, of which there are two).
The directory census splits `LinearAlgebra/BilinearForm/` (two modules, `DualLattice.lean` and
`Properties.lean`, both genuinely bilinear) from the new `LinearAlgebra/SesquilinearForm/` (four),
the `HeltonVinnikov/` paragraph describes H4, and the pitfalls paragraph gains everything in
"Traps hit" above.

**The rename was carried through the book**, because `CLAUDE.md` requires it of a rename and a
`\file{}` that names a deleted file is a defect, not deferred prose: Appendix A.1.3's four rows
(`papers/chapter-A/section-1/subsection-3.tex`), the chapter-2 census
(`papers/chapter-2/section-1/subsection-4.tex`) and the `ms:hv-harder` box
(`papers/chapter-14/section-3/subsection-4.tex`). Two things in that box had to change beyond the
path: its displayed statement, because `B.iIsOrtho b` **no longer elaborates** (dot notation on an
`abbrev` for `BilinMap`), and its status line, because Djoković's descent is now
`LinearMap.exists_basis_isDominant_or_apply_self_eq_zero` and not
`LinearMap.BilinForm.exists_basis_isDominant_or_apply_self_eq_zero`. `make` in `papers/` is clean,
all four guards pass, and pages 20, 171, 172 and 193 — every page the session changed — were
rendered at 400 dpi and read.

**Still owed to H7, deliberately not done now:** everything in the book listed under H1's, H2's
and H3's "Census and what is owed", plus milestone boxes for H2, H3 and H4 and the file-table rows
for the six modules the Hermitian chain has added.

## Open `sorry`s after H4

Still exactly one: `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:99`).
`lake build` from the top: 3941 jobs, no errors, one warning — that `sorry`. Nothing in H1, H2,
H3 or H4 reaches `sorryAx`, and the real chain (`Codifferent.lean` → `Harder.lean` →
`ClassGroup.lean` → `Main.lean` → `Hanselka.lean`) is untouched: `HeltonVinnikov/Harder.lean`
compiles with both of its proofs unchanged, only its import line and its docstring having moved
with the file it quotes.

H5 is next: the assembly, `∃ M ∈ Herₙ(ℂ[x])` with `M.charpoly = f`. It needs three things, in
this order — the sesquilinear form of `LinearMap.BilinForm.repr_eq_apply`, the positivity
`hpos` at a real point, and the promotion of a `ℂ[x]`-basis of `I` to a `ℂ(x)`-basis of `L(i)`
(`Basis.ofIsLocalizedModule`, exactly as `ms:hv-main` does it over `ℝ`).

# Follow-up prompt — H5

## Prompt

> Now work on H5. Please take special care of the correctness of definitions and theorems along
> with code quality as the codebase is getting large.

## What was written

H5 is the assembly, and it closes the Hermitian chain. The headline is
`HeltonVinnikov.hanselka_hermitian`:

```lean
theorem hanselka_hermitian {n : ℕ} {f : ℝ[X][X]} (hf : f.Monic) (hn : f.natDegree = n)
    (hr : RealRootedFamily f) :
    ∃ M : Matrix (Fin n) (Fin n) ℂ[X],
      Mᵀ.map Polynomial.complexConjEnd = M ∧ M.charpoly = f.map (algebraMap ℝ[X] ℂ[X])
```

and `#print axioms` on it gives `[propext, Classical.choice, Quot.sound]`. **The Hermitian
Helton–Vinnikov input is now proved outright, with no class-group hypothesis anywhere.**

| file | what changed |
|---|---|
| `HeltonVinnikov/HermitianMain.lean` (**new**, 317 lines) | the assembly: positivity, generation, matrix, reduction |
| `HeltonVinnikov/Irreducible.lean` (+52/−22) | the induction generalized to `reduction_to_irreducible`; `hanselka_of_irreducible` is its instance |
| `HeltonVinnikov/Codifferent.lean` (+27) | `eval₂_algebraMap_root` (new) and `isIntegral_root` (moved down from `Main.lean`) |
| `HeltonVinnikov/Unramified.lean` (+36) | `nonneg_toLex_trace_mul_self` moved down from `Main.lean`, with a paragraph saying why |
| `HeltonVinnikov/HermitianSquare.lean` (+8) | `exists_eq_add_root_mul`: `L(i) = L ⊕ L i` |
| `HeltonVinnikov/Main.lean` (−33) | the two lemmas moved out; docstring follows them |
| `ToMathlib/LinearAlgebra/Basis/Bilinear.lean` (+43/−22) | `LinearMap.repr_eq_apply`, sesquilinear; the bilinear one is now its corollary |
| `ToMathlib/RingTheory/AdjoinRoot.lean` (+30/−8) | `AdjoinRoot.exists_eq_add_root_mul` |
| `ToMathlib/LinearAlgebra/Matrix/Charpoly/Basic.lean` (+48/−22) | the block-sum pair generalized to `Mᵀ.map σ = M`; the `IsSymm` pair now corollaries |
| `HeltonVinnikov.lean`, `CLAUDE.md`, three `papers/` files | registration and documentation |

No new `ToMathlib/` **module**: everything H5 needed there went into files that already exist,
which is the reason the module census is unchanged at ninety-one.

## The mathematics

Hanselka's §5 over `ℂ(x)` instead of `ℝ(x)`, with three steps that have content.

**The positivity.** `exists_basis_hermTraceForm_eq_ite_one` (H4) asks for
`∀ x, 0 ≤ ((hermTraceForm h x x).eval (a : ℂ)).re` at one real point `a`, and H5 supplies it at
`a = 0` as `nonneg_eval_hermTraceForm`. Two observations do it, and **neither needs a Hermitian
Sylvester theorem**:

* `Tr(x̄ x)` is fixed by the conjugation of `ℂ[x]` — it is `h(x, x)` and the form is Hermitian —
  so it is the image of a **real** polynomial `p` (`exists_algebraMap_eq_hermTraceForm_self`,
  through `Polynomial.exists_map_of_conj_eq`, which H3 had already put in `ToMathlib/`);
* writing `x = u + i v` with `u`, `v` in `L` and applying `Tr_{ℂ(x)|ℝ(x)}` to the defining
  equation `algebraMap (h(x,x)) = Tr_{L(i)|ℂ(x)}(x̄ x)` gives
  `p = Tr_{L|ℝ(x)}(u²) + Tr_{L|ℝ(x)}(v²)` (`exists_algebraMap_eq_trace_add_trace`), and each
  summand is `≥ 0` over the ordered field `ℝ⸨x⸩` by the **real** `nonneg_toLex_trace_mul_self`.

The second step is where the design pays off. Both towers `ℝ(x) ⊆ ℂ(x) ⊆ L(i)` and
`ℝ(x) ⊆ L ⊆ L(i)` compute `Tr_{L(i)|ℝ(x)}(x̄ x)`, and each contributes a factor `2`
(`Algebra.trace_algebraMap` gives `finrank • ·`, and both intermediate degrees are `2`): on the
left because `Tr(x̄ x)` is real, on the right because `x̄ x = u² + v²` lies in `L`. The two
factors cancel, so **the base change of the trace along `L ⊆ L(i)` never has to be proved** —
which would have needed the `ℝ(x)`-basis of `L` to be recognised as a `ℂ(x)`-basis of `L(i)`,
the expensive route. Finally a polynomial nonnegative in `ℝ⸨x⸩` has a nonnegative constant
coefficient (`LaurentSeries.nonneg_coeff_zero_of_nonneg_toLex`), and `p.coeff 0 = p.eval 0`.

**The generation.** `adjoin_complexRoot_eq_top`: `ℂ(x)[t̄] = L(i)`. `L = ℝ(x)[t̄]` is
`AdjoinRoot.adjoinRoot_eq_top`, so an `Algebra.adjoin_induction` puts all of `L` inside
`ℂ(x)[t̄]`; `i` is in `ℂ(x)`; and `L(i) = L ⊕ L i` finishes it. Hence
`minpoly_complexRoot`: the minimal polynomial of `t̄` over `ℂ(x)` is `f` itself, because it
divides `f` and `PowerBasis.ofAdjoinEqTop` makes its degree `[L(i) : ℂ(x)] = deg_t f`. In
particular `f` stays irreducible over `ℂ(x)` — a corollary nothing needs, but the reason the
degree count comes out.

**The matrix.** `exists_transpose_map_charpoly_eq_of_basis` is `ms:hv-main`'s last step with two
substitutions: `LinearMap.repr_eq_apply` (sesquilinear) for `LinearMap.BilinForm.repr_eq_apply`,
and `hermTraceForm_smul_conj_eq` for `scaledTraceForm_smul_left`. In an orthonormal basis `b` of
`I` the matrix of multiplication by `t̄` has entries `M i j = h(bᵢ, t̄ bⱼ)`, and
`conj (M j i) = h(t̄ bᵢ, bⱼ) = h(bᵢ, t̄ bⱼ) = M i j` — the first equality because the form is
Hermitian, the second because `t̄` is conjugation-fixed. The characteristic polynomial is `f`
because `Basis.ofIsLocalizedModule` promotes `b` to a `ℂ(x)`-basis of `L(i)`.

**The reduction.** Not rewritten: `hanselka_of_irreducible`'s strong induction was generalized
in place to `reduction_to_irreducible`, a statement about a property `P n f` of monic real
rooted families that holds for `1`, multiplies, and holds for the irreducible ones. Both chains
are now instances of it, and the multiplicativity each needs is a block sum — one σ-lemma in
`ToMathlib/` covering both.

## Correctness: what was done beyond "it compiles"

The prompt asked for special care, so the checks were run in a temporary in-project module,
`HeltonVinnikov/Check.lean`, built with `lake build` and deleted afterwards (copy in the
scratchpad). What it established:

1. **`hanselka_hermitian` carries no instance arguments.** `#check @hanselka_hermitian` prints
   `∀ {n : ℕ} {f : ℝ[X][X]}, f.Monic → f.natDegree = n → RealRootedFamily f → ∃ M, …`. The two
   `Fact`s of the section are gone, as intended: the irreducibility of `f` over `ℝ(x)` comes
   from the reduction and the irreducibility of `X² + 1` over `L` from
   `irreducible_X_sq_add_one`, both inside the proof.
2. **The milestone restated with every abbreviation unfolded** and proved from
   `hanselka_hermitian`: there is `M : Matrix (Fin n) (Fin n) ℂ[X]` with
   `∀ i j k, (starRingEnd ℂ) ((M j i).coeff k) = (M i j).coeff k` and
   `∀ k m, (M.charpoly.coeff k).coeff m = ((f.coeff k).coeff m : ℂ)`. No `complexConjEnd`, no
   `algebraMap`, no `Matrix.map`: the statement is about complex numbers and coefficients.
3. **The condition is conjugate-symmetry, not symmetry**: `!![C Complex.I]` is symmetric and
   was proved *not* to satisfy `Mᵀ.map complexConjEnd = M`. Without this the theorem would be
   satisfiable by the real symmetric matrices alone and would say nothing new.
4. **The positivity input restated without the form**: for `x` in the lattice there is
   `p : ℂ[X]` with `algebraMap p = Tr_{L(i)|ℂ(x)}(conjField x · x)` and `0 ≤ (p.eval 0).re`.
   This is the statement the chain actually needs, written with Mathlib's `Algebra.trace` and
   H2's `conjField`, and it follows from `algebraMap_hermTraceForm` and
   `nonneg_eval_hermTraceForm`.
5. **`#print axioms` on all fifteen new or moved declarations plus the six `ToMathlib` ones**:
   every one is `[propext, Classical.choice, Quot.sound]`. `FiniteFree.heltonVinnikov` still
   reaches `sorryAx` and nothing else does.
6. `lake build` from the top: 3943 jobs, no errors, one warning — the documented `sorry`.
   `awk 'length > 100'` over the changed files is empty; a duplicate-declaration scan over
   `HeltonVinnikov/` finds none; `make` in `papers/` passes all four guards and the three pages
   the session changed (159/160 and 193 in the book's numbering) were rendered at 400 dpi and
   read.

One correctness question was settled by reading rather than by Lean: **is `Mᵀ.map σ = M` the
right way to say "Hermitian"?** `Matrix.conjTranspose` is *defined* as `M.transpose.map star`
and `Matrix.IsHermitian M` as `Mᴴ = M`, so the condition is that definition with `star` replaced
by the conjugation `ℂ[x]` does not have as an instance. Entrywise it is `conj (M j i) = M i j`,
which check 2 confirms.

## Design decisions

* **No `Star` instance on `ℂ[x]`.** It would make `Matrix.IsHermitian` available and would be a
  defensible Mathlib contribution, but it is a new global instance on one of Mathlib's most
  central types, it would compete with the `Polynomial.complexConj` vocabulary that H1–H4 are
  built on, and the displacement risk recorded for `Algebra.complexToReal` is exactly the kind
  of thing a `Star` on a concrete ring invites. The condition is written out instead.
* **One σ-lemma, not a second copy**, for the block sums —
  `Matrix.exists_transpose_map_charpoly_eq_mul` for a ring endomorphism `σ` of `R`. It is
  `Matrix.IsSymm` at `σ = RingHom.id` and `Matrix.IsHermitian` at `σ = star`, so it is a genuine
  Mathlib generalization and not a workaround, and `exists_isSymm_charpoly_eq_mul` survives as a
  one-line corollary (the `IsSymm` form is what the book quotes). Same philosophy as H4's
  bilinear → sesquilinear move.
* **One induction, not two**: `reduction_to_irreducible`. The alternative was thirty duplicated
  lines in the Hermitian file.
* **Three declarations moved down** rather than imported sideways. `HermitianMain.lean` needed
  `nonneg_toLex_trace_mul_self` and `isIntegral_root`, both of which lived in `Main.lean`, the
  *real* assembly. Importing `Main.lean` from `HermitianMain.lean` would have worked — it has no
  `sorry` — but it would make the unconditional chain depend on the module that defines
  `IsClassGroupDivisible`, which is exactly the dependency the Hermitian route exists to avoid.
  So `nonneg_toLex_trace_mul_self` went to `Unramified.lean` (where `ms:hv-laurentsplit` lives
  and where it is the first of the two halves of Lemma 3.3 in the vocabulary of `L`) and
  `isIntegral_root`, with the new `eval₂_algebraMap_root` under it, to `Codifferent.lean` (where
  `CurveField` and `Normalization` are defined).
* **`complexRoot f` as a `noncomputable abbrev`.** `algebraMap (CurveField f) (ComplexCurveField
  f) (AdjoinRoot.root (f.map (algebraMap ℝ[X] (RatFunc ℝ))))` appears in five statements; the
  abbreviation is reducible, so every lemma about the underlying term still applies.
* **The sesquilinear `repr_eq_apply` has the linear slot second**, `b.repr x i = B (b i) x`, as
  H4 predicted; the bilinear one keeps its old variance `b.repr x i = B x (b i)` and is derived
  from the general one through `B.flip`. Either variance is available in the bilinear case,
  because a basis orthonormal for `B` is orthonormal for `B.flip`; the one that reads like an
  inner product was kept, so `Main.lean` did not have to change.
* **The positivity is stated at `a = 0`**, not for a general real point, because that is all the
  assembly needs and it is what the real chain does.

## What H5 does *not* do

* **No Hermitian `Curve/Pencil.lean`, no degree bound, no `Represents`.** Those are H6. H5 stops
  at a matrix over `ℂ[x]`; nothing yet says its entries are linear in `x`.
* **No Hermitian Sylvester theorem**, and none is needed: the positivity factors through the
  real one.
* **No base change of the trace** along `L ⊆ L(i)`, and no "an `ℝ(x)`-basis of `L` is a
  `ℂ(x)`-basis of `L(i)`" lemma. The doubling argument replaces both.
* **`heltonVinnikov` is untouched**, and so is its `sorry`. H5 makes a *different* theorem
  unconditional; what rests on `classGroup_exists_pow_eq` changes only when H6 rewires
  `defect_nonneg` and `defect_eq_zero_iff`.
* **No `HermitianMain` row in the book's file table and no milestone box**, consistently with
  H2–H4: the book work is H7's. What was changed in `papers/` is only what H5 made *inaccurate* —
  the `ms:hv-irreducible` box, which now names `reduction_to_irreducible`, and two Appendix A.1.3
  rows whose descriptions no longer covered their files.

## Mathlib names, found and missing

Found and used: `PowerBasis.ofAdjoinEqTop` with `ofAdjoinEqTop_gen` and `ofAdjoinEqTop_dim`
(`Mathlib/RingTheory/Adjoin/PowerBasis.lean`, over a field; `PowerBasis.ofAdjoinEqTop'` in
`Mathlib/FieldTheory/Minpoly/IsIntegrallyClosed.lean` is the version over a general base), which
together with `PowerBasis.finrank` is the short way from "`x` generates" to "`deg (minpoly) =
[S : R]`"; `Polynomial.eq_of_monic_of_dvd_of_natDegree_le`;
`Polynomial.exists_eq_X_add_C_of_natDegree_le_one`; `Polynomial.natDegree_modByMonic_lt`;
`Polynomial.modByMonic_add_div`; `Polynomial.aeval_map_algebraMap`;
`Polynomial.aeval_algHom_apply`; `Algebra.adjoin_induction`; `Algebra.adjoin_adjoin_of_tower`
(found, not needed in the end); `Algebra.trace_trace`; `Algebra.trace_algebraMap`;
`Matrix.fromBlocks_map`; `Matrix.fromBlocks_transpose`; `Matrix.transpose_submatrix`;
`Matrix.submatrix_map`; `LinearMap.flip_apply`.

Still missing, re-confirmed: **no `Star` instance on `Polynomial`** in any form, so
`Matrix.IsHermitian` is unavailable over `ℂ[x]`; and **no block-sum lemma for `IsHermitian`
matrices' characteristic polynomials** — Mathlib has `Matrix.charpoly_fromBlocks_zero₁₂` and
`Matrix.IsHermitian.fromBlocks`, but nothing combining them, which is what the σ-generalization
in `ToMathlib/` now provides for `IsSymm` and `IsHermitian` at once.

## Traps hit, for the next session

* **The H4 restatement trap is worse than recorded.** The binder
  `(h : conjIdeal f I * I = complexCodifferent f)` diverges at `isDefEq` **even under
  `lake build`** when `f` and its two `Fact`s are binders of the statement. It elaborates when
  they are *section variables* and the declaration is given four million heartbeats. So a
  restatement over these rings wants the H3 shape — `f` and the instances in a `variable` line,
  the fractional ideal in the binders — and the first attempt at `HeltonVinnikov/Check.lean`,
  which made `f` an explicit argument of the `example`, timed out at two million.
* **`ᵀ` is scoped to `Matrix`.** A file outside `namespace Matrix` that states a transpose needs
  `open scoped Matrix`; the error is `unexpected token 'ᵀ'; expected ':=', 'where' or '|'`,
  followed by a cascade of "type mismatch: `M` has type … but is expected to have type `Prop`",
  which does not mention the missing `open`.
* **`rw [map_mul]` rewrites one instantiation.** A goal containing `algebraMap (u * u)` and
  `algebraMap (v * v)` needs `simp only [map_mul]`; a `rw` leaves the second and
  `linear_combination` then reports a residual `(algebraMap v)^2 - algebraMap (v * v) = 0`,
  which reads like a wrong coefficient and is not.
* **`AdjoinRoot.mk_C` produces `of g`**, and `ring` treats `of g` and `algebraMap R (AdjoinRoot
  g)` as different atoms although `AdjoinRoot.algebraMap_eq` is `rfl`. `simp only
  [algebraMap_eq]` before the `ring`.
* **`Polynomial.modByMonic_add_div p q` takes the polynomial `q`**, not a `Monic` proof; passing
  `hg` gives "has type `g.Monic` of sort `Prop` but is expected to have type `R[X]`".
* **The `rw` motive hazard again**: `rw [eq_X_add_C_of_natDegree_le_one hle]` rewrites the
  `p %ₘ g` inside the coefficients on the *other* side of the goal as well. Use
  `Polynomial.exists_eq_X_add_C_of_natDegree_le_one` and keep the pair opaque, as
  `records/20260921_043053` recommends for every function of its argument.
* **`LinearMap.flip_apply B m n` is `B.flip n m = B m n`** — the arguments in the order of the
  *unflipped* form. A `.trans` chain built the other way round is an application type mismatch;
  `rw [LinearMap.flip_apply]` is the way.
* **`Polynomial.eq_of_monic_of_dvd_of_natDegree_le hp hq hdvd hdeg` concludes `q = p`**, the
  divisor last, so proving `minpoly … = f.map …` needs a `.symm`; without it the unifier assigns
  `p := f.map` and reports the first argument as wrong.
* `Matrix.map_zero` needs the proof `f 0 = 0` passed explicitly (`Matrix.map_zero _ (map_zero σ)`),
  and the two zero blocks of `fromBlocks M₁ 0 0 M₂` have *different types*, so a `rw` clears one
  of them and `simp only` is needed for both.

## Census and what is owed

`CLAUDE.md` is updated: the `ToMathlib/` census is now **ninety-one modules, three hundred and
four lemmas and twenty-two definitions** (four lemmas added, no module and no definition), the
`HeltonVinnikov/` paragraph describes H5, and the pitfalls paragraph gains everything in "Traps
hit" above.

In `papers/`, only the two inaccuracies H5 created were fixed: the `ms:hv-irreducible` box now
says that the induction is stated one level up as `reduction_to_irreducible` and names it in the
status line, and Appendix A.1.3's rows for `ToMathlib/LinearAlgebra/Basis/Bilinear.lean` ("a
bilinear **or sesquilinear** form") and `ToMathlib/RingTheory/AdjoinRoot.lean` (the quadratic
decomposition). `make` is clean on all four guards; pages 159, 160, 192 and 193 rendered at
400 dpi and read.

**Still owed to H7, deliberately not done now:** everything listed under H1's to H4's "Census and
what is owed", plus a milestone box for H5 and the file-table rows for the seven modules the
Hermitian chain has now added (`HermitianSquare.lean`, `ComplexCodifferent.lean`,
`HermitianCodifferent.lean`, `HermitianHarder.lean`, `HermitianMain.lean` and, in `ToMathlib/`,
`FieldTheory/RatFunc/Complex.lean` and the `RingTheory/DedekindDomain/` additions).

## Open `sorry`s after H5

Still exactly one: `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:99`).
`lake build` from the top: 3943 jobs, no errors, one warning — that `sorry`. Nothing in H1 to H5
reaches `sorryAx`.

H6 is next, and it is the milestone that changes `#print axioms` in the main library: the degree
bound (`∑ᵢⱼ Sᵢⱼ conj Sᵢⱼ = coeff(n−1)² − 2·coeff(n−2)` for a Hermitian `S`, the Frobenius route
of `Degree.lean` with `conj` in place of the transpose), rehomogenisation, a Hermitian
`Represents`, and the rewiring of `defect_nonneg` and `defect_eq_zero_iff` — after which
chapters 6, 8 and 11 stop depending on the `sorry`. The three matrix facts it needs under
`defect_eq_offDiagEnergy` — `trace_mul_self_eq_of_represents`, `Matrix.sum_sq_apply_conj` and
`diag_eq_jacobian` — were sized in this record's H0 section and transfer verbatim to a unitary
eigenbasis.

## Code review of H5 (`/code-review xhigh --fix`)

Ten findings, three fixed by the reviewer, one fixed after checking its cost, six declined on the
record.

**Fixed by the reviewer.**

* `HeltonVinnikov/Harder.lean:20` pointed at `Milestone ms:hv-hermharder`, a label that exists
  nowhere in the book — the only unresolvable `ms:` slug in the Lean codebase, left over from
  H4's rename. It now points at `HeltonVinnikov/HermitianHarder.lean`.
* **A false mathematical claim, inherited from H4 and repeated in three places.** The docstrings
  of `HeltonVinnikov/HermitianHarder.lean` said that normalizing the diagonal to `±1` "is exactly
  where a Hermitian form differs from a symmetric one, whose diagonal is only pinned up to a
  square". That is false over `ℝ[x]`: the units are `ℝ*`, whose squares are `ℝ_{>0}`, so the
  symmetric diagonal is pinned to its sign too — and `HeltonVinnikov/Harder.lean:70,77` performs
  the identical `(√d)⁻¹` rescaling. The square-class obstruction is real only over a base whose
  squares are a proper subgroup of its units. The two docstrings, the `CLAUDE.md` paragraph and
  the H4 section of this record were all corrected; the H4 correction is marked as such rather
  than rewritten away.
* `Matrix.exists_isSymm_charpoly_eq_one` was still proved by hand although the file's own
  docstring says it is the `σ = RingHom.id` case of `exists_transpose_map_charpoly_eq_one`, as
  the `_mul` pair beside it already was. It is now derived.

**Fixed after checking the cost.** The eight-lemma rewrite chain computing
`aeval x (derivative (X² + 1)) = 2x` was written out twice, in
`Polynomial.differentIdeal_real_complex_eq_top` and in
`HeltonVinnikov.differentIdeal_complexNormalization_eq_top` — the same unramifiedness argument
for `ℂ[x] | ℝ[x]` and for `B[i] | B`. The reviewer skipped it as needing a new module; it does
not. `Polynomial.aeval_derivative_X_pow_add_C` and its `a = 1` case now live in the existing
`ToMathlib/Algebra/Polynomial/Derivative.lean`, whose merge cost becomes **one import**,
`Mathlib/Algebra/Polynomial/AlgebraMap.lean` — and a transitive-closure check shows that neither
of those two Mathlib files reaches the other, so either direction is acyclic and the derivative
file is the lower layer. Both sites lost seven lemma names, and the second lost its
`IsUnit.map` detour as well. Appendix A.1.3's row for
`ToMathlib/Algebra/Polynomial/Derivative.lean` was extended with it; `make` is clean and page 192
was rendered at 400 dpi and read.

**Declined, with reasons, so they are not re-raised without new evidence.**

* *`Polynomial.starRingEnd_comp_starRingEnd` is misnamespaced* — true: it is
  `(starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ`, which has no polynomial in it, sitting
  in the `Polynomial` namespace inside `ToMathlib/FieldTheory/RatFunc/Complex.lean`. Mathlib has
  no `comp` form of it (checked). Doing it right means a new `ToMathlib/Algebra/Star/Basic.lean`
  for one line, which costs the four bookkeeping places a `ToMathlib/` module costs; H7 is
  already opening the Appendix table, so it is cheap there and not here.
* *The `set_option maxHeartbeats … in` boilerplate, about 110 lines across four modules* —
  declined for the reviewer's own reason: a section-scoped budget would raise the limit for
  declarations that currently build under the default, which is how a future slowdown gets
  masked. The repetition is the point.
* *`conj_sqrtNegOne_ne` and `exists_basis_hermTraceForm_eq_ite_sign` are unused* — true, and both
  are deliberate landmarks whose docstrings already say so: the first is the non-triviality of
  the involution, "the whole reason the Hermitian route needs no class group"; the second is
  Djoković's own pseudo-Euclidean normal form. No change.
* *`@[simp]` on `HeightOneSpectrum.map_symm_map` and `map_map_symm` can never fire*, because
  `@[simp] map_map` matches the same left-hand sides — true, but harmless: whichever fires,
  `simp` reaches `v`, through `RingEquiv.self_trans_symm` and `map_refl` if it takes the long
  way. Not a confluence defect, and both lemmas are needed as plain lemmas by `mapEquiv` and by
  `Factorization.lean`.
* *`reduction_to_irreducible`'s `hmul` could assume its factors monic and real rooted* — true,
  and the induction has those facts to hand, so it would cost nothing; but no caller needs it and
  both current ones are unconditionally multiplicative. Speculative generality, declined.
* *The book's file table lists none of the Hermitian modules* — already recorded as owed to H7,
  twice, and not a finding about H5.

Everything the reviewer verified independently agrees with this record: the merge-cost claims in
the new `ToMathlib/` docstrings check out mechanically, every library root imports every module
under it, `hanselka_hermitian` carries no leftover `Fact` argument and is `sorryAx`-free, the
bilinear → sesquilinear generalization preserves every statement, and
`LinearMap.BilinForm.repr_eq_apply` keeps the exact statement the unchanged real assembly depends
on. After the fixes: `lake build` 3943 jobs, no errors, one warning — the documented `sorry`;
`ToMathlib/` is ninety-one modules and **three hundred and six** lemmas.

# Follow-up prompt — H6

## Prompt

> Now work on H6. Please take special care of the correctness of definitions and theorems along
> with code quality as the codebase is getting large.

H6 is the fifth milestone of the Hermitian chain and the one that changes `#print axioms` in the
main library: the degree bound over `ℂ[x]`, rehomogenisation, a Hermitian `Represents`, and the
rewiring of `defect_nonneg` and `defect_eq_zero_iff`.

**It is done, and the result is the largest available change to what the package assumes.** After
H6 the only declarations of the whole library reaching `sorryAx` are `exists_symm_pencil` and its
packaging `exists_represents_and_eigenbasis` — paper eq. (9), the assertion that a *real
symmetric* pencil exists. Everything the paper *deduces* from a pencil is unconditional:
Theorem 1.1's identity and inequality, Corollary 3.2 (Stam), Corollary 1.3, every inequality and
equality case of chapter 8 (Theorem 1.5) and the four `optimalDirection` theorems of chapter 11.

## What was written

Six files are new or rewritten and eight are extended.

**New.**

* `HeltonVinnikov/HermitianDegree.lean` (110 lines) — Hanselka's Corollary 6.2 over `ℂ[x]`:
  `isHermitian_map_evalRingHom_ofReal`, `sum_mul_complexConj_apply_eq_charpoly_coeff`,
  `natDegree_le_one_of_transpose_map`.
* `HeltonVinnikov/HermitianStatement.lean` (105 lines) — `FiniteFree.heltonVinnikovHermitian`.
* `ToMathlib/Analysis/Matrix/Normed.lean` (56 lines) —
  `Matrix.sum_normSq_apply_eq_trace_conjTranspose_mul_self`,
  `Matrix.IsHermitian.sum_normSq_apply_eq_trace`, `Matrix.sum_normSq_apply_conj`.

**Generalized in place, with the real statements kept under their own names.**

* `FiniteFreeCurves/Curve/Pencil.lean` — everything but `hyperbolicFamily_of_represents` is now
  stated for a Hermitian pencil over an `RCLike` field:
  `charpoly_eq_map_rootPoly_of_conjTranspose_mul`, `sortedRoots_eq_of_conjTranspose_mul`,
  `eval_charpoly_add_smul`, `hasDerivAt_sortedRoots_of_map_eq_charpoly`,
  `sum_sq_sortedRoots_eq_sum_normSq`, `offDiagEnergy` and its three lemmas,
  `splitsIntoLines_of_offDiagEnergy_eq_zero`. The three real theorems the book displays —
  `charpoly_eq_rootPoly_of_transpose_mul`, `sortedRoots_charpoly_eq`,
  `hasDerivAt_sortedRoots_charpoly_add_smul`, `sum_sq_sortedRoots_charpoly` — are unchanged in
  shape and are now three-line corollaries at `𝕜 = ℝ`.
* `FiniteFreeCurves/Curve/Defect.lean` — `RepresentsOver.charpoly_curvePoly`,
  `RepresentsOver.eq_rootMap_of_conjTranspose_mul`,
  `exists_conjTranspose_mul_eq_diagonal_rootMap`, `re_diag_eq_jacobian`,
  `sum_normSq_apply_eq_of_representsOver`, `defect_eq_offDiagEnergy_of_representsOver`,
  `offDiagEnergy_eq_zero_iff_splitsIntoLines_of_representsOver`, plus `exists_herm_pencil` and
  `exists_representsOver_and_eigenbasis`; the paper's seven real statements are kept verbatim and
  derived. `defect_nonneg` and `defect_eq_zero_iff` now go through the Hermitian existence.
* `FiniteFreeCurves/Curve/TernaryForm.lean` — `RepresentsOver`, `RepresentsOver.charpoly_left`,
  `_right`, `representsOver_real_iff`, `Represents.representsOver`.
* `HeltonVinnikov/Reduction.lean` — `representsOver_of_forall_charpoly` over any `ℝ`-algebra that
  is a domain; `represents_of_forall_charpoly` is its case `R = ℝ`.
* `HeltonVinnikov/Degree.lean` — `trace_mul_self_eq_charpoly_coeff` for a Hermitian matrix over
  any `RCLike` field (`sum_sq_apply_eq_charpoly_coeff` is its case `𝕜 = ℝ`) and
  `natDegree_le_one_of_lt_two`, the `n < 2` case with no hypothesis on the matrix at all.
* `ToMathlib/LinearAlgebra/Matrix/Polynomial.lean` —
  `exists_transpose_map_map_C_add_X_smul` for a ring endomorphism `σ`;
  `exists_isSymm_map_C_add_X_smul` is its case `σ = RingHom.id`.
* `ToMathlib/Analysis/Matrix/Spectrum.lean` —
  `IsHermitian.exists_conjTranspose_mul_eq_one_and_diagonal_monotone`, with the real symmetric
  one derived.
* `ToMathlib/LinearAlgebra/Matrix/Trace.lean` — the four star forms
  (`trace_conjTranspose_mul_self`, `IsHermitian.trace_mul_self`,
  `trace_conjTranspose_mul_self_conj`, `sum_star_mul_apply_conj`).
* `ToMathlib/LinearAlgebra/Matrix/Symmetric.lean` — `IsHermitian.of_conjTranspose_mul_mul` and
  `isHermitian_of_conjTranspose_mul_mul_eq_diagonal`.
* `ToMathlib/Algebra/Polynomial/BigOperators.lean` — `coeff_mul_two_mul` (the coefficient of
  `X^(2d)` in a product of two polynomials of degree at most `d`); `coeff_sq_two_mul` is its
  square case.
* `ToMathlib/FieldTheory/RatFunc/Complex.lean` — `coeff_complexConj`, `natDegree_complexConj`,
  `eval_complexConj`, `eval_complexConj_ofReal`, `complexConjEnd_eq_mapRingHom` and
  `natDegree_sum_mul_complexConj`.

## The mathematics

**The degree bound.** The Frobenius route of `Degree.lean` with `conj` in place of the
transpose. Two observations make it cheap.

*The identity is not Hermitian-specific.* `trace (S²) = c₁² - 2c₂` is Newton's `p₂ = e₁² - 2e₂`
for the eigenvalues, and Mathlib's `Matrix.IsHermitian.charpoly_eq` exhibits the characteristic
polynomial of a Hermitian matrix as `∏ (X - C λᵢ)` over `ℝ` and over `ℂ` alike. So `Degree.lean`
now states it once, for a Hermitian matrix over any `RCLike` field, and the real symmetric
statement `∑ᵢⱼ Sᵢⱼ² = c₁² - 2c₂` is its case `𝕜 = ℝ` through `Matrix.IsSymm.trace_mul_self`.

*The passage from `ℂ` to `ℂ[x]` is evaluation at the **real** points.* `M.map (evalRingHom z)` is
Hermitian only for real `z`: for a general `z`, `(M.map (evalRingHom z))ᴴ = M.map (evalRingHom z̄)`,
because `conj (p (z)) = p̄ (z̄)`. The real points are infinite in `ℂ`, so
`Polynomial.eq_of_infinite_eval_eq` upgrades the pointwise identity to an identity of
polynomials. **No Hermitian analogue of `Polynomial.funext` is available or needed** — the real
chain's route, "two polynomials agreeing at every real point are equal", is exactly the one that
does not transfer, and it does not have to.

The degree lemma is `Polynomial.natDegree_sum_mul_complexConj`, the Hermitian analogue of
`natDegree_sum_sq`: for `f : ι → ℂ[X]`,
`(∑ i ∈ s, f i * complexConj (f i)).natDegree = 2 * s.sup (natDegree ∘ f)`, because the
coefficient of `X^(2d)` is `∑ ‖(f i)_d‖²`, a sum of nonnegative reals with a positive term. That
is exactly "a nonzero Hermitian matrix over `ℂ[x]` is not nilpotent", coefficient-free.

**The statement.** `RepresentsOver R A B h` is `∀ y t : ℝ, (y • A + t • B).charpoly =
(h y t).map (algebraMap ℝ R)`: the parameters `(y, t)` stay real and only the matrices move.
That is the whole reason the two chains share their homogeneity bookkeeping. `exists_bivariate`
is about the form alone and is untouched; `representsOver_of_forall_charpoly` is stated for any
`ℝ`-algebra that is a domain — the density argument at `t = 0` runs over the infinitely many
points `algebraMap ℝ R t`, `t ≠ 0`, and `algebraMap ℝ R` is injective because `ℝ` is a field and
`R` is nontrivial, so no hypothesis beyond `IsDomain R` is needed.

**The pencil.** Every step of `Curve/Pencil.lean` and `Curve/Defect.lean` below
`defect_eq_offDiagEnergy` works for a Hermitian pencil in a unitary eigenbasis, and the
generalization is not a second copy: the file is now stated over `RCLike 𝕜` and the real
statements are its case `𝕜 = ℝ`. The one statement that had to change *shape* is the velocity
theorem. Over `ℂ` the object whose roots are ordered is not the characteristic polynomial —
`sortedRoots` is about `ℝ[X]` — but the *real* family `h_w(·, 1, ·)`, whose complexification is
the characteristic polynomial. So the hypothesis is
`hP : ∀ t, (P t).map (algebraMap ℝ 𝕜) = (A + t • B).charpoly`, and the conclusion is
`RCLike.re ((Uᴴ B U) i i)`. With that shape the real case is the same theorem with
`P t = (A + t • B).charpoly` and `hP` = `Polynomial.map_id`, and `diag_eq_jacobian` in
`Defect.lean` becomes *shorter* than before, because `hP` is literally `hrep 1 t` and the
`hfiber` step disappears.

The three matrix facts under `defect_eq_offDiagEnergy` transfer as the record's H0 section
predicted:

* `re_diag_eq_jacobian` — the diagonal of `Uᴴ B U` is real (`Uᴴ B U` is Hermitian) and is `Jw`;
* `sum_normSq_apply_eq_of_representsOver` — `∑ᵢⱼ ‖Bᵢⱼ‖² = ‖u‖² + ‖v‖² + 2n ū v̄`, by the same
  second difference at `t = 0, ±1`. The parallelogram step is done on the traces, where it is
  `ring`, and carried to the norms by `Matrix.IsHermitian.sum_normSq_apply_eq_trace` and the
  injectivity of `algebraMap ℝ 𝕜`;
* `Matrix.sum_normSq_apply_conj` — unitary invariance of the Frobenius norm.

`offDiagEnergy U B` is now `∑ᵢ ∑_{j≠i} ‖(Uᴴ B U)ᵢⱼ‖²`, over `RCLike 𝕜`. Over `ℝ` that is the old
definition (`Real.norm_eq_abs`, `sq_abs`), so `defect_eq_offDiagEnergy` and
`offDiagEnergy_eq_zero_iff_splitsIntoLines` are textually the statements the book displays.

## Correctness

Verified in a temporary in-project module `FiniteFreeCurves/Check.lean`, built with
`lake build` and deleted afterwards (the H4/H5 method; a scratch file under `lake env lean` does
not apply `lakefile.toml`'s `leanOptions`).

* **The statement says what it should.** `heltonVinnikovHermitian` restated with every
  abbreviation unfolded — `IsMonicTernaryForm` as its three fields, `RealRooted` as
  `Polynomial.Splits`, `IsHermitian` as `Aᴴ = A`, `RepresentsOver ℂ` as
  `∀ y t : ℝ, (y • A + t • B).charpoly = (h y t).map (algebraMap ℝ ℂ)` — is discharged by the
  theorem itself. And `M.charpoly = (Matrix.scalar (Fin n) X - M.map C).det` is `rfl`, so the
  conclusion really is `det (x I - y A - t B) = h(x, y, t)`.
* **Non-triviality.** `!![0, i; -i, 0]` is Hermitian and *not* symmetric, so the Hermitian
  conclusion is strictly weaker than the real symmetric one and the two statements are not the
  same theorem in disguise.
* **The degree bound with its hypothesis unfolded**: `∀ i j, complexConj (M j i) = M i j` gives
  linear entries, which is what `Mᵀ.map complexConjEnd = M` means entrywise.
* **`defect_nonneg` unfolded** is `∑ᵢ (Jw)ᵢ² ≤ ‖u‖² + ‖v‖² + 2n ū v̄`, the paper's inequality.
* **`#print axioms` on thirty-one declarations.** `[propext, Classical.choice, Quot.sound]` for
  `heltonVinnikovHermitian`, `exists_herm_pencil`, `exists_representsOver_and_eigenbasis`,
  `defect_nonneg`, `defect_eq_zero_iff`, `defect_eq_offDiagEnergy`,
  `offDiagEnergy_eq_zero_iff_splitsIntoLines`, `defect_eq_zero_of_splitsIntoLines`,
  `diag_eq_jacobian`, `trace_mul_self_eq_of_represents`, `natDegree_le_one_of_transpose_map`,
  `sum_mul_complexConj_apply_eq_charpoly_coeff`, `trace_mul_self_eq_charpoly_coeff`,
  `Matrix.exists_transpose_map_map_C_add_X_smul`, `Polynomial.natDegree_sum_mul_complexConj`,
  `Matrix.IsHermitian.exists_conjTranspose_mul_eq_one_and_diagonal_monotone`,
  `Matrix.sum_normSq_apply_conj`, `hasDerivAt_sortedRoots_of_map_eq_charpoly`, and — the point of
  the milestone — `sum_sq_jacobian_le`, `weighted_score_contraction`,
  `invFisher_le_invFisher_rootMap`, `stam`, `sum_sq_jacobian_eq_iff`, `stam_eq_iff`,
  `entropyPower_add_le`, `entropyPower_eq_iff`, `invFisher_eq_iff_entropyPower_eq` and the four
  `optimalDirection` theorems. `sorryAx` for exactly three: `heltonVinnikov`,
  `exists_symm_pencil`, `exists_represents_and_eigenbasis`.

`lake build` from the top: **3946 jobs, no errors, one warning** —
`HeltonVinnikov/Hanselka.lean:95:8: declaration uses 'sorry'`.

## Design decisions

* **Generalize in place, keep the paper's statements as named corollaries.** The alternative was
  ~200 lines of near-duplicate development (`Pencil.lean` ≈ 125, `Defect.lean` ≈ 80). Every real
  theorem the book displays keeps its exact shape — `Uᵀ`, `IsSymm`, `Represents` — and is
  derived in three to five lines from the `RCLike` one through
  `Matrix.conjTranspose_eq_transpose_of_trivial`, `Matrix.isHermitian_iff_isSymm` and
  `representsOver_real_iff`. Two `private` one-liners in `Defect.lean`,
  `conjTranspose_mul_eq_one_of_transpose` and `conjTranspose_mul_mul_eq_diagonal_of_transpose`,
  do that bridging once instead of five times.
* **`offDiagEnergy` is one definition, not two.** Its body changed (`(Uᵀ B U)ᵢⱼ ^ 2` →
  `‖(Uᴴ B U)ᵢⱼ‖ ^ 2`), which is the only *statement* change in the chapter, and the two lemmas
  that mention the body — `sum_sq_eq_diag_add_offDiagEnergy` and `offDiagEnergy_eq_zero_iff` —
  changed with it. The book listing was updated in the same session.
* **`RepresentsOver` takes an `ℝ`-algebra, not an `RCLike` field.** Rehomogenisation needs only
  `[CommRing R] [IsDomain R] [Algebra ℝ R]`; `RCLike` appears only where the spectral theorem
  does. Keeping the two levels apart is what lets `Reduction.lean` stay in the subproject and
  serve both chains.
* **`RepresentsOver`, not a redefinition of `Represents`.** Making `Represents` the `R = ℝ` case
  of the general notion would have meant `(h y t).map (algebraMap ℝ ℝ)` in the interface
  statement of the subproject, which `Polynomial.map_id` makes propositionally but not
  definitionally the old one; every existing proof would have needed a rewrite and the
  Helton–Vinnikov box in the book would have changed shape for nothing.
* **The σ-convention is kept for `ℂ[x]` and dropped for `ℂ`.** Over `ℂ[x]` there is no `Star`
  instance, so "Hermitian" is `Mᵀ.map complexConjEnd = M` and the two `ToMathlib` matrix lemmas
  the chain needs are stated for a bare ring endomorphism. Over `ℂ` Mathlib's `IsHermitian`,
  `ᴴ` and `IsHermitian.eigenvalues` exist and are used; `Polynomial.complexConjEnd_eq_mapRingHom`
  is the one-line bridge.
* **`natDegree_le_one_of_lt_two` was factored out** rather than duplicated: the `n ≤ 1` case of
  Hanselka's Corollary 6.2 uses neither symmetry nor conjugation, only
  `Matrix.trace_eq_neg_charpoly_coeff`, and now holds over any commutative ring.
* **`coeff_sq_two_mul` was generalized to `coeff_mul_two_mul`** rather than copied for the
  Hermitian sum, whose summands are not squares.
* **Two new `ToMathlib` homes, chosen by what the proof uses.** The norm statements went to
  `Analysis/Matrix/Normed.lean` (Mathlib's Frobenius-norm file) and not to
  `LinearAlgebra/Matrix/Trace.lean`, which has no norms; the `Trace.lean` half is the algebraic
  `star z * z` form, over a `CommRing` with a `StarRing`.

## What H6 does *not* do

* **It does not remove the `sorry`.** `heltonVinnikov` is the *real symmetric* statement; the
  Hermitian theorem is strictly weaker, and Hanselka needs Theorem 4.1 precisely to descend from
  a Hermitian square `Δ̃ = J̄J` to a real one `Δ = c I²` with `c` a sum of squares. What changes is
  what rests on it.
* **No Hermitian `Curve/Stam.lean`, `Curve/Split.lean` or chapter 8.** Nothing there mentions a
  matrix; they became unconditional by consuming `defect_nonneg` and `defect_eq_zero_iff`,
  whose statements are unchanged.
* **No `Star ℂ[X]` instance**, still, and no predicate for the `ℂ[x]`-Hermitian condition.
* **The doubling trick was considered and rejected.** `S = A + iB` Hermitian gives the real
  symmetric `[[A, -B], [B, A]]` of size `2n`, but its characteristic polynomial is `f²`: the
  eigenvalues are doubled, so `StrictMono γ` fails and the first-order perturbation theory does
  not apply. It is not a route to the real statement and not a shortcut to the identity.

## Mathlib names, found and missing

Found and used: `Matrix.IsHermitian.charpoly_eq` (the characteristic polynomial of a Hermitian
matrix as `∏ (X - C λᵢ)` — the short way past `roots_charpoly_eq_eigenvalues` and
`splits_charpoly`); `Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow`;
`Matrix.isHermitian_diagonal_iff`; `Matrix.isHermitian_mul_mul_conjTranspose`;
`Matrix.IsHermitian.smul`/`.add`/`.sub` (with `IsSelfAdjoint.all` for a `TrivialStar` scalar);
`Matrix.conjTranspose_eq_transpose_of_trivial`; `Matrix.conjTranspose_submatrix`;
`RCLike.mul_conj`, `RCLike.re_ofReal_mul`, `RCLike.conj_eq_iff_im`, `RCLike.norm_sq_eq_def`,
`RCLike.re_to_real`, `RCLike.ofReal_real_eq_id`, `RCLike.algebraMap_eq_ofReal`,
`RCLike.real_smul_eq_coe_mul`, `RCLike.ofRealCLM`, `RCLike.reCLM`; `ContDiff.restrict_scalars`
(which does handle `k = ω`); `HasDerivAt.scomp`; `HasFDerivAt.comp_hasDerivAt`;
`ContinuousLinearMap.hasDerivAt`; `Polynomial.hasDerivAt`; `Polynomial.map_scaleRoots`;
`Polynomial.natDegree_map_eq_of_injective`; `Polynomial.eq_of_infinite_eval_eq`;
`Set.infinite_image_iff`, `Set.infinite_range_of_injective`; `Algebra.algebraMap_self`;
`algebraMap_smul`; `Complex.mul_conj`, `Complex.normSq_pos`, `Complex.ofRealHom`;
`Equiv.sum_comp`; `congrFun₂`.

Still missing, and now supplied in `ToMathlib/`: the squared Frobenius norm as a trace and its
unitary invariance (Mathlib's `Analysis/Matrix/Normed.lean` defines `frobenius_norm_def` and
stops); the Hermitian ordered diagonalisation; the star forms of the four trace identities; the
converse "a unitary conjugation reflects Hermitianness"; and "a matrix of linear entries is a
pencil" for a ring endomorphism. Re-confirmed missing: **`Polynomial` still has no `Star`
instance**, and Mathlib still has no `trace (M²) = c₁² - 2c₂` over a general commutative ring
(it has `Matrix.trace_eq_neg_charpoly_coeff` and nothing about `coeff (n-2)`), which is why the
identity here goes through the eigenvalues and stays in `HeltonVinnikov/Degree.lean`.

## Traps hit, for the next session

* **A missing import can surface as a `Function.` field error.**
  `Mathlib/LinearAlgebra/Matrix/Trace.lean` does not reach
  `Mathlib/LinearAlgebra/Matrix/Hermitian.lean`, and `M.IsHermitian` for `M : Matrix n n R` then
  reports "Invalid field `IsHermitian`: the environment does not contain `Function.IsHermitian`
  … of type `n → n → R`". `Matrix` had been unfolded after the real lookup failed, so the message
  names neither `Matrix.IsHermitian` nor the missing import.
* **`RCLike.mul_conj z : z * conj z = ↑‖z‖ ^ 2`** puts the coercion inside the power, `(↑‖z‖)^2`
  and not `↑(‖z‖^2)`; a proof producing the second needs `map_pow`.
* **`RCLike.ofRealCLM.contDiff` leaves the field a metavariable** and the application
  type-mismatches with "has type `ContDiff ?m ?m ⇑?m`"; write
  `(RCLike.ofRealCLM (K := 𝕜)).contDiff`.
* **`Set.Infinite.mono` takes the inclusion first**, the infinite set second.
* **`Polynomial.eq_of_infinite_eval_eq` leaves a set-membership goal**; `Set.mem_setOf_eq` is
  deprecated for it and `show` trips `linter.style.show`, so the tactic is `change`.
* **`Algebra.id.map_eq_id` does not exist**; the lemma is `Algebra.algebraMap_self`.
* **`Complex.ofReal_sum` is in `Mathlib/Data/Complex/BigOperators.lean`**, which a file importing
  only `Data/Complex/Basic.lean` does not have; `map_sum Complex.ofRealHom` plus
  `Complex.ofRealHom_eq_coe` is the substitute.
* **`RCLike.ofReal_real_eq_id` does not fire when the goal already displays the coercion as the
  identity** — `diagonal fun i ↦ γ i` against `hdiag : … = diagonal γ` is an eta difference, not
  a coercion; close it with `exact hdiag`.
* **`map_rootPoly` already existed** in `Polynomial/RootVector.lean`, and adding it again was
  caught only by "has already been declared". Search the file, not just Mathlib.
* **`\lean{}` inside `$…$` breaks the book** the same way the recorded `\[ … \]` case does
  (`! Undefined control sequence` at `\Url@FormatString`), because `\lean{}` is `\path`.
* **A `tabular` that grows must be a `longtable`**, again: one added row to Appendix A.2.1
  overflowed the page and `make check-overflow` caught it. It is now a `longtable` with
  `\endhead`.

## Census and what is owed

`ToMathlib/` is now **ninety-two modules, three hundred and twenty-four lemmas and twenty-two
definitions** (six lemmas in `FieldTheory/RatFunc/Complex.lean`, four in
`LinearAlgebra/Matrix/Trace.lean`, three in the new `Analysis/Matrix/Normed.lean`, two in
`LinearAlgebra/Matrix/Symmetric.lean`, one each in `Algebra/Polynomial/BigOperators.lean`,
`LinearAlgebra/Matrix/Polynomial.lean` and `Analysis/Matrix/Spectrum.lean`). `FiniteFreeCurves/`
imports thirty-six distinct `ToMathlib` modules; `HeltonVinnikov/` has nineteen.

`CLAUDE.md` is updated: the census, the `HeltonVinnikov/` paragraph (a full H6 description), the
status claims of chapters 6, 7, 8 and 11, the subproject rule — which now says "one named
*assumption* per subproject", a second *proved* theorem being allowed — and the pitfalls
paragraph.

In `papers/`, H6 did **more than its own bookkeeping**, because "when an assumption is discharged
its consumers' status lines are updated" (Appendix A.2.2, rule 3) and H6 discharges it for
chapters 6 to 11:

* `ms:eigvelocity` and `ms:trace` (chapter 5) list the Hermitian statements and the new
  `ToMathlib` module, and `offDiagEnergy`'s definition changed;
* `ms:defect` keeps its orange status but now says that only `exists_symm_pencil` and its
  packaging use the assumption; `ms:defect-split` and the Stam box (chapter 6), `ms:cor13`
  (chapter 7), five boxes of chapter 8 and the `optimalDirection` box of chapter 11 became
  `\statusdone`. **No `\statusreduced` remains outside chapter 14**;
* §14.2.3 "Discharging the assumption" was rewritten, and a new §14.2.4 "The Hermitian variant"
  holds `ms:hv-hermitian` — the first milestone box for the Hermitian chain, which is what the
  chapter-6 status lines point at;
* Appendix A.1.3 gained the thirteen rows it was missing (seven `HeltonVinnikov/` modules from
  H1–H6, six `ToMathlib/` ones), A.2.1 gained a Hermitian row and became a `longtable`, and the
  chapter-2 `ToMathlib` census gained a paragraph for `records/20260921_131407`;
* `README.md`'s "What rests on the one `sorry`" was rewritten around the two-declaration answer,
  and the module counts were refreshed.

`make` is clean on all four guards; pages 79, 80, 81, 83, 84, 85, 162, 163, 206 and 207 were
rendered at 400 dpi and read.

**Still owed to H7:** the per-milestone boxes for H1 to H5 (only `ms:hv-hermitian`, which covers
the chain as a whole, exists), the `ms:hv-classgroup` box's "a word on size" paragraph, the
missing "fourth proof" open question owed to `papers/chapter-15/section-1/`, Appendix A.1.1's
row for the Hermitian theorem, and moving `Polynomial.starRingEnd_comp_starRingEnd` out of the
`Polynomial` namespace into a new `ToMathlib/Algebra/Star/Basic.lean`.

## Open `sorry`s after H6

Still exactly one: `HeltonVinnikov.classGroup_exists_pow_eq` (`HeltonVinnikov/Hanselka.lean:95`).
What has changed is its reach: `exists_symm_pencil` and `exists_represents_and_eigenbasis`, and
nothing else in the package.

H7 is next, and it is book work only: the milestone boxes for H1–H5, Appendix A.1.1, and the
remaining prose debts listed above.

# Follow-up prompt — H7

> Now work on H7. Please take special care of the correctness of definitions and theorems along
> with code quality as the codebase is getting large.

H7 is the last milestone of the Hermitian chain and it is book work, plus the one `ToMathlib/`
move H5's code review deferred to it. Nothing about the mathematics changed; what changed is that
the book now describes the chain, and that three of its claims which H6 had made false were found
and corrected.

## The one piece of Lean: `ToMathlib/Algebra/Star/Basic.lean`

H5's review recorded `Polynomial.starRingEnd_comp_starRingEnd` as misnamespaced —
`(starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ` has no polynomial in it — and deferred the
move to H7, "already opening the Appendix table". Done:

```lean
variable {R : Type*} [CommSemiring R] [StarRing R]

/-- The composition form of `starRingEnd_self_apply`. -/
theorem starRingEnd_comp_starRingEnd :
    (starRingEnd R).comp (starRingEnd R) = RingHom.id R :=
  RingHom.ext starRingEnd_self_apply
```

Root namespace, matching Mathlib's own `starRingEnd_self_apply`, and over `[CommSemiring R]
[StarRing R]`, the weakest typeclass under which `starRingEnd` exists. Destined for
`Mathlib/Algebra/Star/Basic.lean`, which is where `starRingEnd_self_apply` lives, so the merge
costs no import; the transitive check confirms that all four Mathlib imports of
`ToMathlib/FieldTheory/RatFunc/Complex.lean` already reach `Algebra/Star/Basic.lean` and that the
reverse does not hold, so the new `ToMathlib` import there is free at merge time too and the
docstring says so.

**It is deliberately not `@[simp]`.** The first draft marked it so; a temporary module showed that
`simp` proves the statement on its own, which is exactly the reason Mathlib gives for *not*
marking `starRingEnd_self_apply` simp ("`simp` can already prove it"), and a `@[simp]` lemma that
`simp` can prove is what the `simpNF` linter flags upstream. The lemma is still worth having as a
named `rw` target, which is how both use sites consume it, and the docstring now records the test
and its outcome.

Four bookkeeping places visited, as the `ToMathlib/` rule requires: `ToMathlib.lean`, the
Appendix A.1.3 row, the chapter-2 census, and the `CLAUDE.md` directory census.

## The book: the Hermitian chain gets its five milestone boxes

New `papers/chapter-14/section-3/subsection-5.tex`, §14.3.5 "The Hermitian chain"
(`ssec:hv-herm-chain`), 262 lines, five boxes:

| box | title | file |
|---|---|---|
| `ms:hv-herm-ideal` (14.19) | Hermitian squares of fractional ideals | `ToMathlib/RingTheory/DedekindDomain/HermitianSquare.lean` |
| `ms:hv-herm-square` (14.20) | The codifferent of the complexified curve | `HeltonVinnikov/HermitianSquare.lean` |
| `ms:hv-herm-bender` (14.21) | Bender's lemma for the Hermitian trace form | `HeltonVinnikov/HermitianCodifferent.lean` |
| `ms:hv-herm-harder` (14.22) | Hermitian Harder–Djoković | `HeltonVinnikov/HermitianHarder.lean` |
| `ms:hv-herm-main` (14.23) | Assembly over `ℂ[x]` | `HeltonVinnikov/HermitianMain.lean` |

Every displayed statement was copied from the source and checked to be the current one; every
declaration named in a box or a status line was checked to exist (`grep` for the declaration at
the start of a line, both with and without its namespace prefix — twenty-five names, all found;
`LinearMap.BilinForm.exists_basis_iIsOrtho_isUnit` is declared as
`BilinForm.exists_basis_iIsOrtho_isUnit` inside `namespace LinearMap`, which is why a naive grep
misses it).

`ms:hv-hermitian`'s `\deps` was rewritten from the six milestones it named to
`ms:ternary`, `ms:hv-reduction`, `ms:hv-degree`, `ms:hv-herm-main` — the transitive reduction now
that the chain below it exists. The five new boxes' own `\deps` lines are
`---` / `ms:hv-herm-ideal, ms:hv-unramified` / `ms:hv-herm-square, ms:hv-codifferent` /
`ms:hv-herm-bender, ms:hv-harder` / `ms:hv-herm-harder, ms:hv-irreducible, ms:hv-laurentsplit`,
which is the module import graph. Figure 1.1 does not draw the subproject chains, so no arrow had
to be rechecked.

## Three claims of the book that H6 had made false

This is the part the prompt's "correctness" asked for, and it is why the session took as long as
it did. Each was found by reading the surrounding text rather than by a guard.

1. **§14.3.2 dismissed the Hermitian route on a reason H6 disproved.** It said: *"It does not
   help here: the paper needs real symmetric matrices, because the off-diagonal energy of
   Theorem 1.1 is computed in a real orthonormal eigenbasis."* That is exactly the ground the
   plan had flagged as not surviving the check, and H6 proved it wrong — the identity holds word
   for word for a Hermitian pencil in a unitary eigenbasis. The paragraph now says so, and says
   what the Hermitian theorem still does **not** give: doubling a Hermitian representation of `f`
   gives a real symmetric representation of `f²`, not of `f` (Plaumann–Vinzant Cor. 5.1).
2. **Appendix A.2.1's prose said "eighty-six modules of `ToMathlib/`" against ninety-two in its
   own table**, two rows below. Both are now ninety-three, and the session stamp at the head of
   the subsection was moved from `records/20260921_070719` to `records/20260921_131407`.
3. **The chapter-2 census said "thirteen under `Analysis/`"** after H6 had added
   `Analysis/Matrix/Normed.lean` and made it fourteen. Recounted mechanically, per top-level
   directory, against the tree.

Two further inaccuracies of the same kind were fixed while passing: §14.2.4 called arXiv §7 "his
thesis" (they are different documents — §7 of `Han17` sketches, the thesis develops), and the
chapter-2 census said "Four older files were generalized" where the list that follows covers
eight files in four ways.

## The remaining prose debts, discharged

* **Appendix A.1.1** gained three rows: the Hermitian Helton–Vinnikov theorem
  (`heltonVinnikovHermitian`, "external, subproject, *proved*"), Hanselka's Theorem 1 with both
  of its forms, and the qualification "reduced to Hanselka's Theorem 4.1" on the row that was
  simply "external, subproject".
* **Appendix A.1.2**, the milestone-order table, was wrong in five rows and is the place the
  change of `#print axioms` shows up most sharply. Stages 3b, 3c, 4 and 7 no longer say they need
  Helton–Vinnikov; they need a determinantal pencil, for which the *Hermitian* theorem suffices,
  and the only exception is `exists_symm_pencil` in `ms:defect`. The `H` row now runs
  `ms:hv-hermitian, ms:hv-bivariate–ms:hv-herm-main`. It was a `tabular` whose third column its
  own comment says "keeps growing"; it is a `longtable` now, per the rule that a table which can
  grow must be one.
* **Appendix A.1.3**: the rows for the eleven Hermitian modules were all tagged
  `ms:hv-hermitian`, which was the only slug that existed; each now names the milestone that owns
  it. One new row for `ToMathlib/Algebra/Star/Basic.lean`. A mechanical audit of the whole table
  against the tree — 182 modules on disk — found **no missing row**; the only four entries with
  no file are `FiniteFreeCurves/Basic.lean` (prose about its removal), the library root, and the
  two postponed `Easy.lean`s.
* **The "fourth proof" open question**, promised to `\cref{ch:outlook}` by §14.3.4 and absent
  from chapter 15 for four sessions, is now §15.1.3 `ssec:outlook-hv`, "The project's own
  question: a fourth proof of Helton–Vinnikov". §15.1's title dropped "(paper Section 8)" and
  gained a lead-in saying which of its subsections are the paper's and which is the project's.
* **The "a word on size" paragraph** of §14.3.4 gained two paragraphs: the literature search and
  its outcome, and what was done instead.

## The literature search, written up for the reader

The plan's M0 research existed only in the plan file. It is now in the book, in two places (§14.3.4
in brief, §15.1.3 in full) and in `CLAUDE.md` beside the older "no concrete substitute" note,
which the plan said must be **amended, not deleted**:

* **Frey 1979** (*On the structure of the class group of a function field*, Arch. Math. 33,
  33–40; in the repository as `papers/On the structure of the class group of a function field.pdf`)
  is the paper Hanselka cites. Its Theorem 2 is the divisibility and its proof avoids the Picard
  scheme — but it needs the zeta function of a function field over `𝔽_q`, global class field
  theory, Lamprecht's reduction map on divisors and good reduction through nodal plane models.
  Four missing developments in place of one.
* **Knebusch 1976** (*On algebraic curves over real closed fields I*, Math. Z. 150, 49–70,
  Theorem 5.2) and **Gross–Harris 1981** (Ann. Sci. ÉNS 14, Cor. 4.3) prove the weaker statement
  the chain actually needs, that the codifferent class is a square. Both go through `J = 2J`
  (Mumford, *Abelian Varieties*, p. 42), which is the theorem itself.
* What is left: wait for Mathlib (verified again at the pinned revision — no genus, no
  Riemann–Roch, no divisors on a scheme beyond `AlgebraicCycle`, no Picard group of a scheme,
  no abelian varieties), look for a trace-form proof in the style of Hecke's number-field theorem,
  or look for a fourth proof of Helton–Vinnikov itself, most plausibly Plaumann–Vinzant plus a
  density argument. Plus one warning worth keeping: Riemann–Roch alone cannot give the
  divisibility, since the non-emptiness of `|F| ∩ {nG}` inside `Sym^{ng} X` is an intersection
  number and not a dimension count, so a proposed proof citing only Riemann–Roch has a hidden
  input.

Four `refs.bib` entries added (`Fre79`, `Kne76`, `GH81`, `Mum70`) and one for the thesis
(`Han15`, *Characteristic Polynomials of Selfadjoint Matrices*, Konstanz 2015), which §14.2.4 had
been referring to without a citation.

## The central claim, verified exhaustively rather than on a sample

H6 checked `#print axioms` on 31 declarations. H7 ran `Lean.collectAxioms` over **every**
non-internal declaration of the main library, in a temporary in-project module built with
`lake build` and then deleted:

```
FiniteFreeCurves/ declarations scanned: 942
reaching sorryAx (2): [FiniteFree.exists_symm_pencil, FiniteFree.exists_represents_and_eigenbasis]
```

So the book's and the README's claim is exact, and both now say "two out of 942" and where the
number comes from. The iteration needs `env.getModuleIdxFor?` together with
`env.header.moduleNames` — **`Lean.Environment.getModuleFor?` does not exist at this version** —
and `let mut total : Nat := 0` must be annotated, or `total` is inferred as `MessageData` from
its use in the `m!` string and the `+` fails.

Two wording fixes followed from it: §14.3.4 and §15.1.3 both said the `sorry` reaches "two
declarations of the whole package", which is false — `heltonVinnikov`, `hanselka` and
`classGroupDivisible` reach it too, inside the subproject. Both now say "of the main library".
And Appendix A.2.1's sentence about which boxes are not done now names `ms:defect` beside
`ms:hv-hanselka` and `ms:hv-classgroup` as the three that are proved from an assumption, since
all three are `\statusreduced` and only the first two were listed.

## Traps hit

* **`\lean{}` inside `$…$` breaks the build**, as `CLAUDE.md` records twice — `\lean{}` is
  `\path`. Writing `$\sigma=\lean{RingHom.id}$` produced `! LaTeX Error: Command $ invalid in
  math mode`, then `\ttfamily invalid in math mode`, `Missing }`, `Missing \endgroup`, `Undefined
  control sequence` and ten more, and latexmk stopped. The cure is to take `\lean{}` out of math
  mode, not to wrap it: `$\sigma$ is \lean{RingHom.id}`. The recorded escape `\text{\lean{…}}`
  works but is only for the case where the name must sit inside a formula.
* **A listing line of 91 characters wraps inside a milestone box; 90 does not.** The wrap is
  silent — no guard sees it, since nothing overflows — and it broke `[Module K[X] M]` across two
  lines, leaving a lone `M]`. Found by rendering. Every listing in the new subsection is now
  ≤ 88 characters; the check is worth running as a one-liner over the block before building.
* `make` after a *failed* run reports "All targets are up-to-date" and leaves citations
  unresolved; `make clean` first.
* The naive regex for "`\lean{}` inside math mode" (`\$[^$]*\\lean\{`) matches any line with a
  `$…$` anywhere before a `\lean{}` and is useless. Matching balanced `\$[^$]{0,200}?\$` and
  then searching inside the match finds exactly the three legitimate `\text{\lean{…}}` uses the
  book already had.

## Census

`ToMathlib/`: **ninety-three modules, three hundred and twenty-four lemmas and twenty-two
definitions** (the lemma count is unchanged — H7 moved a lemma, it did not add one). Per-directory
counts recomputed against the tree: `Algebra/` 17, `Analysis/` 14, `LinearAlgebra/` 15,
`RingTheory/` 35, and 12 elsewhere. `FiniteFreeCurves/` imports **thirty-six** of them, unchanged.
`HeltonVinnikov/` is nineteen modules.

## Verification

* `lake build`: **3947 jobs, no errors**, one warning — the documented `sorry`.
* Exactly one `sorry` in the package, `HeltonVinnikov/Hanselka.lean:99` (the warning points at
  the declaration, line 95); every other match of `\bsorry\b` is a docstring mention.
* `collectAxioms` over all 942 declarations of `FiniteFreeCurves/`: two reach `sorryAx`.
* `make` in `papers/`: all four guards clean (`check-listings` 179 files, `check-glyphs`,
  `check-overflow`, `check-hbox`), no undefined reference or citation, 219 pages.
* Pages 32, 163, 166, 183–188, 191, 194, 195, 205, 206, 212, 214 and 215 rendered at 400 dpi and
  read.
* `git status`: the working tree carries the changes; **no commit was created**.

## Open `sorry`s after H7

Still exactly one, `HeltonVinnikov.classGroup_exists_pow_eq`, and its reach is unchanged: the two
declarations of the main library that assert a real symmetric pencil exists.

The Hermitian chain H1–H7 is complete. What the book now owes, and did not before, is nothing
about this chain; the standing debts are the two postponed "easy cases" milestones,
`ms:walsh-easy` and `ms:fujie-easy`, both postponed by the user's decision.

## Code review of H7 (`/code-review xhigh --fix`)

Thirteen findings, seven applied by the reviewer, the rest triaged here. It found the one class
of error H7 was supposed to be hunting and had looked for only in the book.

**The big one: the Lean docstrings still said what H6 had made false.** H6 updated the book's
status boxes when the axiom picture changed, and did not touch the module docstrings that make
the same claim in the code. Seven files — `Curve/Stam.lean`, `Curve/SingularDirection.lean`,
`Equality/{WeightedScore,WeightedFisher,EntropyConcavity,EntropyPower}.lean`,
`Geometry/EntropyCriterion.lean` — still opened with sentences like *"**Every mathematical
statement in this file rests on the Helton–Vinnikov assumption** … `#print axioms` reports
`sorryAx` for `sum_sq_jacobian_le`, `weighted_score_contraction`, `invFisher_le_invFisher_rootMap`
and `stam`"*, while `papers/chapter-7/section-3.tex` two sessions later says the opposite. All
seven rewritten, each claim re-checked with `#print axioms`. `Curve/Defect.lean` carried a
second version of the same slip: `exists_symm_pencil`'s docstring called itself "the only
declaration below that reaches `sorryAx`", contradicted 190 lines later by
`exists_represents_and_eigenbasis`'s own docstring. **The lesson for the next session that moves
an axiom boundary: the book's status lines and the Lean module docstrings are two copies of the
same claim, and the maintenance rule only names the first.**

**Duplication Mathlib already covers.** `(Uᴴ * B * U).IsHermitian` was proved by the same
three-line `rw` chain in `Curve/Pencil.lean` and `Curve/Defect.lean`; Mathlib has
`Matrix.isHermitian_conjTranspose_mul_mul` with that exact proof, and both files already reach
the import. Replaced.

**`set_option backward.isDefEq.respectTransparency.types false`** in
`ToMathlib/RingTheory/FractionalIdeal/Operations.lean` — the package's only `backward.*` flag —
had no comment. The reviewer confirmed by deletion that it is load-bearing (without it `simp`
unfolds `IsFractionRing.ringEquivOfRingEquiv` on one side of the `↔` only) and gave it the
explanatory comment the project's convention requires, naming what breaks and what a merge must
do instead.

Also fixed: the `HeltonVinnikov.lean` import block was not sorted, a double blank line had crept
into `ToMathlib/Algebra/Polynomial/Derivative.lean` (which Mathlib's text-based `lint-style`
rejects and the Lean linter set does not see), and the `Analysis/` parenthetical of `CLAUDE.md`'s
census had lost a closing parenthesis.

### What I did with the four it left to me

* **The `Mᵀ.map star = M → M.IsHermitian` bridge is not needed at all.** The reviewer proposed a
  shared `ToMathlib` lemma for the three places that extract entries from `Mᵀ.map σ = M`. But
  `Matrix.conjTranspose` is *defined* as `M.transpose.map star`, and `⇑(starRingEnd ℂ)` is `star`
  by `rfl`, so `Nᵀ.map (starRingEnd ℂ) = N` **is** `N.IsHermitian` — checked in both directions
  in a temporary module. The five-line `herm` helper in `HermitianStatement.lean` is gone and
  `hA`, `hB` are passed straight through, with a comment saying why that typechecks.
* **`natDegree_le_one_of_lt_two` stays, but what was general in it does not.** The reviewer is
  right that `Degree.lean`'s justification for keeping Mathlib-only statements ("their proofs run
  through `FiniteFree.rootPoly`") does not cover it. The better split is not to move the shim:
  its statement is meaningless outside Hanselka's Corollary 6.2, of which it is the degenerate
  case. What *is* general is `Matrix.charpoly_fin_one`, which **Mathlib lacks although it has
  `charpoly_fin_two` in the very file this one is destined for**; it is now one line in
  `ToMathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean` (`rw [charpoly, det_fin_one,
  charmatrix_apply_eq]`, no `Nontrivial R`, where Mathlib's `fin_two` needs it), the `n = 1`
  branch goes through it instead of the trace detour, and `Degree.lean`'s docstring now says why
  the shim stays. `Degree.lean` traded its `Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff` import
  for the `ToMathlib` one, which is a strict superset.
* **`isHermitian_map_evalRingHom_ofReal` stays too, and now says why.** Same rule, different
  answer: it would need a `ToMathlib` home, and the only candidate,
  `FieldTheory/RatFunc/Complex.lean`, is a leaf with four Mathlib imports and no matrix theory.
  Giving it the matrix theory for two lemmas that exist only to carry Corollary 6.2 from `ℂ` to
  `ℂ[x]` is a merge cost out of proportion; the docstring records that and says they go with the
  complex line if it is ever upstreamed.
* **Two more false docstrings, of the same class as the first finding, fixed.**
  `re_diag_eq_jacobian`'s docstring asserted "which is real, `B` being Hermitian" although the
  statement has no `hB` — it is about `RCLike.re` for an arbitrary `B`, and the caller supplies
  the Hermitian hypothesis. And `Curve/Pencil.lean` listed `Matrix.sum_star_mul_apply_conj` among
  the `ToMathlib` lemmas "imported here so that the curve chapters get them", which stopped being
  true when H6 switched to the norm form; it and `Matrix.sum_sq_apply_conj` are now listed as
  what they are, `ToMathlib/` material with no in-project consumer.

### Declined

* **Deleting `exists_basis_hermTraceForm_eq_ite_sign`** — re-raised from H5, where it was declined
  on the record as a deliberate landmark (Djoković's own pseudo-Euclidean normal form, said so in
  its docstring). The new evidence offered is that it re-elaborates at `maxHeartbeats 2000000` on
  every build; that is a real cost and is recorded here, but it does not change the reason. No
  change.
* **Deleting `Matrix.sum_star_mul_apply_conj`, `Matrix.sum_sq_apply_conj` and
  `RepresentsOver.charpoly_right`** — the first two are `ToMathlib/` material, which by
  construction may have no in-project consumer; the third mirrors `Represents.charpoly_right`,
  which was already unused before H6. Documented rather than removed. Removing mathematics the
  module docstrings advertise is the project owner's call.

### Verification after the review and these fixes

`lake build`: **3947 jobs, no errors**, one warning — the documented `sorry`. `make` in `papers/`
clean on all four guards, no undefined reference or citation, 219 pages; pages 32, 210 and 216
re-rendered at 400 dpi and read. `ToMathlib/` is now **ninety-three modules, three hundred and
twenty-five lemmas and twenty-two definitions** — the one new lemma is `charpoly_fin_one` — and
the count was updated in all three places that carry it. No commit was created.

One reviewer observation was a **false positive** and is recorded so it is not chased again: it
reported `CLAUDE.md` as saying "ninety-two modules / thirteen under `Analysis/`", which is the
pre-H7 text; the on-disk file already read ninety-three and fourteen.
