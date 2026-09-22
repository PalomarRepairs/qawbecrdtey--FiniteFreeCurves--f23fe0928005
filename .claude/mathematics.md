# The mathematics, at the level needed to navigate the paper

Objects (paper Sections 1–2): monic degree-`n` real-rooted polynomials `P_α = ∏(x − α_i)`, the
finite free additive convolution `⊞_n` (Walsh / Marcus–Spielman–Srivastava; coefficient formula in
Section 2), the score vector `s(α)_i = Σ_{j≠i} 1/(α_i − α_j)`, finite free Fisher information
`Φ_n`, entropy `χ_n`, entropy power `N_n`, and the Hermite polynomials `H_{n,τ}` with
`H_{n,τ} ⊞_n H_{n,σ} = H_{n,τ+σ}`. The root map is `Ω(α,β)` (roots of `P_α ⊞_n P_β`) with
Jacobian `J = DΩ`.

The central geometric object (Section 3): for velocity directions `w = u ⊕ v ∈ ℝ^{2n}`, the
ternary form `h_w(x,y,t) = F_n(x, yα + tu, yβ + tv)` and the *finite free curve*
`C_w = V(h_w) ⊂ ℙ²_ℝ`. `h_w` is hyperbolic in the `x` direction (by Walsh); Helton–Vinnikov gives
`h_w = det(xI − yA_w − tB_w)` with real symmetric `A_w, B_w`.

Main results and where they are proved:

| Statement | Content | Section | Book |
|---|---|---|---|
| Theorem 1.1 (matrix defect) | `‖w‖² − ‖Jw‖² + 2n ū v̄ = ‖off_{A_w}(B_w)‖²_F` | 3 | ch. 6 |
| Theorem 1.2 (split classification) | `h_{u⊕v}` splits into `n` real lines iff `u = a·1 + c·α°`, `v = b·1 + c·β°`; split locus `L_{α,β}` is 3-dimensional | 3 | ch. 7 |
| Corollary 1.3 (unit singular direction) | `J` restricted to centered directions has operator norm 1, singular value 1 simple, kernel `span{α°⊕β°}` | 3 | ch. 7 |
| Theorem 1.5 (Hermite equality) | Equality in finite free Stam / entropy-power iff both inputs are translated, positively scaled `He_n` | 4 | ch. 8 |
| Section 5 | Strict contraction of the root map under convolution (uses Fujie) | 5 | ch. 9 |
| Theorem 6.x | Tangent convolution at a collision; discriminant and information at the boundary | 6 | ch. 10 |
| Theorem 1.6 / 7.x | Real singularities of `C_w` are ordinary multiple points, in at most one fiber; ≥ `2n−2` non-real discriminant zeros for `n ≥ 3`; entropy detects the equality direction | 7 | ch. 11 |
| Section 8 | Open questions (Conjecture 8.1) | 8 | ch. 13 |

Dependency order for formalization follows the paper: Section 2 (convolution, score, Hermite
identities) → Section 3 (curve, defect, split locus) → Section 4 (equality) → Sections 5–7.
**Status (2026-09-21):** book chapters 2 to 11 and 15 are fully formalized — that is, all of the
paper's Sections 2 to 8 (six
modules of `Polynomial/`, ten of `Convolution/`, seven of `Score/`, nine of `Curve/`, seven of
`Equality/`, five of `Contraction/`, six of `Tangent/`, six of `Geometry/`, three of `Outlook/`,
and thirty-six
modules of `ToMathlib/`
below them — that last figure is the number of
distinct `ToMathlib` modules `FiniteFreeCurves/` imports, mechanically
`grep -rho 'ToMathlib\.[A-Za-z0-9_.]*' FiniteFreeCurves/ | sort -u | wc -l`, which is how it is
to be recomputed; it had drifted to "twenty-five" before the code review of
`records/20260921_043053`), and chapter 14's reduction of Helton–Vinnikov to Hanselka's theorem is done
(`records/20260917_160239`, five modules of `HeltonVinnikov/`, a sixth — the reduction to an
irreducible factor, `ms:hv-irreducible` —, a seventh — Sylvester's theorem for the trace
form, `ms:hv-sylvester` —, an eighth — Bender's lemma on the scaled trace form,
`ms:hv-codifferent` —, a ninth — Harder–Djoković, `ms:hv-harder` — and a tenth —
Hanselka's Lemmas 3.3 and 3.4 and his Corollary 3.5, `ms:hv-laurentsplit` and
`ms:hv-unramified`, both in `Unramified.lean` — in
`records/20260917_180012`, whose fifth to eighth parts add no `HeltonVinnikov/` module
but work in `ToMathlib/`: Newton–Puiseux over power series as `ms:hv-hensel` and
`ms:hv-puiseux`, over Laurent series as `ms:hv-laurent`, the classification of the finite
extensions of `K⸨X⸩` as `ms:hv-ramified`, and Hanselka's Lemma 3.4 — splitting over `ℝ((x))` —
as `ms:hv-realsplit`; an eleventh — his Corollary 4.2 from his Theorem 4.1 as an explicit
hypothesis, `ms:hv-classgroup`, in `ClassGroup.lean` —; and a twelfth — the assembly,
`ms:hv-main`, in `Main.lean`, which carries that one hypothesis to `hanselka` itself, so that
**the chain is complete**). The only `sorry` in the package is
`HeltonVinnikov.classGroup_exists_pow_eq` (Hanselka's Theorem 4.1, stated for an arbitrary
Dedekind domain finitely generated over an algebraically closed field of characteristic zero,
in `Hanselka.lean`, which imports `Main.lean` and proves `classGroupDivisible` and `hanselka`
from it). Chapter 6 was done in `records/20260919_091713` (`Curve/Defect.lean`, Theorem 1.1:
`exists_symm_pencil` — the single consumer of `heltonVinnikov` —, `defect`,
`diag_eq_jacobian`, `trace_mul_self_eq_of_represents`, `defect_eq_offDiagEnergy`, the splitting
criterion, and paper Example 3.1 as two named theorems; and `Curve/Stam.lean`, Corollary 3.2).
Chapter 7 was done in `records/20260919_154912`, chapter 8 in
`records/20260921_003521`, chapter 9 in `records/20260921_020638`, chapter 10 in
`records/20260921_033602`, chapter 11 in `records/20260921_043053` and chapter 15 in
`records/20260921_070719`; see the layout
paragraphs above. Chapters 9, 10 and 15 are entirely
unconditional, as predicted for 9 and 10 — Sections 5 and 6 of the paper use Fujie and not the
determinantal representation — and so is all of chapter 11 but its last four theorems. **The
main library now covers the whole mathematical content of the paper**, and the only milestone
boxes of the book that are not done are the two postponed "easy cases" boxes, `ms:walsh-easy`
and `ms:fujie-easy`. Chapter 5 was done
in `records/20260917_145632` with the same spec-first, parallel-workers method. Chapter 4 was done in
`records/20260917_064020`, designed as a spec first and implemented by parallel workers each
confined to its own modules; its non-obvious routes: the semigroup law of the heat polynomials
and the dilation formula are both *uniqueness for the Hermite equation* (`eq_heatPoly_of_ode`,
stated for every parameter `τ`, so chapter 8 needs no transport by dilation), the real roots of
`H_{n,τ}` come from a Gaussian–Rolle induction on `n` run for every `τ > 0` at once (no
`hermiteR`, no Rodrigues formula; Mathlib's `hermite` mapped to `ℝ` *is* `heatPoly n 1`), the
smooth-roots theorem is stated for an arbitrary family `P : E → ℝ[X]` with `C^k` coefficients
(`Polynomial/SmoothRoots.lean`, Mathlib's `ContDiffAt.implicitFunction`, applied with `k = ω`),
the heat-flow velocity needs a *sorted* root vector (`heatFlow r 0 = r` only then), and score
transport is proved for sorted inputs and transferred to injective ones by the permutation
covariance of the Jacobian (`jacobian_comp_perm_left`). Chapter 3 was done in
`records/20260915_053916`; its non-obvious route is the permutation formula (paper Lemma 2.1)
proved by induction on `n` through a root-splitting recursion derived from the operator form
(`X_sub_C_mul_conv_rootPoly` in `Convolution/Permutation.lean`) and Mathlib's
`Equiv.Perm.decomposeFin`, not through elementary symmetric polynomials; associativity is proved
through the differential symbol (`Convolution/Symbol.lean`); and every "`n - 1`" statement of the
book (paper eq. (65), `normDeriv_conv`) is stated in degree `n + 1` instead.
Section 4 needs Corollary 1.3, which needs Theorems 1.1–1.2. The book's Chapter 1 has the
dependency graph and the milestone order; its Appendix A.1.1 maps every numbered paper statement
to a book section and a planned Lean name. Design decisions already taken in the book (convolution
defined by the coefficient formula, `H_{n,τ}` by the heat operator, root vectors as `Fin n → ℝ`,
roots as Mathlib multisets, Jacobian as `fderiv`, ternary forms as families `ℝ → ℝ → ℝ[X]`) are
binding unless a session records a reason to change them.

**Use Mathlib's definition whenever one exists, and keep hypotheses minimal** (the user's
instruction, `records/20260914_030224`). This outranks a book design decision: if the book plans a
definition Mathlib already has, change the book. Already applied, and the reason the names below
are what they are — do not reintroduce the left-hand column:

| was | is |
|---|---|
| `translate a p` | `Polynomial.taylor (-a) p` |
| `dilate n c p` | `Polynomial.scaleRoots p c` (no `c ≠ 0` anywhere) |
| `mean ρ` | `Finset.expect`, i.e. `𝔼 i, ρ i` |
| `center ρ` | `Fintype.balance ρ` |
| `realRooted_iff_card_roots`, `RealRooted.card_roots`, `RealRooted.mul` | the `Polynomial.Splits` lemmas themselves |
| `rootPoly (α : Fin n → ℝ) : ℝ[X]` | `rootPoly {R} [CommRing R] (α : Fin n → R) : R[X]` (same name, general ring) |
| `conv n (p q : ℝ[X])`, `convWeight n i j : ℝ` | `conv n (p q : K[X])`, `convWeight K n i j : K` for any `[Field K]` (`[CharZero K]` where `n!` is inverted) |

Before adding a definition, search Mathlib for it (`lake exe loogle`, `grep`), and before adding a
hypothesis, check whether the statement is in fact true without it — Lean's `x/0 = 0`, `0⁻¹ = 0`
and the empty-`Finset` conventions usually make the `n = 0` case come out right on its own, so
`[NeZero n]` is more often an artifact of a proof than a part of a statement.
