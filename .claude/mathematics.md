# The mathematics, at the level needed to navigate the paper

Objects (paper §§1–2): monic degree-`n` real-rooted polynomials `P_α = ∏(x − α_i)`, the finite
free additive convolution `⊞_n` (coefficient formula, §2), the score `s(α)_i = Σ_{j≠i} 1/(α_i − α_j)`,
Fisher information `Φ_n`, entropy `χ_n`, entropy power `N_n`, Hermite polynomials `H_{n,τ}` with
`H_{n,τ} ⊞_n H_{n,σ} = H_{n,τ+σ}`, the root map `Ω(α,β)` (roots of `P_α ⊞_n P_β`) and its Jacobian
`J = DΩ`. Central object (§3): for `w = u ⊕ v ∈ ℝ^{2n}` the ternary form
`h_w(x,y,t) = F_n(x, yα + tu, yβ + tv)` and the curve `C_w = V(h_w) ⊂ ℙ²_ℝ`, hyperbolic in `x` by
Walsh, with `h_w = det(xI − yA_w − tB_w)`, `A_w, B_w` real symmetric, by Helton–Vinnikov.

| Statement | Content | § | Book |
|---|---|---|---|
| Thm 1.1 (matrix defect) | `‖w‖² − ‖Jw‖² + 2n ū v̄ = ‖off_{A_w}(B_w)‖²_F` | 3 | ch. 11 |
| Thm 1.2 (split classification) | `h_{u⊕v}` splits into lines iff `u = a·1 + c·α°`, `v = b·1 + c·β°`; the split locus is 3-dimensional | 3 | ch. 12 |
| Cor 1.3 (unit singular direction) | `J` on centered directions has norm 1, singular value 1 simple, kernel `span{α°⊕β°}` | 3 | ch. 12 |
| Thm 1.5 (Hermite equality) | equality in Stam / entropy power iff both inputs are translated, scaled `He_n` | 4 | ch. 13 |
| §5 | strict contraction of the root map (uses Fujie) | 5 | ch. 14 |
| Thm 6.x | tangent convolution at a collision; discriminant and information at the boundary | 6 | ch. 15 |
| Thm 1.6 / 7.x | real singularities are ordinary multiple points in at most one fiber; ≥ `2n−2` non-real discriminant zeros; entropy detects the equality direction | 7 | ch. 16 |
| §8, App. A–B | Conjecture 8.1 and its degree-3 case, coupling spectrum, local convergence | 8 | ch. 17 |

**Status: complete.** The package formalizes the paper's §§2–8 and Appendices A–B (book chapters
3–4 and 7–17; what is only in part or not at all is `partial`/`not-formalized` under
`formalization.yaml`'s `alignment`) and proves the three external theorems (chapters 5, 6 and
18–24); it has no `sorry` and every declaration's axioms are `[propext, Classical.choice,
Quot.sound]`. The
two optional easy-cases proofs of Walsh and Fujie remain postponed (`Walsh/Easy.lean`,
`Fujie/Easy.lean` do not exist). Which module proves what and which routes it took:
`.claude/rules/chapter-status.md`, loaded with any file of `FiniteFreeCurves/`.

Routes of the convolution and score modules worth knowing: the permutation formula (paper
Lemma 2.1) is proved by induction on `n` through `X_sub_C_mul_conv_rootPoly` and `Equiv.Perm.decomposeFin`, not through
elementary symmetric polynomials; associativity goes through the differential symbol
(`Convolution/Symbol.lean`); every "`n − 1`" statement of the paper is stated in degree `n + 1`.
The semigroup law and the dilation formula are uniqueness for the Hermite equation
(`eq_heatPoly_of_ode`, every `τ`); the real roots of `H_{n,τ}` come from a Gaussian–Rolle
induction (Mathlib's `hermite` mapped to `ℝ` *is* `heatPoly n 1`); the smooth-roots theorem
(`Polynomial/SmoothRoots.lean`, `ContDiffAt.implicitFunction` with `k = ω`) takes any family
`P : E → ℝ[X]` with `C^k` coefficients; score transport is proved for sorted inputs and
transferred by `jacobian_comp_perm_left`.

Design decisions of the library are binding unless a session records a reason: convolution by
the coefficient formula, `H_{n,τ}` by the heat operator, root vectors `Fin n → ℝ`, roots as
Mathlib multisets, the Jacobian as `fderiv`, ternary forms as families `ℝ → ℝ → ℝ[X]`. The book's
Appendix A maps every numbered paper statement to a book section and a Lean name.

**Use Mathlib's definition whenever one exists, and keep hypotheses minimal** (the user's rule;
it outranks a design decision — change the book with the code). Do not reintroduce the left
column:

| was | is |
|---|---|
| `translate a p` | `Polynomial.taylor (-a) p` |
| `dilate n c p` | `Polynomial.scaleRoots p c` (no `c ≠ 0`) |
| `mean ρ`, `center ρ` | `𝔼 i, ρ i` (`Finset.expect`), `Fintype.balance ρ` |
| `realRooted_iff_card_roots`, `RealRooted.card_roots`, `RealRooted.mul` | the `Polynomial.Splits` lemmas |
| `rootPoly (α : Fin n → ℝ)` | `rootPoly {R} [CommRing R] (α : Fin n → R)` |
| `conv n (p q : ℝ[X])`, `convWeight n i j : ℝ` | over any `[Field K]` (`[CharZero K]` where `n!` is inverted) |

Before adding a hypothesis, check the statement without it: `x/0 = 0`, `0⁻¹ = 0` and empty-`Finset`
conventions usually make `n = 0` right on its own, so `[NeZero n]` is more often an artifact of a
proof than part of a statement.
