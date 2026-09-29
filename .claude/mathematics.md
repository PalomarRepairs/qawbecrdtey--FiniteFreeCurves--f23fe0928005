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
| Thm 1.1 (matrix defect) | `‖w‖² − ‖Jw‖² + 2n ū v̄ = ‖off_{A_w}(B_w)‖²_F` | 3 | ch. 6 |
| Thm 1.2 (split classification) | `h_{u⊕v}` splits into lines iff `u = a·1 + c·α°`, `v = b·1 + c·β°`; the split locus is 3-dimensional | 3 | ch. 7 |
| Cor 1.3 (unit singular direction) | `J` on centered directions has norm 1, singular value 1 simple, kernel `span{α°⊕β°}` | 3 | ch. 7 |
| Thm 1.5 (Hermite equality) | equality in Stam / entropy power iff both inputs are translated, scaled `He_n` | 4 | ch. 8 |
| §5 | strict contraction of the root map (uses Fujie) | 5 | ch. 9 |
| Thm 6.x | tangent convolution at a collision; discriminant and information at the boundary | 6 | ch. 10 |
| Thm 1.6 / 7.x | real singularities are ordinary multiple points in at most one fiber; ≥ `2n−2` non-real discriminant zeros; entropy detects the equality direction | 7 | ch. 11 |
| §8, App. A–B | Conjecture 8.1 and its degree-3 case, coupling spectrum, local convergence | 8 | ch. 15 |

**Status: complete.** Book chapters 2–11 and 15 formalize all of the paper's §§2–8 and
Appendices A–B; chapters 12–14 prove the three external theorems; the package has no `sorry` and
every declaration's axioms are `[propext, Classical.choice, Quot.sound]`. The only milestone boxes
not done are the two postponed easy-cases boxes, `ms:walsh-easy` and `ms:fujie-easy` (the
Helton–Vinnikov one was dropped). Where each chapter lives and which routes it took:
`.claude/rules/chapter-status.md`, loaded with any file of `FiniteFreeCurves/`. The book's count of
`ToMathlib` modules the main library imports is recomputed with
`grep -rho 'ToMathlib\.[A-Za-z0-9_.]*' FiniteFreeCurves/ | sort -u | wc -l`.

Routes of chapters 3–4 worth knowing: the permutation formula (paper Lemma 2.1) is proved by
induction on `n` through `X_sub_C_mul_conv_rootPoly` and `Equiv.Perm.decomposeFin`, not through
elementary symmetric polynomials; associativity goes through the differential symbol
(`Convolution/Symbol.lean`); every "`n − 1`" statement of the book is stated in degree `n + 1`.
The semigroup law and the dilation formula are uniqueness for the Hermite equation
(`eq_heatPoly_of_ode`, every `τ`); the real roots of `H_{n,τ}` come from a Gaussian–Rolle
induction (Mathlib's `hermite` mapped to `ℝ` *is* `heatPoly n 1`); the smooth-roots theorem
(`Polynomial/SmoothRoots.lean`, `ContDiffAt.implicitFunction` with `k = ω`) takes any family
`P : E → ℝ[X]` with `C^k` coefficients; score transport is proved for sorted inputs and
transferred by `jacobian_comp_perm_left`.

Design decisions of the book are binding unless a session records a reason: convolution by the
coefficient formula, `H_{n,τ}` by the heat operator, root vectors `Fin n → ℝ`, roots as Mathlib
multisets, the Jacobian as `fderiv`, ternary forms as families `ℝ → ℝ → ℝ[X]`. Appendix A.1.1 maps
every numbered paper statement to a book section and a Lean name.

**Use Mathlib's definition whenever one exists, and keep hypotheses minimal** (the user's rule;
it outranks a book design decision — change the book). Do not reintroduce the left column:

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
