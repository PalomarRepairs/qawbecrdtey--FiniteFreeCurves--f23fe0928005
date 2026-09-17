module

public import FiniteFreeCurves.Convolution.Derivative
public import Fujie.Laguerre
public import Fujie.Span
public import Walsh.Statement
public import ToMathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# The pencil argument for cofactors

Fix `q` real-rooted of degree `n` and a point `c`. The proof of Fujie's theorem studies the two
linear functionals

  `Φ(P) = (P ⊞[n] q)(c)`  and  `Ψ(P) = Φ(∂P) = (∂P ⊞[n] q)(c) = (P ⊞[n] q)'(c)`

on polynomials of degree `≤ n` (`evalConv`, `evalConvPair = (Φ, Ψ)`); for `P` of degree `n`,
`c` is a root of `P ⊞[n] q` of multiplicity `≥ 2` iff `(Φ, Ψ)(P) = 0`
(`two_le_rootMultiplicity_iff_evalConvPair`).

The key consequence of Laguerre's inequality (`Fujie/Laguerre.lean`) and Walsh's theorem
(`Walsh/Statement.lean`) is `evalConv_cofactor_eq_zero`: if `c` is a root of `p ⊞[n] q` of
multiplicity *exactly* two and `p = (X - γ) P`, then `Φ(P) = 0`. Indeed `(X - (γ - t)) P` is
real-rooted for every real `t`, so the pencil `(p ⊞[n] q) + t (P ⊞[n] q)` is real-rooted for
every `t` by Walsh, and the pencil lemma applies. This is the algebraic replacement for the
continuity argument of `Fuj26`, Appendix A (the cases "2a" and "1" there).

The last lemma, `exists_atom_of_factor`, transfers the conclusion of the theorem from a
polynomial `Q · P` back to `R · P` when the roots of `Q` are simple and are not roots of `P`:
this is what makes the descent steps of `Fujie/Descent.lean` inductive.
-/

open Polynomial Finset FiniteFree

namespace Fujie

variable {n : ℕ}

/-- The linear functional `Φ : P ↦ (P ⊞[n] q)(c)`. -/
noncomputable def evalConv (n : ℕ) (q : ℝ[X]) (c : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  (leval c).comp ((convBilin n).flip q)

/-- `Φ(P) = (P ⊞[n] q)(c)`. -/
@[simp] theorem evalConv_apply (q : ℝ[X]) (c : ℝ) (P : ℝ[X]) :
    evalConv n q c P = (P ⊞[n] q).eval c := by
  simp [evalConv, leval]

/-- The pair of functionals `(Φ, Ψ) = (Φ, Φ ∘ ∂)`. -/
noncomputable def evalConvPair (n : ℕ) (q : ℝ[X]) (c : ℝ) : ℝ[X] →ₗ[ℝ] ℝ × ℝ :=
  (evalConv n q c).prod ((evalConv n q c).comp derivative)

/-- `(Φ, Ψ)(P) = 0` iff `(P ⊞[n] q)(c) = 0` and `(∂P ⊞[n] q)(c) = 0`. -/
theorem evalConvPair_eq_zero_iff (q : ℝ[X]) (c : ℝ) (P : ℝ[X]) :
    evalConvPair n q c P = 0 ↔ (P ⊞[n] q).eval c = 0 ∧ (derivative P ⊞[n] q).eval c = 0 := by
  simp [evalConvPair, Prod.ext_iff]

/-- `p ⊞[n] q ≠ 0` for `p`, `q` nonzero of degree `n`. -/
theorem conv_ne_zero {p q : ℝ[X]} (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hpn : p.natDegree = n)
    (hqn : q.natDegree = n) : p ⊞[n] q ≠ 0 := by
  intro h
  have := coeff_conv_self (n := n) p q
  rw [h, coeff_zero, ← hpn, coeff_natDegree, hpn, ← hqn, coeff_natDegree] at this
  exact mul_ne_zero (leadingCoeff_ne_zero.2 hp0) (leadingCoeff_ne_zero.2 hq0) this.symm

/-- For `P` of degree `≤ n` with `P ⊞[n] q ≠ 0`: `c` is a root of `P ⊞[n] q` of multiplicity
`≥ 2` iff `(Φ, Ψ)(P) = 0`. -/
theorem two_le_rootMultiplicity_iff_evalConvPair {P q : ℝ[X]} (hP : P.natDegree ≤ n)
    (hne : P ⊞[n] q ≠ 0) (c : ℝ) :
    2 ≤ (P ⊞[n] q).rootMultiplicity c ↔ evalConvPair n q c P = 0 := by
  rw [evalConvPair_eq_zero_iff, ← derivative_conv_left hP, show (2 : ℕ) = 1 + 1 from rfl,
    Nat.succ_le_iff, one_lt_rootMultiplicity_iff_isRoot hne]
  rfl

/-- A root of multiplicity `≥ 2` but not `≥ 3` is a root of multiplicity exactly two: the
second derivative does not vanish there. -/
theorem eval_derivative_derivative_ne_zero {f : ℝ[X]} (hf : f ≠ 0) {c : ℝ}
    (h2 : 2 ≤ f.rootMultiplicity c) (h3 : ¬ 3 ≤ f.rootMultiplicity c) :
    (derivative (derivative f)).eval c ≠ 0 := by
  intro h
  apply h3
  rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.succ_le_iff,
    lt_rootMultiplicity_iff_isRoot_iterate_derivative hf]
  have h1 := (one_lt_rootMultiplicity_iff_isRoot hf).1 (Nat.succ_le_iff.1 h2)
  intro m hm
  interval_cases m
  · exact h1.1
  · exact h1.2
  · exact h

/-- Real-rootedness and degree of `(X - a) P`, from those of `p = (X - γ) P`. -/
theorem realRooted_X_sub_C_mul {p P : ℝ[X]} (hp : RealRooted p) {γ : ℝ} (hP : p = (X - C γ) * P)
    (a : ℝ) : RealRooted ((X - C a) * P) :=
  splits_X_sub_C_mul_iff.2 (splits_X_sub_C_mul_iff.1 (hP ▸ hp))

/-- The degree of `(X - a) P` equals the degree of `p = (X - γ) P` (for `p ≠ 0`). -/
theorem natDegree_X_sub_C_mul_eq {p P : ℝ[X]} (hp0 : p ≠ 0) {γ : ℝ} (hP : p = (X - C γ) * P)
    (a : ℝ) : ((X - C a) * P).natDegree = p.natDegree := by
  have hP0 : P ≠ 0 := fun h ↦ hp0 (by rw [hP, h, mul_zero])
  rw [hP, (monic_X_sub_C _).natDegree_mul' hP0, (monic_X_sub_C _).natDegree_mul' hP0,
    natDegree_X_sub_C, natDegree_X_sub_C]

/-- Laguerre's consequence for cofactors: if `c` is a root of `p ⊞[n] q` of multiplicity exactly
two and `p = (X - γ) P`, then `Φ(P) = (P ⊞[n] q)(c) = 0`. -/
theorem evalConv_cofactor_eq_zero {q : ℝ[X]} (hq : RealRooted q) (hqn : q.natDegree = n)
    {p : ℝ[X]} (hp : RealRooted p) (hpn : p.natDegree = n) {c : ℝ}
    (h2 : 2 ≤ (p ⊞[n] q).rootMultiplicity c) (h3 : ¬ 3 ≤ (p ⊞[n] q).rootMultiplicity c)
    {γ : ℝ} {P : ℝ[X]} (hP : p = (X - C γ) * P) : (P ⊞[n] q).eval c = 0 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [zero_conv, rootMultiplicity_zero] at h2
    exact absurd h2 (by norm_num)
  have hne : p ⊞[n] q ≠ 0 := by
    rintro h
    rw [h, rootMultiplicity_zero] at h2
    exact absurd h2 (by norm_num)
  have h1 := (one_lt_rootMultiplicity_iff_isRoot hne).1 (Nat.succ_le_iff.1 h2)
  refine eval_eq_zero_of_pencil (F := p ⊞[n] q) (G := P ⊞[n] q) (fun t ↦ ?_) h1.1 h1.2
    (eval_derivative_derivative_ne_zero hne h2 h3)
  have hpencil : p ⊞[n] q + t • (P ⊞[n] q) = ((X - C (γ - t)) * P) ⊞[n] q := by
    rw [← conv_smul_left, ← conv_add_left, hP, smul_eq_C_mul, C_sub]
    ring_nf
  rw [hpencil]
  exact RealRooted.conv (realRooted_X_sub_C_mul hp hP _)
    hq ((natDegree_X_sub_C_mul_eq hp0 hP _).trans hpn) hqn

/-- Transfer of the conclusion: if `p = R · P` and `p' = Q · P`, where the roots of `Q` are
simple and are not roots of `P`, then an atom of `(p', q)` with total multiplicity `≥ n + 2` is
an atom of `(p, q)` with total multiplicity `≥ n + 2`. -/
theorem exists_atom_of_factor {q : ℝ[X]} (hq0 : q ≠ 0) (hqn : q.natDegree = n) {c : ℝ}
    {p p' P Q R : ℝ[X]} (hp : p = R * P) (hp' : p' = Q * P) (hR0 : R ≠ 0) (hP0 : P ≠ 0)
    (hQ : ∀ a, Q.IsRoot a → ¬ P.IsRoot a) (hQ1 : ∀ a, Q.rootMultiplicity a ≤ 1)
    (h : ∃ a b, a + b = c ∧ n + 2 ≤ p'.rootMultiplicity a + q.rootMultiplicity b) :
    ∃ a b, a + b = c ∧ n + 2 ≤ p.rootMultiplicity a + q.rootMultiplicity b := by
  obtain ⟨a, b, hab, hle⟩ := h
  refine ⟨a, b, hab, ?_⟩
  have hb : q.rootMultiplicity b ≤ n := hqn ▸ rootMultiplicity_le_natDegree hq0 b
  have hp'0 : p' ≠ 0 := by
    rintro rfl
    rw [rootMultiplicity_zero] at hle
    lia
  have hQ0 : Q ≠ 0 := fun h ↦ hp'0 (by rw [hp', h, zero_mul])
  have hQP : Q * P ≠ 0 := mul_ne_zero hQ0 hP0
  have hRP : R * P ≠ 0 := mul_ne_zero hR0 hP0
  rw [hp', rootMultiplicity_mul hQP] at hle
  rw [hp, rootMultiplicity_mul hRP]
  by_cases ha : Q.IsRoot a
  · have h1 := hQ1 a
    have h2 := rootMultiplicity_eq_zero (hQ a ha)
    lia
  · rw [rootMultiplicity_eq_zero ha] at hle
    lia

end Fujie
