module

public import FiniteFreeCurves.Curve.Defect
public import FiniteFreeCurves.Curve.Split
public import FiniteFreeCurves.Score.Transport
public import ToMathlib.Algebra.BigOperators.Fin
public import ToMathlib.Algebra.Order.BigOperators.Ring.Finset

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Paper Conjecture 8.1: stability of finite free contraction

Book chapter 15 §1.1, paper Section 8, equations (100) and (102). The conjecture is that the
Jacobian defect controls the squared distance of the velocity from the split locus, with a
constant depending only on the degree:

  `‖w‖² - ‖Jw‖² ≥ cₙ · 4 V_p V_q / (V_p + V_q)² · dist(w, L_{α,β})²`

for every separately centered `w = u ⊕ v`. `IsStabilityConstant n c` is the inequality for one
constant, `StabilityConjecture n` is the existence of a positive one, and the paper's
degree-three computation gives both halves of `c₃ = 1/2`:
`isStabilityConstant_three` that it works, `le_half_of_isStabilityConstant_three` that nothing
larger does, and `isGreatest_isStabilityConstant_three` the two together.

The degree-three argument is in two pieces. `sum_sq_jacobian_three` is the geometry: centered
vectors of `ℝ³` form a *plane*, so the squared output speed `‖Jw‖²` is determined by the first
three central moments of the inputs and the two pairings of `w` with them, in closed form. The
rest — Cauchy--Schwarz on the complement of the radial line, and the arithmetic of the private
helper `defect_ge_of_sum_sq_jacobian` — turns that into the inequality. The same closed formula is
what makes the paper's sharp example computable.

Everything here is **unconditional**: the Helton--Vinnikov assumption is not used, only Walsh's
theorem and Fujie's (through `rootMap` and `jacobian`), the moment identities, and the
definition `defect` from `Curve/Defect.lean`.
-/

open Finset
open scoped BigOperators

namespace FiniteFree

variable {n : ℕ} {α β : Fin n → ℝ}

/-! ### The squared distance to the split locus -/

/-- The squared Euclidean distance from a velocity `w = u ⊕ v` to the split locus, the right-hand
side of paper eq. (100).

It is written out as an infimum of explicit sums of squares rather than as
`Metric.infDist w (splitLocus α β)`. Mathlib does have the Euclidean structure — it is
`EuclideanSpace ℝ (Fin n)` and `WithLp 2 (· × ·)` — but this project's root vectors are bare
functions `Fin n → ℝ` by design (book §2.2.1), and on the *bare* product the metric is the sup
one: the sup norm on each factor, the maximum of the two. Using `Metric.infDist` here would
therefore state a different, strictly weaker inequality, and stating it correctly would mean
carrying the equivalence with `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))`
through the split locus and the defect. The centered root distance of paper Section 5 is written
out by hand for the same reason (`centeredDist`, `Contraction/Transport.lean`). -/
noncomputable def sqDistSplitLocus (α β : Fin n → ℝ) (w : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ⨅ z : splitLocus α β,
    ∑ i, (w.1 i - (z : (Fin n → ℝ) × (Fin n → ℝ)).1 i) ^ 2 +
      ∑ i, (w.2 i - (z : (Fin n → ℝ) × (Fin n → ℝ)).2 i) ^ 2

/-- Paper eq. (100): on the separately centered space the distance to the split locus is the
distance to the radial line `span{α° ⊕ β°}`, so the infimum is attained at the orthogonal
projection there and equals `‖w‖² - ⟨w, α°⊕β°⟩²/‖α°⊕β°‖²`. That reduction is
`splitLocus_inf_separatelyCentered` (`Curve/SingularDirection.lean`), which this module does not
import; it is re-proved here from `mem_splitLocus_iff` alone, in the two lines `hval` and
`hquad`, because importing that file would drag Corollary 1.3 — the one conditional statement of
chapter 7 — under an otherwise unconditional module.

No hypothesis is needed beyond the centering: when `α` and `β` are both constant the radial
line is `{0}`, the split locus meets `𝒱` in `{0}` and the distance is `‖w‖²`, which is what the
formula gives, since `⟨w, 0⟩² / 0 = 0`. -/
theorem sqDistSplitLocus_eq {u v : Fin n → ℝ} (hw : (u, v) ∈ separatelyCentered n) :
    sqDistSplitLocus α β (u, v) = ∑ i, u i ^ 2 + ∑ i, v i ^ 2 -
      (∑ i, Fintype.balance α i * u i + ∑ i, Fintype.balance β i * v i) ^ 2 /
        (∑ i, Fintype.balance α i ^ 2 + ∑ i, Fintype.balance β i ^ 2) := by
  obtain ⟨hu, hv⟩ := mem_separatelyCentered.1 hw
  have ha0 : ∑ i, Fintype.balance α i = 0 := Fintype.sum_balance α
  have hb0 : ∑ i, Fintype.balance β i = 0 := Fintype.sum_balance β
  set a := Fintype.balance α with hadef
  set b := Fintype.balance β with hbdef
  set R := ∑ i, a i ^ 2 + ∑ i, b i ^ 2 with hRdef
  set S := ∑ i, a i * u i + ∑ i, b i * v i with hSdef
  set W := ∑ i, u i ^ 2 + ∑ i, v i ^ 2 with hWdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  have hCS : S ^ 2 ≤ R * W := by
    rw [hRdef, hSdef, hWdef]
    exact Finset.sum_mul_add_sum_mul_sq_le univ univ a u b v
  have hS0 : R = 0 → S = 0 := fun hR ↦ by
    rw [hR, zero_mul] at hCS
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hCS (sq_nonneg S))
  -- the squared distance to the point `(s·1 + c·α°, t·1 + c·β°)` of the split locus
  have hval : ∀ s t c : ℝ,
      ∑ i, (u i - (s • (1 : Fin n → ℝ) + c • a) i) ^ 2 +
        ∑ i, (v i - (t • (1 : Fin n → ℝ) + c • b) i) ^ 2 =
        W - 2 * c * S + c ^ 2 * R + n * (s ^ 2 + t ^ 2) := by
    have e : ∀ (ρ ω : Fin n → ℝ) (s c : ℝ), ∑ i, ρ i = 0 → ∑ i, ω i = 0 →
        ∑ i, (ω i - (s • (1 : Fin n → ℝ) + c • ρ) i) ^ 2 =
          ∑ i, ω i ^ 2 - 2 * c * ∑ i, ρ i * ω i + c ^ 2 * ∑ i, ρ i ^ 2 + n * s ^ 2 := by
      intro ρ ω s c hρ hω
      have hpt : ∀ i, (ω i - (s • (1 : Fin n → ℝ) + c • ρ) i) ^ 2 =
          ω i ^ 2 - 2 * c * (ρ i * ω i) + c ^ 2 * ρ i ^ 2 + s ^ 2 - 2 * s * ω i +
            2 * (s * c) * ρ i := by
        intro i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        ring
      simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hρ, hω, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_zero, sub_zero, add_zero]
    intro s t c
    rw [e a u s c ha0 hu, e b v t c hb0 hv, hRdef, hSdef, hWdef]
    ring
  -- minimising the quadratic `c ↦ c² R - 2 c S`
  have hquad : ∀ c : ℝ, 2 * c * S - c ^ 2 * R ≤ S ^ 2 / R := by
    intro c
    rcases eq_or_lt_of_le hR0 with hR | hR
    · rw [← hR, hS0 hR.symm]
      simp
    · rw [le_div_iff₀ hR]
      nlinarith [sq_nonneg (c * R - S)]
  have hmem : ∀ s t c : ℝ,
      ((s • (1 : Fin n → ℝ) + c • a, t • (1 : Fin n → ℝ) + c • b) :
        (Fin n → ℝ) × (Fin n → ℝ)) ∈ splitLocus α β :=
    fun s t c ↦ (mem_splitLocus_iff _ _).2 ⟨s, t, c, by rw [hadef], by rw [hbdef]⟩
  have hbdd : BddBelow (Set.range fun z : splitLocus α β ↦
      ∑ i, (u i - (z : (Fin n → ℝ) × (Fin n → ℝ)).1 i) ^ 2 +
        ∑ i, (v i - (z : (Fin n → ℝ) × (Fin n → ℝ)).2 i) ^ 2) := by
    refine ⟨0, ?_⟩
    rintro y ⟨z, rfl⟩
    positivity
  have : Nonempty (splitLocus α β) := ⟨0⟩
  rw [sqDistSplitLocus]
  refine le_antisymm ?_ (le_ciInf ?_)
  · refine ciInf_le_of_le hbdd ⟨_, hmem 0 0 (S / R)⟩ ?_
    rw [hval 0 0 (S / R)]
    rcases eq_or_lt_of_le hR0 with hR | hR
    · rw [← hR, hS0 hR.symm]
      simp
    · have hcalc : W - 2 * (S / R) * S + (S / R) ^ 2 * R + n * ((0 : ℝ) ^ 2 + 0 ^ 2) =
          W - S ^ 2 / R := by
        field_simp
        ring
      rw [hcalc]
  · rintro ⟨⟨p, q⟩, hz⟩
    obtain ⟨s, t, c, rfl, rfl⟩ := (mem_splitLocus_iff _ _).1 hz
    change W - S ^ 2 / R ≤ ∑ i, (u i - (s • (1 : Fin n → ℝ) + c • a) i) ^ 2 +
      ∑ i, (v i - (t • (1 : Fin n → ℝ) + c • b) i) ^ 2
    rw [hval s t c]
    have hcard : (0 : ℝ) ≤ n * (s ^ 2 + t ^ 2) := by positivity
    linarith [hquad c]

/-! ### Degree three: the squared output speed -/

/-! Four ways of rearranging a sum over `Fin 3`, used by both halves of the degree-three
computation. None of them mentions the paper's data; they are `private` because their only
purpose is to keep the two proofs below readable. -/

private theorem sum_quadratic_three (ρ : Fin 3 → ℝ) (p q r : ℝ) :
    ∑ i, (p * ρ i ^ 2 + q * ρ i + r) = p * ∑ i, ρ i ^ 2 + q * ∑ i, ρ i + 3 * r := by
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem sum_quadratic_mul (ρ ω : Fin 3 → ℝ) (p q r : ℝ) :
    ∑ i, (p * ρ i ^ 2 + q * ρ i + r) * ω i =
      p * ∑ i, ρ i ^ 2 * ω i + q * ∑ i, ρ i * ω i + r * ∑ i, ω i := by
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]

private theorem sum_sq_mul_self (ρ : Fin 3 → ℝ) : ∑ i, ρ i ^ 2 * ρ i = ∑ i, ρ i ^ 3 :=
  sum_congr rfl fun i _ ↦ by ring

private theorem sum_mul_self (ρ : Fin 3 → ℝ) : ∑ i, ρ i * ρ i = ∑ i, ρ i ^ 2 :=
  sum_congr rfl fun i _ ↦ by ring

/-- The centered output root vector of a simple degree-three pair, with its three moments and
its injectivity, produced *opaquely*: neither half of the computation below then carries
`Fintype.balance (rootMap α β)` in its context. The equation is kept so that the differentiated
moment identities, which are stated with `Fintype.balance (rootMap α β)`, can be quoted. -/
private theorem exists_balance_rootMap {α β : Fin 3 → ℝ} (hα : Function.Injective α) {R T : ℝ}
    (hR : ∑ i, Fintype.balance α i ^ 2 + ∑ i, Fintype.balance β i ^ 2 = R)
    (hT : ∑ i, Fintype.balance α i ^ 3 + ∑ i, Fintype.balance β i ^ 3 = T) :
    ∃ g : Fin 3 → ℝ, Fintype.balance (rootMap α β) = g ∧ ∑ i, g i = 0 ∧ ∑ i, g i ^ 2 = R ∧
      ∑ i, g i ^ 3 = T ∧ Function.Injective g := by
  have hinj : Function.Injective (rootMap α β) := injective_rootMap_of_injective_left hα β
  refine ⟨Fintype.balance (rootMap α β), rfl, Fintype.sum_balance _, ?_, ?_, ?_⟩
  · rw [← hR]
    exact sum_sq_balance_sortedRoots_conv α β (realRooted_rootPoly_conv α β)
  · rw [← hT]
    exact sum_cube_balance_rootMap α β
  · intro i j hij
    refine hinj ?_
    have h : rootMap α β i - (𝔼 k, rootMap α β k) = rootMap α β j - 𝔼 k, rootMap α β k := hij
    linarith


/-- The denominator of paper eq. (102) is positive because the output is simple. For the centered
output root vector `g = Ω(α,β)°` the quantity `(∑ᵢ gᵢ²)³ - 6(∑ᵢ gᵢ³)²` is twice the squared
Vandermonde of `g` (`Fin.cube_sub_six_sq_of_sum_eq_zero`, the discriminant of the depressed cubic
with roots `g`), and `g` has distinct coordinates because `α` does (Fujie). -/
theorem six_mul_sq_lt_cube_three {α β : Fin 3 → ℝ} (hα : Function.Injective α) {R T : ℝ}
    (hR : ∑ i, Fintype.balance α i ^ 2 + ∑ i, Fintype.balance β i ^ 2 = R)
    (hT : ∑ i, Fintype.balance α i ^ 3 + ∑ i, Fintype.balance β i ^ 3 = T) :
    6 * T ^ 2 < R ^ 3 := by
  obtain ⟨g, -, hg0, hgR, hgT, hginj⟩ := exists_balance_rootMap hα hR hT
  have hd := Fin.cube_sub_six_sq_of_sum_eq_zero hg0
  rw [hgR, hgT] at hd
  have hne : (g 0 - g 1) * (g 0 - g 2) * (g 1 - g 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 fun h ↦ absurd (hginj h) (by decide))
      (sub_ne_zero.2 fun h ↦ absurd (hginj h) (by decide)))
      (sub_ne_zero.2 fun h ↦ absurd (hginj h) (by decide))
  have hpos : 0 < ((g 0 - g 1) * (g 0 - g 2) * (g 1 - g 2)) ^ 2 := sq_pos_of_ne_zero hne
  linarith

/-- Milestone `ms:conj81`, the geometric half of paper eq. (102): in degree three the squared
output speed of a separately centered velocity is determined by four numbers — the second and
third central moments `R`, `T` of the inputs and the two pairings `S`, `P` of the velocity with
the centered inputs and with their coordinatewise squares.

Centered vectors of `ℝ³` form a *plane*. In it the centered output `g = Ω(α,β)°` and the
component `Q = 3Rg² - 3Tg - R²` of `g²` orthogonal to `1` and to `g` are orthogonal, so the Gram
determinant of `Jw, g, Q` vanishes (`Fin.gram_eq_of_sum_eq_zero`). The two pairings of `Jw` are
the differentiated moment identities, `⟨Jw, g⟩ = S` and `⟨Jw, Q⟩ = 3(RP - TS)`, and `2‖Q‖²` is
`3R⁴ - 18RT²` (`Fin.two_mul_sum_sq_quadratic_of_sum_eq_zero`); dividing the Gram relation by
`3R` leaves the identity below. -/
theorem sum_sq_jacobian_three {α β : Fin 3 → ℝ} (hα : Function.Injective α)
    {u v : Fin 3 → ℝ} (hw : (u, v) ∈ separatelyCentered 3) {R T S P : ℝ}
    (hR : ∑ i, Fintype.balance α i ^ 2 + ∑ i, Fintype.balance β i ^ 2 = R)
    (hT : ∑ i, Fintype.balance α i ^ 3 + ∑ i, Fintype.balance β i ^ 3 = T)
    (hS : ∑ i, Fintype.balance α i * u i + ∑ i, Fintype.balance β i * v i = S)
    (hP : ∑ i, Fintype.balance α i ^ 2 * u i + ∑ i, Fintype.balance β i ^ 2 * v i = P) :
    R * (R ^ 3 - 6 * T ^ 2) * ∑ i, jacobian α β (u, v) i ^ 2 =
      6 * (R * P - T * S) ^ 2 + S ^ 2 * (R ^ 3 - 6 * T ^ 2) := by
  obtain ⟨hu', hv'⟩ := mem_separatelyCentered.1 hw
  have hu : ∑ i, u i = 0 := hu'
  have hv : ∑ i, v i = 0 := hv'
  have hout : SimpleRooted (rootPoly α ⊞[3] rootPoly β) := simpleRooted_conv_of_injective_left hα β
  obtain ⟨g, hgeq, hg0, hgR, hgT, -⟩ := exists_balance_rootMap hα hR hT
  set jw := jacobian α β (u, v) with hjwdef
  have hj0 : ∑ i, jw i = 0 := by rw [hjwdef, sum_jacobian hout u v, hu, hv]; ring
  have hjS : ∑ i, g i * jw i = S := by
    rw [← hS, ← hgeq]
    exact sum_mul_balance_jacobian hout hu hv
  have hjP : ∑ i, g i ^ 2 * jw i = P := by
    rw [← hP, ← hgeq]
    exact sum_sq_mul_balance_jacobian hout hu hv
  have hRpos : 0 < R := by
    rw [← hR]
    have h1 : 0 < ∑ i, Fintype.balance α i ^ 2 := sum_sq_balance_pos hα (by norm_num)
    have h2 : (0 : ℝ) ≤ ∑ i, Fintype.balance β i ^ 2 := by positivity
    linarith
  clear_value jw
  clear hgeq hjwdef hw hu' hv' hu hv hout hα
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 3 → ℝ, ∀ i, Q i =
      3 * R * g i ^ 2 + -(3 * T) * g i + -(R ^ 2) := ⟨_, fun _ ↦ rfl⟩
  have hQ0 : ∑ i, Q i = 0 := by
    simp only [hQ, sum_quadratic_three, hgR, hg0]
    ring
  have hgQ : ∑ i, g i * Q i = 0 := by
    have h : ∑ i, Q i * g i = 0 := by
      simp only [hQ, sum_quadratic_mul, sum_sq_mul_self, sum_mul_self, hgR, hgT, hg0]
      ring
    rw [← h]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
  have hQj : ∑ i, Q i * jw i = 3 * R * P - 3 * T * S := by
    simp only [hQ, sum_quadratic_mul, hjP, hjS, hj0]
    ring
  have hjg : ∑ i, jw i * g i = S := by
    rw [← hjS]
    exact sum_congr rfl fun i _ ↦ mul_comm _ _
  have hNq : 2 * ∑ i, Q i ^ 2 = 3 * R ^ 4 - 18 * R * T ^ 2 := by
    simp only [hQ]
    rw [Fin.two_mul_sum_sq_quadratic_of_sum_eq_zero hg0, hgR, hgT]
    ring
  have hgram := Fin.gram_eq_of_sum_eq_zero (x := jw) (y := g) (z := Q) hj0 hg0 hQ0
  rw [hgR, hgQ, hQj, hjg] at hgram
  refine mul_left_cancel₀ (a := 3 * R) (by positivity) ?_
  linear_combination 2 * hgram + (S ^ 2 - R * ∑ i, jw i ^ 2) * hNq
/-! ### The conjecture -/

/-- `c` is a *stability constant* in degree `n`: the inequality of paper Conjecture 8.1 holds
with that constant, for all simple `α`, `β` and all separately centered velocities `w = u ⊕ v`.
The left-hand side is `defect α β u v`, which on `𝒱` is exactly `‖w‖² - ‖Jw‖²`, since
`ū = v̄ = 0`. -/
def IsStabilityConstant (n : ℕ) (c : ℝ) : Prop :=
  ∀ α β : Fin n → ℝ, Function.Injective α → Function.Injective β →
    ∀ u v : Fin n → ℝ, (u, v) ∈ separatelyCentered n →
      c * (4 * variance α * variance β / (variance α + variance β) ^ 2) *
        sqDistSplitLocus α β (u, v) ≤ defect α β u v

/-- Paper Conjecture 8.1, Milestone `ms:conj81`: in degree `n` there is a constant `cₙ > 0`,
independent of the input root gaps, with

  `‖w‖² - ‖Jw‖² ≥ cₙ · 4 V_p V_q / (V_p + V_q)² · dist(w, L_{α,β})²`.

The definition carries no hypothesis on `n`. The paper states the conjecture for `n ≥ 3`, which
is where it is open; the statement makes sense in every degree, and in degree at most one it is
degenerate, since there `𝒱` is `{0}` and both sides vanish. -/
def StabilityConjecture (n : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ IsStabilityConstant n c

/-! ### Degree three: the conjecture -/

/-- The arithmetic of paper eq. (102), with the geometry stripped away.

`A` and `B` are the squared norms of the two centered inputs, so `R = A + B` is the squared norm
of the centered output; `T` is the common sum of cubes, `W` the squared input speed, `Z` the
squared output speed, `S` the radial pairing `⟨w, α° ⊕ β°⟩` and `P` its companion against the
coordinatewise squares. The geometry supplies three things: the closed formula `hZ` for `Z`
(`sum_sq_jacobian_three`), the positivity `hM` of its denominator
(`six_mul_sq_lt_cube_three`), and Cauchy--Schwarz `hcs` on the complement of the radial line.
What is left is arithmetic, and it turns on two polynomial identities: writing `M = R³ - 6T²`
and `Ms = R(A²+B²) - 6T²`, one has `M - Ms = 2ABR` and `M ≤ R³`. -/
private theorem defect_ge_of_sum_sq_jacobian {A B T W S P Z : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hM : 6 * T ^ 2 < (A + B) ^ 3)
    (hZ : (A + B) * ((A + B) ^ 3 - 6 * T ^ 2) * Z =
      6 * ((A + B) * P - T * S) ^ 2 + S ^ 2 * ((A + B) ^ 3 - 6 * T ^ 2))
    (hcs : 6 * ((A + B) * P - T * S) ^ 2 ≤
      ((A + B) * W - S ^ 2) * ((A + B) * (A ^ 2 + B ^ 2) - 6 * T ^ 2))
    (hD : 0 ≤ (A + B) * W - S ^ 2) :
    2 * A * B / (A + B) ^ 2 * (W - S ^ 2 / (A + B)) ≤ W - Z := by
  have hR : 0 < A + B := by linarith
  have hMpos : 0 < (A + B) ^ 3 - 6 * T ^ 2 := by linarith
  have h1 : (A + B) * (((A + B) ^ 3 - 6 * T ^ 2) * (W - Z)) =
      ((A + B) ^ 3 - 6 * T ^ 2) * ((A + B) * W - S ^ 2) -
        6 * ((A + B) * P - T * S) ^ 2 := by linear_combination -hZ
  have h2 : 2 * (A * B) * ((A + B) * W - S ^ 2) ≤ ((A + B) ^ 3 - 6 * T ^ 2) * (W - Z) := by
    refine le_of_mul_le_mul_left ?_ hR
    rw [h1]
    linarith [hcs]
  have hWZ : 0 ≤ W - Z := by
    have hnn : 0 ≤ 2 * (A * B) * ((A + B) * W - S ^ 2) := mul_nonneg (by positivity) hD
    nlinarith [h2, hMpos]
  have h3 : 2 * (A * B) * ((A + B) * W - S ^ 2) ≤ (A + B) ^ 3 * (W - Z) := by
    nlinarith [h2, hWZ, sq_nonneg T]
  have hgoal : 2 * A * B / (A + B) ^ 2 * (W - S ^ 2 / (A + B)) =
      2 * (A * B) * ((A + B) * W - S ^ 2) / (A + B) ^ 3 := by
    field_simp
  rw [hgoal, div_le_iff₀ (by positivity)]
  nlinarith [h3]

/-- Paper eq. (102), Milestone `ms:conj81`: `1/2` is a stability constant in degree three.

The paper's proof. Write `a = α°`, `b = β°`, `R = ‖a‖² + ‖b‖²` and `T = ∑aᵢ³ + ∑bᵢ³`. The
squared output speed is `sum_sq_jacobian_three`; what is left is the *input* side, where the
component of the coordinatewise square vector orthogonal to `1` and to the radial direction is
`(Qa, Qb) = (3Ra² - 3Ta - R‖a‖², 3Rb² - 3Tb - R‖b‖²)`. It is orthogonal to `a ⊕ b`, so
Cauchy--Schwarz applied to `w - c(a ⊕ b)` at `c = S/R` bounds `⟨w, Qa ⊕ Qb⟩²`, and
`‖Qa ⊕ Qb‖²` is `3R(R(‖a‖⁴ + ‖b‖⁴) - 6T²)/2` by the same quadratic-sum identity. -/
theorem isStabilityConstant_three : IsStabilityConstant 3 (1 / 2) := by
  intro α β hα hβ u v hw
  obtain ⟨hu', hv'⟩ := mem_separatelyCentered.1 hw
  have hu : ∑ i, u i = 0 := hu'
  have hv : ∑ i, v i = 0 := hv'
  -- two more rearrangements, for the velocity shifted along the radial direction
  have hmul : ∀ (F ρ ω : Fin 3 → ℝ) (c : ℝ),
      ∑ i, F i * (ω i - c * ρ i) = ∑ i, F i * ω i - c * ∑ i, F i * ρ i := by
    intro F ρ ω c
    simp only [mul_sub, sum_sub_distrib, ← mul_sum, mul_left_comm]
  have hsqsub : ∀ (ρ ω : Fin 3 → ℝ) (c : ℝ), ∑ i, (ω i - c * ρ i) ^ 2 =
      ∑ i, ω i ^ 2 - 2 * c * ∑ i, ρ i * ω i + c ^ 2 * ∑ i, ρ i ^ 2 := by
    intro ρ ω c
    have hpt : ∀ i, (ω i - c * ρ i) ^ 2 =
        ω i ^ 2 - 2 * c * (ρ i * ω i) + c ^ 2 * ρ i ^ 2 := fun i ↦ by ring
    simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  -- the data, as opaque atoms
  set a := Fintype.balance α with hadef
  set b := Fintype.balance β with hbdef
  set A := ∑ i, a i ^ 2 with hAdef
  set B := ∑ i, b i ^ 2 with hBdef
  set Ta := ∑ i, a i ^ 3 with hTadef
  set Tb := ∑ i, b i ^ 3 with hTbdef
  set Sa := ∑ i, a i * u i with hSadef
  set Sb := ∑ i, b i * v i with hSbdef
  set Pa := ∑ i, a i ^ 2 * u i with hPadef
  set Pb := ∑ i, b i ^ 2 * v i with hPbdef
  set Wa := ∑ i, u i ^ 2 with hWadef
  set Wb := ∑ i, v i ^ 2 with hWbdef
  -- everything that needs to see through the abbreviations, done once
  have ha0 : ∑ i, a i = 0 := Fintype.sum_balance α
  have hb0 : ∑ i, b i = 0 := Fintype.sum_balance β
  have hApos : 0 < A := sum_sq_balance_pos hα (by norm_num)
  have hBpos : 0 < B := sum_sq_balance_pos hβ (by norm_num)
  have hRpos : 0 < A + B := by linarith
  have hCS : (Sa + Sb) ^ 2 ≤ (A + B) * (Wa + Wb) :=
    Finset.sum_mul_add_sum_mul_sq_le univ univ a u b v
  have hM : 6 * (Ta + Tb) ^ 2 < (A + B) ^ 3 :=
    six_mul_sq_lt_cube_three hα (R := A + B) (T := Ta + Tb) rfl rfl
  have hZ := sum_sq_jacobian_three hα hw (R := A + B) (T := Ta + Tb) (S := Sa + Sb)
    (P := Pa + Pb) rfl rfl rfl rfl
  have hEu : (𝔼 i, u i) = 0 := by rw [Fintype.expect_eq_sum_div_card, hu, zero_div]
  have hdefect : defect α β u v = Wa + Wb - ∑ i, jacobian α β (u, v) i ^ 2 := by
    rw [hWadef, hWbdef, defect, hEu]
    ring
  have hsqd : sqDistSplitLocus α β (u, v) = Wa + Wb - (Sa + Sb) ^ 2 / (A + B) :=
    sqDistSplitLocus_eq hw
  have hfac : (1 : ℝ) / 2 * (4 * variance α * variance β / (variance α + variance β) ^ 2) =
      2 * A * B / (A + B) ^ 2 := by
    have hvA : A = 3 * variance α := by
      have h := sum_sq_balance (n := 3) α
      push_cast at h
      exact h
    have hvB : B = 3 * variance β := by
      have h := sum_sq_balance (n := 3) β
      push_cast at h
      exact h
    rw [hvA, hvB] at hRpos ⊢
    field_simp
    ring
  rw [hdefect, hsqd, hfac]
  clear_value a b A B Ta Tb Sa Sb Pa Pb Wa Wb
  clear hdefect hsqd hfac hw hu' hv' hα hβ hadef hbdef hEu
  -- the projected square vector of the input side
  obtain ⟨Qa, hQa⟩ : ∃ Qa : Fin 3 → ℝ, ∀ i, Qa i =
      3 * (A + B) * a i ^ 2 + -(3 * (Ta + Tb)) * a i + -((A + B) * A) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Qb, hQb⟩ : ∃ Qb : Fin 3 → ℝ, ∀ i, Qb i =
      3 * (A + B) * b i ^ 2 + -(3 * (Ta + Tb)) * b i + -((A + B) * B) := ⟨_, fun _ ↦ rfl⟩
  have hQau : ∑ i, Qa i * u i + ∑ i, Qb i * v i =
      3 * (A + B) * (Pa + Pb) - 3 * (Ta + Tb) * (Sa + Sb) := by
    simp only [hQa, hQb, sum_quadratic_mul, ← hPadef, ← hPbdef, ← hSadef, ← hSbdef, hu, hv]
    ring
  have hQaa : ∑ i, Qa i * a i + ∑ i, Qb i * b i = 0 := by
    simp only [hQa, hQb, sum_quadratic_mul, sum_sq_mul_self, sum_mul_self, ← hAdef, ← hBdef,
      ← hTadef, ← hTbdef, ha0, hb0]
    ring
  have hNs : 2 * (∑ i, Qa i ^ 2 + ∑ i, Qb i ^ 2) =
      3 * (A + B) * ((A + B) * (A ^ 2 + B ^ 2) - 6 * (Ta + Tb) ^ 2) := by
    have hNsa : 2 * ∑ i, Qa i ^ 2 =
        3 * (A + B) ^ 2 * A ^ 2 - 36 * (A + B) * (Ta + Tb) * Ta + 18 * (Ta + Tb) ^ 2 * A := by
      simp only [hQa]
      rw [Fin.two_mul_sum_sq_quadratic_of_sum_eq_zero ha0, ← hAdef, ← hTadef]
      ring
    have hNsb : 2 * ∑ i, Qb i ^ 2 =
        3 * (A + B) ^ 2 * B ^ 2 - 36 * (A + B) * (Ta + Tb) * Tb + 18 * (Ta + Tb) ^ 2 * B := by
      simp only [hQb]
      rw [Fin.two_mul_sum_sq_quadratic_of_sum_eq_zero hb0, ← hBdef, ← hTbdef]
      ring
    linarith [hNsa, hNsb]
  have hD : 0 ≤ (A + B) * (Wa + Wb) - (Sa + Sb) ^ 2 := by linarith [hCS]
  -- Cauchy--Schwarz on the orthogonal complement of the radial line
  have hcs : 6 * ((A + B) * (Pa + Pb) - (Ta + Tb) * (Sa + Sb)) ^ 2 ≤
      ((A + B) * (Wa + Wb) - (Sa + Sb) ^ 2) *
        ((A + B) * (A ^ 2 + B ^ 2) - 6 * (Ta + Tb) ^ 2) := by
    have hraw := Finset.sum_mul_add_sum_mul_sq_le univ univ Qa
      (fun i ↦ u i - (Sa + Sb) / (A + B) * a i) Qb (fun i ↦ v i - (Sa + Sb) / (A + B) * b i)
    rw [hmul, hmul, hsqsub, hsqsub, ← hWadef, ← hWbdef, ← hSadef, ← hSbdef, ← hAdef, ← hBdef]
      at hraw
    have hL : ∑ i, Qa i * u i - (Sa + Sb) / (A + B) * ∑ i, Qa i * a i +
        (∑ i, Qb i * v i - (Sa + Sb) / (A + B) * ∑ i, Qb i * b i) =
        3 * (A + B) * (Pa + Pb) - 3 * (Ta + Tb) * (Sa + Sb) := by
      linear_combination hQau - (Sa + Sb) / (A + B) * hQaa
    have hRq : Wa - 2 * ((Sa + Sb) / (A + B)) * Sa + ((Sa + Sb) / (A + B)) ^ 2 * A +
        (Wb - 2 * ((Sa + Sb) / (A + B)) * Sb + ((Sa + Sb) / (A + B)) ^ 2 * B) =
        ((A + B) * (Wa + Wb) - (Sa + Sb) ^ 2) / (A + B) := by
      field_simp
      ring
    rw [hL, hRq] at hraw
    have h1 := mul_le_mul_of_nonneg_left hraw hRpos.le
    have h2 : (A + B) * ((∑ i, Qa i ^ 2 + ∑ i, Qb i ^ 2) *
        (((A + B) * (Wa + Wb) - (Sa + Sb) ^ 2) / (A + B))) =
        (∑ i, Qa i ^ 2 + ∑ i, Qb i ^ 2) * ((A + B) * (Wa + Wb) - (Sa + Sb) ^ 2) := by
      field_simp
    rw [h2] at h1
    have key : 3 * (A + B) * (((A + B) * (Wa + Wb) - (Sa + Sb) ^ 2) *
          ((A + B) * (A ^ 2 + B ^ 2) - 6 * (Ta + Tb) ^ 2) -
          6 * ((A + B) * (Pa + Pb) - (Ta + Tb) * (Sa + Sb)) ^ 2) =
        2 * ((∑ i, Qa i ^ 2 + ∑ i, Qb i ^ 2) * ((A + B) * (Wa + Wb) - (Sa + Sb) ^ 2) -
          (A + B) * (3 * (A + B) * (Pa + Pb) - 3 * (Ta + Tb) * (Sa + Sb)) ^ 2) := by
      linear_combination (-((A + B) * (Wa + Wb) - (Sa + Sb) ^ 2)) * hNs
    refine le_of_sub_nonneg (le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 3 * (A + B)))
    rw [mul_zero, key]
    linarith [h1]
  exact defect_ge_of_sum_sq_jacobian hApos hBpos hM hZ hcs hD

/-- Paper eq. (102), Milestone `ms:conj81`: the stability conjecture holds in degree three.

It is **unconditional**: the Helton--Vinnikov assumption is not used, only Walsh's theorem and
Fujie's (through `rootMap` and `jacobian`) and the moment identities. -/
theorem stabilityConjecture_three : StabilityConjecture 3 :=
  ⟨1 / 2, by norm_num, isStabilityConstant_three⟩

/-! ### The constant `1/2` is optimal -/

/-- Paper Section 8: the constant of `isStabilityConstant_three` cannot be improved.

The paper's example is `α = β = (-1, 0, 1)` and `u = v = (1, -2, 1)`, for which `R = 4`,
`T = 0`, `S = 0` and `P = 4`; the closed formula `sum_sq_jacobian_three` then reads
`4 · 64 · ‖Jw‖² = 6 · 16²`, so `‖Jw‖² = 6` against `‖w‖² = 12`. The velocity is orthogonal to
the radial direction, so its squared distance to the split locus is the whole of `‖w‖²`, and
the two inputs have the same variance, so the variance factor is `1`: the inequality of
`IsStabilityConstant` reads `12 c ≤ 6`. -/
theorem le_half_of_isStabilityConstant_three {c : ℝ} (h : IsStabilityConstant 3 c) :
    c ≤ 1 / 2 := by
  -- `simp` and `norm_num` do not evaluate index `2` of a vector literal
  have hα2 : (![(-1 : ℝ), 0, 1]) 2 = 1 := rfl
  have hu2 : (![(1 : ℝ), -2, 1]) 2 = 1 := rfl
  have hinj : Function.Injective (![(-1 : ℝ), 0, 1]) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij
  have hbal : Fintype.balance (![(-1 : ℝ), 0, 1]) = ![(-1 : ℝ), 0, 1] := by
    funext i
    rw [Fintype.balance_apply, Fintype.expect_eq_sum_div_card]
    norm_num [Fin.sum_univ_three, hα2]
  have hw : ((![1, -2, 1] : Fin 3 → ℝ), (![1, -2, 1] : Fin 3 → ℝ)) ∈ separatelyCentered 3 := by
    refine mem_separatelyCentered.2 ⟨?_, ?_⟩ <;> norm_num [Fin.sum_univ_three, hu2]
  -- the four moments of the example
  have hR : ∑ i, Fintype.balance (![(-1 : ℝ), 0, 1]) i ^ 2 +
      ∑ i, Fintype.balance (![(-1 : ℝ), 0, 1]) i ^ 2 = 4 := by
    rw [hbal]
    norm_num [Fin.sum_univ_three, hα2]
  have hT : ∑ i, Fintype.balance (![(-1 : ℝ), 0, 1]) i ^ 3 +
      ∑ i, Fintype.balance (![(-1 : ℝ), 0, 1]) i ^ 3 = 0 := by
    rw [hbal]
    norm_num [Fin.sum_univ_three, hα2]
  have hS : ∑ i, Fintype.balance (![(-1 : ℝ), 0, 1]) i * (![1, -2, 1] : Fin 3 → ℝ) i +
      ∑ i, Fintype.balance (![(-1 : ℝ), 0, 1]) i * (![1, -2, 1] : Fin 3 → ℝ) i = 0 := by
    rw [hbal]
    norm_num [Fin.sum_univ_three, hα2, hu2]
  have hP : ∑ i, Fintype.balance (![(-1 : ℝ), 0, 1]) i ^ 2 * (![1, -2, 1] : Fin 3 → ℝ) i +
      ∑ i, Fintype.balance (![(-1 : ℝ), 0, 1]) i ^ 2 * (![1, -2, 1] : Fin 3 → ℝ) i = 4 := by
    rw [hbal]
    norm_num [Fin.sum_univ_three, hα2, hu2]
  have hvar : variance (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 2 / 3 := by
    rw [variance, hbal]
    norm_num [Fintype.expect_eq_sum_div_card, Fin.sum_univ_three, hα2]
  -- the squared output speed, from the closed formula
  have hZ := sum_sq_jacobian_three (α := ![(-1 : ℝ), 0, 1]) (β := ![(-1 : ℝ), 0, 1]) hinj hw
    (R := 4) (T := 0) (S := 0) (P := 4) hR hT hS hP
  have hZ6 : ∑ i, jacobian (![(-1 : ℝ), 0, 1]) (![(-1 : ℝ), 0, 1])
      ((![1, -2, 1] : Fin 3 → ℝ), (![1, -2, 1] : Fin 3 → ℝ)) i ^ 2 = 6 := by
    norm_num at hZ
    linarith
  have hdef : defect (![(-1 : ℝ), 0, 1]) (![(-1 : ℝ), 0, 1]) ![1, -2, 1] ![1, -2, 1] = 6 := by
    rw [defect, hZ6]
    norm_num [Fin.sum_univ_three, Fintype.expect_eq_sum_div_card, hu2]
  have hsq : sqDistSplitLocus (![(-1 : ℝ), 0, 1]) (![(-1 : ℝ), 0, 1])
      ((![1, -2, 1] : Fin 3 → ℝ), (![1, -2, 1] : Fin 3 → ℝ)) = 12 := by
    rw [sqDistSplitLocus_eq hw, hbal]
    norm_num [Fin.sum_univ_three, hα2, hu2]
  have hle := h (![(-1 : ℝ), 0, 1]) (![(-1 : ℝ), 0, 1]) hinj hinj ![1, -2, 1] ![1, -2, 1] hw
  rw [hdef, hsq, hvar] at hle
  norm_num at hle
  linarith

/-- Paper Section 8: `1/2` is the *optimal* constant of paper Conjecture 8.1 in degree three —
it is a stability constant (`isStabilityConstant_three`) and it is the largest one
(`le_half_of_isStabilityConstant_three`). -/
theorem isGreatest_isStabilityConstant_three :
    IsGreatest {c : ℝ | IsStabilityConstant 3 c} (1 / 2) :=
  ⟨isStabilityConstant_three, fun _ hc ↦ le_half_of_isStabilityConstant_three hc⟩

end FiniteFree
