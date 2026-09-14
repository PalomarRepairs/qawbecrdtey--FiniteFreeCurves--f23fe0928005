module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Laguerre's theorem for half-planes

The one-variable ingredient of the Grace–Walsh–Szegő induction (book, chapter on Walsh's
theorem, §"The Grace–Walsh–Szegő route"). Half-planes are written as

  `{z | c < (u * z).im}`,

open half-planes bounded by the line `{z | (u * z).im = c}`; `u = 1` gives the half-plane above
height `c`, `u = -1` the one below height `-c`. A polynomial `g` is *stable* for such a half-plane
(`HalfPlaneStable u c g`) when it is nonzero and has no root in it.

The *polar derivative* of `g` of formal degree `n` at the point `w` is

  `polar n w g = n • g - (X - w) g'`,

a polynomial of degree `≤ n - 1`. Laguerre's theorem (`HalfPlaneStable.polar`) says that if `g`
has degree `≤ n` and is stable for a half-plane `H`, and `w ∈ H`, then the polar derivative is
stable for `H` as well. The proof is the classical one through the logarithmic derivative: at a
zero `ζ ∈ H` of the polar derivative,

  `n / (ζ - w) = g'(ζ) / g(ζ) = ∑ᵢ 1 / (ζ - ρᵢ)`

summed over the roots `ρᵢ` of `g`. After rotating by `u`, each `1 / (ζ - ρᵢ)` lies in the closed
disk `{s | d |s|² + im s ≤ 0}` with `d = im (u ζ) - c > 0` (the image of the half-plane
`{v | d ≤ im v}` under inversion), which is convex, while `n / (ζ - w)` lies outside `n` times
that disk; this is `Walsh.natCast_ne_mul_sum_inv`.
-/

open Polynomial

namespace Walsh

/-! ### The disk inequality -/

/-- Sums of points of the disk `{s | d |s|² + im s ≤ 0}` stay in its dilates: for a multiset
`T` of `m` such points, `d |∑ T|² + m · im (∑ T) ≤ 0`. This is convexity of the disk, proved
by induction on the multiset. -/
theorem normSq_sum_add_card_mul_im_sum_le {d : ℝ} (hd : 0 < d) (T : Multiset ℂ)
    (hT : ∀ s ∈ T, d * Complex.normSq s + s.im ≤ 0) :
    d * Complex.normSq T.sum + T.card * T.sum.im ≤ 0 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons s T ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    have hs := hT s (Multiset.mem_cons_self s T)
    rw [Complex.normSq_apply, Complex.add_re, Complex.add_im] at *
    obtain h0 | hpos := T.card.eq_zero_or_pos
    · simpa [Multiset.card_eq_zero.1 h0] using hs
    · have hm : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hpos
      nlinarith [sq_nonneg ((T.card : ℝ) * s.re - T.sum.re),
        sq_nonneg ((T.card : ℝ) * s.im - T.sum.im),
        mul_nonneg hd.le (sq_nonneg ((T.card : ℝ) * s.re - T.sum.re)),
        mul_nonneg hd.le (sq_nonneg ((T.card : ℝ) * s.im - T.sum.im)),
        mul_le_mul_of_nonneg_left hs
          (by positivity : (0 : ℝ) ≤ (T.card : ℝ) * ((T.card : ℝ) + 1)),
        mul_le_mul_of_nonneg_left (ih (hT · <| Multiset.mem_cons_of_mem ·))
          (by linarith : (0 : ℝ) ≤ (T.card : ℝ) + 1)]

open Complex in
/-- The core inequality behind Laguerre's theorem, in the rotated coordinates: if the `vᵢ` all
have `im (u vᵢ) ≥ d > 0` (there are at most `n ≥ 1` of them) and `im (u t) < d`, then
`t · ∑ᵢ vᵢ⁻¹ ≠ n`. -/
theorem natCast_ne_mul_sum_inv {u : ℂ} {d : ℝ} (hd : 0 < d) {S : Multiset ℂ}
    (hS : ∀ v ∈ S, d ≤ (u * v).im) {t : ℂ} (ht : (u * t).im < d) {n : ℕ} (hn : 1 ≤ n)
    (hcard : S.card ≤ n) : (n : ℂ) ≠ t * (S.map (·⁻¹)).sum := by
  intro heq
  by_cases hu : u = 0
  · subst hu
    have hS0 : S = 0 := by
      refine S.empty_or_exists_mem.elim id fun ⟨v, hv⟩ ↦ ?_
      have := zero_im ▸ zero_mul v ▸ hS v hv
      linarith
    subst hS0
    simp only [Multiset.map_zero, Multiset.sum_zero, mul_zero, Nat.cast_eq_zero] at heq
    lia
  -- rotate everything by `u`: `n = (u t) · ∑ (u vᵢ)⁻¹`
  have heq' : (n : ℂ) = (u * t) * ((S.map (u * ·)).map (·⁻¹)).sum := by
    simp_rw [heq, Multiset.map_map, Function.comp_def, mul_inv, Multiset.sum_map_mul_left,
      show u * t * (u⁻¹ * (S.map (·⁻¹)).sum) = (u * u⁻¹) * (t * (S.map (·⁻¹)).sum) by ring,
      mul_inv_cancel₀ hu, one_mul]
  set T := (S.map (u * ·)).map (·⁻¹) with hTdef
  set σ := T.sum
  set τ := u * t
  -- every point of `T` lies in the disk
  have hT : ∀ s ∈ T, d * normSq s + s.im ≤ 0 := by
    intro s hs
    obtain ⟨v', hv', rfl⟩ := Multiset.mem_map.mp (hTdef ▸ hs)
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hv'
    have hv := hS v hv
    have hne : u * v ≠ 0 := by
      intro h
      simp only [h, zero_im] at hv
      linarith
    have hpos : 0 < normSq (u * v) := normSq_pos.2 hne
    rw [normSq_inv, inv_im, div_eq_mul_inv, ← add_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (inv_nonneg.2 hpos.le)
  have key := normSq_sum_add_card_mul_im_sum_le hd T hT
  have hcardT : T.card = S.card := by simp [hTdef]
  rw [hcardT] at key
  -- `im Σ ≤ 0`, so the inequality persists with `n` in place of `card S`
  have him : σ.im ≤ 0 := by
    obtain h0 | hpos := S.card.eq_zero_or_pos
    · simp [σ, Multiset.card_eq_zero.mp (hcardT.trans h0)]
    · have : (0 : ℝ) < S.card := by exact_mod_cast hpos
      have : 0 ≤ d * normSq σ := mul_nonneg hd.le (normSq_nonneg _)
      nlinarith
  have key' : d * normSq σ + n * σ.im ≤ 0 := by
    have hmn : (S.card : ℝ) ≤ n := by exact_mod_cast hcard
    nlinarith
  -- but `n = τ Σ` forces `d |Σ|² + n im Σ > 0`
  have h1 := congrArg re heq'
  have h2 := congrArg im heq'
  simp only [natCast_re, natCast_im, mul_re, mul_im] at h1 h2
  have hτ : (u * t).im = τ.im := rfl
  rw [hτ] at ht
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : σ.im * normSq τ = -(n : ℝ) * τ.im := by
    rw [normSq_apply]
    linear_combination τ.im * h1 - τ.re * h2
  have e2 : normSq σ * normSq τ = (n : ℝ) ^ 2 := by
    rw [normSq_apply, normSq_apply]
    linear_combination (-((n : ℝ) + (τ.re * σ.re - τ.im * σ.im))) * h1 -
      (τ.re * σ.im + τ.im * σ.re) * h2
  have hτpos : 0 ≤ normSq τ := normSq_nonneg τ
  have h3 : d * (n : ℝ) ^ 2 + n * (-(n : ℝ) * τ.im) ≤ 0 := by
    have := mul_le_mul_of_nonneg_right key' hτpos
    rwa [zero_mul, add_mul, mul_assoc, e2, mul_assoc, e1] at this
  nlinarith [mul_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2) (sub_pos.2 ht)]

/-! ### Half-plane stability and the polar derivative -/

/-- `g` is nonzero and has no root in the open half-plane `{z | c < im (u z)}`. -/
structure HalfPlaneStable (u : ℂ) (c : ℝ) (g : ℂ[X]) : Prop where
  /-- A stable polynomial is nonzero. -/
  ne_zero : g ≠ 0
  /-- A stable polynomial does not vanish on the half-plane. -/
  eval_ne_zero : ∀ z : ℂ, c < (u * z).im → g.eval z ≠ 0

/-- The polar derivative of `g`, regarded as a polynomial of degree `≤ n`, at the point `w`:
`n g - (X - w) g'`. -/
noncomputable def polar {R : Type*} [CommRing R] (n : ℕ) (w : R) (g : R[X]) : R[X] :=
  (n : R) • g - (X - C w) * g.derivative

/-- The coefficients of the polar derivative. -/
theorem coeff_polar {R : Type*} [CommRing R] (n : ℕ) (w : R) (g : R[X]) (k : ℕ) :
    (polar n w g).coeff k = ((n : R) - k) * g.coeff k + w * ((k + 1) * g.coeff (k + 1)) := by
  have hX : (X * g.derivative).coeff k = k * g.coeff k := by
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  simp only [polar, coeff_sub, coeff_smul, sub_mul, coeff_C_mul, hX, coeff_derivative,
    smul_eq_mul]
  ring

/-- The polar derivative of a polynomial of degree `≤ n` has degree `≤ n - 1`. -/
theorem natDegree_polar_le {R : Type*} [CommRing R] {n : ℕ} {g : R[X]} (hg : g.natDegree ≤ n)
    (w : R) : (polar n w g).natDegree ≤ n - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  rw [coeff_polar, coeff_eq_zero_of_natDegree_lt (p := g) (n := k + 1) (by lia)]
  obtain rfl | _ := eq_or_ne k n
  · simp
  · simp [coeff_eq_zero_of_natDegree_lt (p := g) (n := k) (by lia)]

/-- Laguerre's theorem for half-planes: if `g` has degree `≤ n`, `n ≥ 1`, `g` is stable for the
half-plane `H = {z | c < im (u z)}`, and `w ∈ H`, then the polar derivative `polar n w g` is
stable for `H`. -/
theorem HalfPlaneStable.polar {u : ℂ} {c : ℝ} {g : ℂ[X]} (hg : HalfPlaneStable u c g) {n : ℕ}
    (hn : 1 ≤ n) (hdeg : g.natDegree ≤ n) {w : ℂ} (hw : c < (u * w).im) :
    HalfPlaneStable u c (Walsh.polar n w g) := by
  classical
  have key : ∀ ζ : ℂ, c < (u * ζ).im → (Walsh.polar n w g).eval ζ ≠ 0 := by
    intro ζ hζ h
    have hs : g.Splits := IsAlgClosed.splits g
    have hgζ : g.eval ζ ≠ 0 := hg.eval_ne_zero ζ hζ
    -- the roots of `g` lie outside the half-plane
    have hroots : ∀ ρ ∈ g.roots, (u * ρ).im ≤ c := fun ρ hρ ↦
      not_lt.1 fun hlt ↦ hg.eval_ne_zero ρ hlt ((mem_roots hg.ne_zero).1 hρ)
    have hζρ : ∀ ρ ∈ g.roots, ζ - ρ ≠ 0 := fun ρ hρ h0 ↦ by
      have := hroots ρ hρ
      rw [sub_eq_zero] at h0
      subst h0
      linarith
    -- the logarithmic derivative: `g'(ζ) = g(ζ) ∑ (ζ - ρ)⁻¹`
    have hlog : g.derivative.eval ζ = g.eval ζ * (g.roots.map fun ρ ↦ (ζ - ρ)⁻¹).sum := by
      rw [hs.eval_derivative, hs.eval_eq_prod_roots, mul_assoc]
      congr 1
      rw [← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun ρ hρ ↦ ?_)
      rw [← Multiset.prod_map_erase hρ, mul_comm (ζ - ρ), mul_assoc, mul_inv_cancel₀ (hζρ ρ hρ),
        mul_one]
    -- the zero of the polar derivative gives `n = (ζ - w) ∑ (ζ - ρ)⁻¹`
    have heq : (n : ℂ) = (ζ - w) * (g.roots.map fun ρ ↦ (ζ - ρ)⁻¹).sum := by
      rw [Walsh.polar, eval_sub, eval_smul, eval_mul, eval_sub, eval_X, eval_C, hlog,
        smul_eq_mul, sub_eq_zero] at h
      exact mul_left_cancel₀ hgζ (by linear_combination h)
    -- contradiction with the disk inequality, rotated by `u`
    refine natCast_ne_mul_sum_inv (u := u) (d := (u * ζ).im - c) (S := g.roots.map (ζ - ·))
      (by linarith) (fun _ h ↦ ?_) ?_ hn ?_ (by simpa using heq)
    · obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp h
      have := hroots ρ hρ
      rw [mul_sub, Complex.sub_im]
      linarith
    · rw [mul_sub, Complex.sub_im]
      linarith
    · rw [Multiset.card_map, ← hs.natDegree_eq_card_roots]
      exact hdeg
  exact ⟨fun h ↦ key w hw (by simp [h]), key⟩

end Walsh
