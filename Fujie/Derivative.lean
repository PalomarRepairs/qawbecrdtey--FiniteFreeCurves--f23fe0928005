module

public import FiniteFreeCurves.Polynomial.Rolle
public import Fujie.DoubleRoot
public import ToMathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# The derivative step: multiplicity `≥ 3` reduces to degree `n - 1`

Book, chapter on Fujie's theorem, §"Induction through the derivative". If `c` is a root of
`p ⊞[n+1] q` of multiplicity `r ≥ 3`, it is a root of multiplicity `r - 1 ≥ 2` of its
derivative, which by the derivative formula (`FiniteFree.derivative_conv`) is
`∂p ⊞[n] ∂q` up to the factor `n + 1`. The induction hypothesis in degree `n` gives roots `a`
of `∂p` and `b` of `∂q` with `a + b = c` and multiplicities adding up to at least
`n + (r - 1)`; each is then `≥ 2`, so by Rolle's refinement for real-rooted polynomials
(`FiniteFree.RealRooted.rootMultiplicity_iterate_derivative`) `a` and `b` are roots of `p` and
`q` of one higher multiplicity, and the total is at least `(n + 1) + r`.
-/

open Polynomial FiniteFree

namespace Fujie

/-- The derivative step. `IH` is the atom statement in degree `n`. -/
theorem exists_atom_of_three_le {n : ℕ}
    (IH : ∀ p q : ℝ[X], RealRooted p → RealRooted q → p.natDegree = n → q.natDegree = n →
      ∀ c : ℝ, 2 ≤ (p ⊞[n] q).rootMultiplicity c → ∃ a b, a + b = c ∧
        n + (p ⊞[n] q).rootMultiplicity c ≤ p.rootMultiplicity a + q.rootMultiplicity b)
    {p q : ℝ[X]} (hp : RealRooted p) (hq : RealRooted q) (hpn : p.natDegree = n + 1)
    (hqn : q.natDegree = n + 1) {c : ℝ} (h3 : 3 ≤ (p ⊞[n + 1] q).rootMultiplicity c) :
    ∃ a b, a + b = c ∧ (n + 1) + (p ⊞[n + 1] q).rootMultiplicity c ≤
      p.rootMultiplicity a + q.rootMultiplicity b := by
  set f := p ⊞[n + 1] q with hf
  set r := f.rootMultiplicity c with hr
  have hf0 : f ≠ 0 := ne_zero_of_two_le_rootMultiplicity (c := c) (by lia)
  have hroot : f.IsRoot c := (rootMultiplicity_pos hf0).1 (by lia)
  have hr' : f.derivative.rootMultiplicity c = r - 1 := derivative_rootMultiplicity_of_root hroot
  have hf'0 : f.derivative ≠ 0 := ne_zero_of_two_le_rootMultiplicity (c := c) (by lia)
  -- the derivative formula
  have hconv : (p.derivative ⊞[n] q.derivative).rootMultiplicity c = r - 1 := by
    rw [derivative_conv hpn.le, smul_eq_C_mul, rootMultiplicity_mul, rootMultiplicity_C,
      zero_add, hr']
    exact mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast n.succ_ne_zero)) hf'0
  have hrn : r ≤ n + 1 := (rootMultiplicity_le_natDegree hf0 c).trans (natDegree_conv_le p q)
  have hpn' : p.derivative.natDegree = n := by rw [natDegree_derivative, hpn]; rfl
  have hqn' : q.derivative.natDegree = n := by rw [natDegree_derivative, hqn]; rfl
  have hp'0 : p.derivative ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by lia)
  have hq'0 : q.derivative ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by lia)
  obtain ⟨a, b, hab, hle⟩ := IH _ _ hp.derivative hq.derivative hpn' hqn' c (by lia)
  rw [hconv] at hle
  have ha1 : p.derivative.rootMultiplicity a ≤ n := hpn' ▸ rootMultiplicity_le_natDegree hp'0 a
  have hb1 : q.derivative.rootMultiplicity b ≤ n := hqn' ▸ rootMultiplicity_le_natDegree hq'0 b
  have ha := hp.rootMultiplicity_iterate_derivative 1 (t := a) (by rw [Function.iterate_one]; lia)
  have hb := hq.rootMultiplicity_iterate_derivative 1 (t := b) (by rw [Function.iterate_one]; lia)
  rw [Function.iterate_one] at ha hb
  exact ⟨a, b, hab, by lia⟩

end Fujie
