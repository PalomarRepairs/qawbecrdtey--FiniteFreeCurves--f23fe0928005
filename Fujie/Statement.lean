module

public import Fujie.Derivative
public import FiniteFreeCurves.Polynomial.RealRooted
public import FiniteFreeCurves.Convolution.Def
public import ToMathlib.Algebra.Polynomial.RingDivision

@[expose] public section

/-!
# Fujie's atom theorem, part (ii)

The single statement of the Fujie subproject (book, chapter on Fujie's atom theorem, §"The
interface"): every root of `p ⊞[n] q` of multiplicity `≥ 2` is an atom `a + b`, with `a`, `b`
roots of `p`, `q` whose multiplicities add up to `n` plus the multiplicity of `a + b`. It is
stated once, here, in the namespace `FiniteFree` and in the main library's vocabulary; the
consumers in `FiniteFreeCurves/` refer to this declaration and to nothing else in `Fujie/`.

The proof (`Fujie.exists_atom`) is by induction on `n`: a root of multiplicity `≥ 3` is handled
by differentiating (`Fujie/Derivative.lean`), a root of multiplicity exactly `2` by the descent
of `Fujie/DoubleRoot.lean`, which follows `Fuj26` (K. Fujie, *Regularity and convergence
properties of finite free convolutions*, arXiv 2505.15575, Appendix A) with Laguerre's
inequality in place of the continuity of roots. The lower bound "`≥ n + multiplicity`" that the
induction produces is turned into the equality of the statement by part (i)
(`FiniteFree.rootMultiplicity_conv_add`, `Convolution/Multiplicity.lean`).

No hypothesis `Monic` is needed (the book's planned statement carried one): only the degrees
enter, as in Walsh's theorem.
-/

open Polynomial FiniteFree

namespace Fujie

/-- The inductive form of Fujie's theorem: a root of multiplicity `r ≥ 2` of `p ⊞[n] q` is a
sum `a + b` of roots whose multiplicities add up to at least `n + r`. -/
theorem exists_atom : ∀ (n : ℕ) (p q : ℝ[X]), RealRooted p → RealRooted q →
    p.natDegree = n → q.natDegree = n → ∀ c : ℝ, 2 ≤ (p ⊞[n] q).rootMultiplicity c →
    ∃ a b, a + b = c ∧
      n + (p ⊞[n] q).rootMultiplicity c ≤ p.rootMultiplicity a + q.rootMultiplicity b := by
  intro n
  induction n with
  | zero =>
    intro p q _ _ _ _ c h2
    have := (rootMultiplicity_le_natDegree (ne_zero_of_two_le_rootMultiplicity h2) c).trans
      (natDegree_conv_le p q)
    lia
  | succ n ih =>
    intro p q hp hq hpn hqn c h2
    by_cases h3 : 3 ≤ (p ⊞[n + 1] q).rootMultiplicity c
    · exact exists_atom_of_three_le ih hp hq hpn hqn h3
    · have H3 : ∀ p' : ℝ[X], RealRooted p' → p'.natDegree = n + 1 →
          3 ≤ (p' ⊞[n + 1] q).rootMultiplicity c → ∃ a b, a + b = c ∧
            n + 1 + 2 ≤ p'.rootMultiplicity a + q.rootMultiplicity b := by
        intro p' hp' hpn' h3'
        obtain ⟨a, b, hab, hle⟩ := exists_atom_of_three_le ih hp' hq hpn' hqn h3'
        exact ⟨a, b, hab, by lia⟩
      obtain ⟨a, b, hab, hle⟩ :=
        exists_atom_of_two_le_of_three hq hqn c H3 _ p hp hpn rfl h2
      exact ⟨a, b, hab, by lia⟩

end Fujie

namespace FiniteFree

/-- Fujie's atom theorem, part (ii): every repeated root of `p ⊞[n] q` is an atom `a + b`,
where `a`, `b` are roots of `p`, `q` whose multiplicities `m`, `k` satisfy
`m + k = n + (multiplicity of a + b)`. Stated once, here; every consumer refers to this
declaration. -/
theorem exists_atom_of_two_le_rootMultiplicity_conv {n : ℕ} {p q : ℝ[X]} (hp : RealRooted p)
    (hq : RealRooted q) (hpn : p.natDegree = n) (hqn : q.natDegree = n) {c : ℝ}
    (hc : 2 ≤ (p ⊞[n] q).rootMultiplicity c) :
    ∃ a b, a + b = c ∧ p.IsRoot a ∧ q.IsRoot b ∧
      p.rootMultiplicity a + q.rootMultiplicity b = n + (p ⊞[n] q).rootMultiplicity c := by
  obtain ⟨a, b, hab, hle⟩ := Fujie.exists_atom n p q hp hq hpn hqn c hc
  have hp0 : p ≠ 0 := Fujie.left_ne_zero_of_two_le_rootMultiplicity_conv hc
  have hq0 : q ≠ 0 := Fujie.right_ne_zero_of_two_le_rootMultiplicity_conv hc
  have hi := rootMultiplicity_conv_add hp0 hq0 hpn.le hqn.le (a := a) (b := b) (by lia)
  rw [hab] at hi
  have ha : p.rootMultiplicity a ≤ n := hpn ▸ rootMultiplicity_le_natDegree hp0 a
  have hb : q.rootMultiplicity b ≤ n := hqn ▸ rootMultiplicity_le_natDegree hq0 b
  exact ⟨a, b, hab, (rootMultiplicity_pos hp0).1 (by lia), (rootMultiplicity_pos hq0).1 (by lia),
    by lia⟩

end FiniteFree
