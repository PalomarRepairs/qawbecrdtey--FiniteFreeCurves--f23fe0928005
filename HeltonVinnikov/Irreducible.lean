module

public import HeltonVinnikov.Bivariate
public import ToMathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

/-!
# Reduction of Hanselka's theorem to an irreducible factor

Book: the chapter on the Helton–Vinnikov theorem, milestone "Reduction to an irreducible
factor" (`ms:hv-irreducible`), Hanselka's step (a).

Hanselka proves his Theorem 1 (`HeltonVinnikov/Hanselka.lean`) for *irreducible* `f`, where
`L = ℝ(x)[t]/(f)` is a field and the trace form makes sense. This file removes the
irreducibility: a monic `f ∈ ℝ[x][t]` that is neither `1` nor irreducible is a product of two
monic polynomials of positive degree (Mathlib's `Polynomial.Monic.irreducible_iff_natDegree`),
and both are real-rooted families (`RealRootedFamily.of_mul_left/right`), so strong induction on
the degree reduces any *multiplicative* statement about monic real rooted families to its
irreducible case. That is `reduction_to_irreducible`, stated for a property `P n f` rather than
for matrices, because the Hermitian chain (`HeltonVinnikov/HermitianMain.lean`) reduces the same
way with the same proof; `hanselka_of_irreducible` is its instance for symmetric matrices over
`ℝ[x]`, where multiplicativity is a block sum (`Matrix.exists_isSymm_charpoly_eq_mul`, in
`ToMathlib`).

The reduction is stated with the irreducible case as an explicit hypothesis,
`hanselka_of_irreducible`, so that it carries no `sorry` of its own; the later milestone
`ms:hv-main` supplies that case (`hanselka_irreducible`) and closes `hanselka`. The hypothesis
quantifies over `Irreducible f` in `ℝ[x][t]`; by Gauss's lemma (`ℝ[x]` is integrally closed)
this is the same as irreducibility over the fraction field `ℝ(x)`
(`Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`), which is the form the field
`L` needs, and `hanselka_of_irreducible_ratFunc` restates the reduction with that hypothesis for
the convenience of `ms:hv-main`.
-/

open Polynomial

namespace HeltonVinnikov

/-- **Reduction to the irreducible case** (Hanselka's step (a)): a statement `P n f` about monic
real rooted families of degree `n` that holds for `1`, multiplies, and holds for the irreducible
families holds for all of them. Strong induction on the degree: a reducible monic `f` is a
product of two monic factors of smaller degree (`Polynomial.Monic.irreducible_iff_natDegree`),
both real-rooted families. -/
theorem reduction_to_irreducible {P : ℕ → ℝ[X][X] → Prop} (hone : P 0 1)
    (hmul : ∀ {a b : ℕ} {g h : ℝ[X][X]}, P a g → P b h → P (a + b) (g * h))
    (H : ∀ {n : ℕ} {f : ℝ[X][X]}, f.Monic → f.natDegree = n → RealRootedFamily f →
      Irreducible f → P n f)
    {n : ℕ} {f : ℝ[X][X]} (hf : f.Monic) (hn : f.natDegree = n) (hr : RealRootedFamily f) :
    P n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hf1 : f = 1
    · subst hf1
      have : n = 0 := by rw [← hn, natDegree_one]
      subst this
      exact hone
    by_cases hirr : Irreducible f
    · exact H hf hn hr hirr
    -- reducible: a product of two monic factors of positive degree
    have hred := (not_and_or.1 ((hf.irreducible_iff_natDegree).not.1 hirr)).resolve_left
      (not_not.2 hf1)
    push Not at hred
    obtain ⟨g, h, hg, hh, rfl, hg0, hh0⟩ := hred
    rw [hg.natDegree_mul hh] at hn
    subst hn
    exact hmul (ih _ (by lia) hg rfl (hr.of_mul_left hh))
      (ih _ (by lia) hh rfl (hr.of_mul_right hg))

/-- **Reduction of Hanselka's theorem to the irreducible case**: if every monic irreducible
real-rooted family is the characteristic polynomial of a symmetric matrix over `ℝ[x]`, then so
is every monic real-rooted family. The block sum of representations of the two factors, which
`Matrix.exists_isSymm_charpoly_eq_mul` provides, is the multiplicativity that
`reduction_to_irreducible` asks for. -/
theorem hanselka_of_irreducible
    (H : ∀ {n : ℕ} {f : ℝ[X][X]}, f.Monic → f.natDegree = n → RealRootedFamily f →
      Irreducible f → ∃ M : Matrix (Fin n) (Fin n) ℝ[X], M.IsSymm ∧ M.charpoly = f)
    {n : ℕ} {f : ℝ[X][X]} (hf : f.Monic) (hn : f.natDegree = n) (hr : RealRootedFamily f) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ[X], M.IsSymm ∧ M.charpoly = f :=
  reduction_to_irreducible
    (P := fun n f ↦ ∃ M : Matrix (Fin n) (Fin n) ℝ[X], M.IsSymm ∧ M.charpoly = f)
    Matrix.exists_isSymm_charpoly_eq_one
    (fun hg hh ↦ Matrix.exists_isSymm_charpoly_eq_mul hg hh) H hf hn hr

/-- The reduction with the irreducible case stated over the fraction field `ℝ(x)`, which is
where Hanselka's proof takes place (`L = ℝ(x)[t]/(f)` must be a field): by Gauss's lemma, a
monic polynomial over the integrally closed domain `ℝ[x]` is irreducible iff its image in
`ℝ(x)[t]` is. -/
theorem hanselka_of_irreducible_ratFunc
    (H : ∀ {n : ℕ} {f : ℝ[X][X]}, f.Monic → f.natDegree = n → RealRootedFamily f →
      Irreducible (f.map (algebraMap ℝ[X] (RatFunc ℝ))) →
      ∃ M : Matrix (Fin n) (Fin n) ℝ[X], M.IsSymm ∧ M.charpoly = f)
    {n : ℕ} {f : ℝ[X][X]} (hf : f.Monic) (hn : f.natDegree = n) (hr : RealRootedFamily f) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ[X], M.IsSymm ∧ M.charpoly = f :=
  hanselka_of_irreducible (fun hf hn hr hirr ↦
    H hf hn hr ((hf.irreducible_iff_irreducible_map_fraction_map (K := RatFunc ℝ)).1 hirr))
    hf hn hr

end HeltonVinnikov
