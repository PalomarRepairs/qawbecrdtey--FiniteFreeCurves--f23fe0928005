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
monic polynomials of positive degree (Mathlib's `Polynomial.Monic.irreducible_iff_natDegree`);
both are real-rooted families (`RealRootedFamily.of_mul_left/right`), and a block sum of
symmetric spectral representations of the factors is a symmetric spectral representation of
the product (`Matrix.exists_isSymm_charpoly_eq_mul`, in `ToMathlib`). Strong induction on the
degree therefore reduces the theorem to its irreducible case.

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

/-- **Reduction of Hanselka's theorem to the irreducible case** (Hanselka's step (a)): if every
monic irreducible real-rooted family is the characteristic polynomial of a symmetric matrix
over `ℝ[x]`, then so is every monic real-rooted family. Strong induction on the degree: a
reducible monic `f` is a product of two monic factors of smaller degree
(`Polynomial.Monic.irreducible_iff_natDegree`), both real-rooted families, and the block sum
of their representations represents `f`. -/
theorem hanselka_of_irreducible
    (H : ∀ {n : ℕ} {f : ℝ[X][X]}, f.Monic → f.natDegree = n → RealRootedFamily f →
      Irreducible f → ∃ M : Matrix (Fin n) (Fin n) ℝ[X], M.IsSymm ∧ M.charpoly = f)
    {n : ℕ} {f : ℝ[X][X]} (hf : f.Monic) (hn : f.natDegree = n) (hr : RealRootedFamily f) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ[X], M.IsSymm ∧ M.charpoly = f := by
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hf1 : f = 1
    · subst hf1
      have : n = 0 := by rw [← hn, natDegree_one]
      subst this
      exact Matrix.exists_isSymm_charpoly_eq_one
    by_cases hirr : Irreducible f
    · exact H hf hn hr hirr
    -- reducible: a product of two monic factors of positive degree
    have hred := (not_and_or.1 ((hf.irreducible_iff_natDegree).not.1 hirr)).resolve_left
      (not_not.2 hf1)
    push Not at hred
    obtain ⟨g, h, hg, hh, rfl, hg0, hh0⟩ := hred
    rw [hg.natDegree_mul hh] at hn
    subst hn
    exact Matrix.exists_isSymm_charpoly_eq_mul
      (ih _ (by lia) hg rfl (hr.of_mul_left hh)) (ih _ (by lia) hh rfl (hr.of_mul_right hg))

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
