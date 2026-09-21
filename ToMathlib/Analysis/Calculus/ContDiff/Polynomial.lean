module

public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

@[expose] public section

/-!
# Joint smoothness of a family of polynomials in the parameter and the point

Destined for `Mathlib/Analysis/Calculus/ContDiff/Polynomial.lean`, next to `contDiff_aeval`,
which is the same statement for a single polynomial with fixed coefficients. Everything the
proof uses — `Polynomial.eval_eq_sum_range'`, `ContDiffAt.sum`, `ContDiffAt.mul`,
`ContDiffAt.pow`, `contDiffAt_fst`, `contDiffAt_snd` — is already reachable from that file's
two imports, so the merge would cost it no new import.

If the coefficients of a family `P : E → 𝔸[X]` are `C^n` at `y₀` and the degrees are bounded by
a single `d`, then the evaluation map `(y, x) ↦ (P y)(x)` is `C^n` at `(y₀, x₀)`, because on a
bounded degree it is the finite sum `∑_{m ≤ d} (P y).coeff m · xᵐ`. The degree bound cannot be
dropped: it is what makes that sum finite, and without it the number of terms is not even
locally constant.

Used in `FiniteFreeCurves/Polynomial/SmoothRoots.lean`, where it supplies the hypothesis of the
implicit function theorem for the roots of a family of real polynomials.

The rest of the file is the closure of "all coefficients are `C^n`" under products
(`Polynomial.contDiff_coeff_mul`, `Polynomial.contDiff_coeff_prod`), which is what makes the
hypothesis above checkable for a family given as a product of linear factors with moving
coefficients. Both are immediate from `Polynomial.coeff_mul` and need no degree bound.
-/

namespace Polynomial

/-- Evaluation of a family of polynomials whose coefficients are `C^n` at `y₀` and whose degrees
are bounded by `d` is jointly `C^n` in the parameter and the point. -/
theorem contDiffAt_eval_of_coeff {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {n : WithTop ℕ∞} {d : ℕ} {P : E → 𝔸[X]} {y₀ : E}
    (hcoeff : ∀ m, ContDiffAt 𝕜 n (fun y ↦ (P y).coeff m) y₀) (hdeg : ∀ y, (P y).natDegree ≤ d)
    (x₀ : 𝔸) : ContDiffAt 𝕜 n (fun u : E × 𝔸 ↦ (P u.1).eval u.2) (y₀, x₀) := by
  have heval : (fun u : E × 𝔸 ↦ (P u.1).eval u.2) =
      fun u ↦ ∑ m ∈ Finset.range (d + 1), (P u.1).coeff m * u.2 ^ m := by
    funext u
    exact eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg u.1)) u.2
  rw [heval]
  exact ContDiffAt.sum fun m _ ↦
    ((hcoeff m).comp (y₀, x₀) contDiffAt_fst).mul (contDiffAt_snd.pow m)

/-- The coefficients of a product of two families of polynomials are `C^n` as soon as the
coefficients of the two factors are: `Polynomial.coeff_mul` writes each of them as a finite sum
of products. -/
theorem contDiff_coeff_mul {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {n : WithTop ℕ∞} {P Q : E → 𝔸[X]}
    (hP : ∀ m, ContDiff 𝕜 n fun y ↦ (P y).coeff m)
    (hQ : ∀ m, ContDiff 𝕜 n fun y ↦ (Q y).coeff m) (m : ℕ) :
    ContDiff 𝕜 n fun y ↦ (P y * Q y).coeff m := by
  simp_rw [coeff_mul]
  exact ContDiff.sum fun ij _ ↦ (hP _).mul (hQ _)

/-- The coefficients of a finite product of families of polynomials are `C^n` as soon as the
coefficients of the factors are. -/
theorem contDiff_coeff_prod {𝕜 E 𝔸 ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    {n : WithTop ℕ∞} {P : ι → E → 𝔸[X]} (s : Finset ι)
    (hP : ∀ i ∈ s, ∀ m, ContDiff 𝕜 n fun y ↦ (P i y).coeff m) (m : ℕ) :
    ContDiff 𝕜 n fun y ↦ (∏ i ∈ s, P i y).coeff m := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact contDiff_coeff_mul (hP a (Finset.mem_insert_self a s))
      (fun m ↦ ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)) m) m

end Polynomial
