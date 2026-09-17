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

end Polynomial
