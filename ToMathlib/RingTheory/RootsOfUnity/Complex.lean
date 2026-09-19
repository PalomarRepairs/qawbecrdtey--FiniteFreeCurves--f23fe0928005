module

public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Real powers of a complex root of unity

Destined for `Mathlib/RingTheory/RootsOfUnity/Complex.lean`, next to `Complex.isPrimitiveRoot_I`
and `Complex.card_primitiveRoots`. No new import is needed.

The only root of unity that lies in a formally real field is `±1`, so a power `ζ ^ n` of a
primitive `e`-th root of unity is real exactly when `ζ ^ (2 * n) = 1`.
-/

namespace IsPrimitiveRoot

/-- A power of a primitive `e`-th root of unity in `ℂ` is real only at the exponents `n` with
`e ∣ 2 * n`: a real root of unity is `1` or `-1`. -/
theorem dvd_two_mul_of_im_zpow_eq_zero {z : ℂ} {e : ℕ} (hz : IsPrimitiveRoot z e) (he : e ≠ 0)
    {n : ℤ} (h : (z ^ n).im = 0) : (e : ℤ) ∣ 2 * n := by
  have hre : ((z ^ n).re : ℂ) = z ^ n := Complex.ext (by simp) (by simp [h])
  have hpow : (z ^ n) ^ e = 1 := by
    rw [← zpow_natCast (z ^ n) e, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz.pow_eq_one,
      one_zpow]
  have hre' : ((z ^ n).re) ^ e = 1 := by
    have : (((z ^ n).re ^ e : ℝ) : ℂ) = 1 := by rw [Complex.ofReal_pow, hre, hpow]
    exact_mod_cast this
  have hsq : (z ^ n) ^ (2 : ℕ) = 1 := by
    rcases (pow_eq_one_iff_of_ne_zero he).1 hre' with h1 | ⟨h1, -⟩ <;> rw [← hre, h1] <;> norm_num
  rw [← hz.zpow_eq_one_iff_dvd, mul_comm, zpow_mul]
  exact_mod_cast hsq

end IsPrimitiveRoot
