import PaperVerify.IM8SphBessel

/-!
# Check of the definition: `j_0(x) = sin x / x`

For `l = 0` the series definition `sbj` gives `x·j_0(x) = sin x` (in agreement with DLMF 10.49.3); this confirms the
definition.
-/

open Nat

namespace PaperVerify.IM8

theorem fac_odd (k : ℕ) : ((2 * k + 1).factorial : ℝ) = 2 ^ k * (k.factorial : ℝ) * ((2 * k + 1)‼ : ℝ) := by
  have h1 := factorial_eq_mul_doubleFactorial (2 * k)
  have h2 := doubleFactorial_two_mul k
  rw [h2] at h1
  rw [h1]; push_cast; ring

theorem sbj_zero (x : ℝ) : x * sbj 0 x = Real.sin x := by
  have hs := Real.hasSum_sin x
  have e : (fun k => x * sbjTerm 0 x k) = fun k => (-1) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    funext k
    rw [sbjTerm, fac_odd]
    simp only [mul_zero, zero_add]
    ring
  rw [sbj, ← tsum_mul_left, e, hs.tsum_eq]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sbj_zero
