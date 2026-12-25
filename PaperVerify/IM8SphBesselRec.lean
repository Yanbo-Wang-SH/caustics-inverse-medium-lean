import PaperVerify.IM8SphBesselODE

/-!
# The three-term recurrence for spherical Bessel functions (DLMF 10.51.1)

`x (j_m(x) + j_{m+2}(x)) = (2m+3) j_{m+1}(x)`, that is, `j_{l−1} + j_{l+1} = (2l+1)/x · j_l`.
The coefficients satisfy `c^{(m)}_{k+1} + c^{(m+2)}_k = (2m+3) c^{(m+1)}_{k+1}` and `c^{(m)}_0 = (2m+3)c^{(m+1)}_0`; then
sum with a shift of the index.
-/

open Finset Nat

namespace PaperVerify.IM8

noncomputable section

theorem cK_rec0 (m : ℕ) : cK m 0 = (2 * m + 3) * cK (m + 1) 0 := by
  unfold cK
  have e : 2 * (m + 1) + 2 * 0 + 1 = (2 * m + 2 * 0 + 1) + 2 := by ring
  rw [e, doubleFactorial_add_two]
  have hd : (0 : ℝ) < ((2 * m + 2 * 0 + 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  push_cast; field_simp; ring

theorem cK_rec (m k : ℕ) : cK m (k + 1) + cK (m + 2) k = (2 * m + 3) * cK (m + 1) (k + 1) := by
  unfold cK
  have e1 : 2 * m + 2 * (k + 1) + 1 = 2 * m + 2 * k + 3 := by ring
  have e2 : 2 * (m + 2) + 2 * k + 1 = (2 * m + 2 * k + 3) + 2 := by ring
  have e3 : 2 * (m + 1) + 2 * (k + 1) + 1 = (2 * m + 2 * k + 3) + 2 := by ring
  rw [e1, e2, e3, Nat.doubleFactorial_add_two (2 * m + 2 * k + 3), factorial_succ]
  have hd : (0 : ℝ) < ((2 * m + 2 * k + 3)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast factorial_pos k
  push_cast
  field_simp
  ring

/-- **The three-term recurrence.** -/
theorem sbj_rec (m : ℕ) (x : ℝ) :
    x * (sbj m x + sbj (m + 2) x) = (2 * m + 3) * sbj (m + 1) x := by
  obtain ⟨sa, -, -⟩ := summable_g m x
  obtain ⟨sb, -, -⟩ := summable_g (m + 2) x
  obtain ⟨sr, -, -⟩ := summable_g (m + 1) x
  rw [sbj_eq_S0, sbj_eq_S0, sbj_eq_S0]
  dsimp only
  set A : ℕ → ℝ := fun k => x * g0 m k x
  set B : ℕ → ℝ := fun k => x * g0 (m + 2) k x
  set R : ℕ → ℝ := fun k => (2 * m + 3) * g0 (m + 1) k x
  have hA : Summable A := sa.mul_left x
  have hB : Summable B := sb.mul_left x
  have hR : Summable R := sr.mul_left _
  have hR0 : R 0 = A 0 := by
    simp only [R, A, g0]
    rw [cK_rec0 m]
    have : (m + 1 + 2 * 0 : ℕ) = (m + 2 * 0) + 1 := by ring
    rw [this, pow_succ]; ring
  have hRs : ∀ k, R (k + 1) = A (k + 1) + B k := by
    intro k
    simp only [R, A, B, g0]
    have e1 : (m + 1 + 2 * (k + 1) : ℕ) = (m + 2 * k) + 3 := by ring
    have e2 : (m + 2 * (k + 1) : ℕ) = (m + 2 * k) + 2 := by ring
    have e3 : (m + 2 + 2 * k : ℕ) = (m + 2 * k) + 2 := by ring
    rw [e1, e2, e3]
    have h := cK_rec m k
    rw [pow_succ]
    linear_combination (-(x ^ (m + 2 * k + 2) * x)) * h
  calc x * (∑' k, g0 m k x + ∑' k, g0 (m + 2) k x)
      = ∑' k, A k + ∑' k, B k := by rw [mul_add, ← tsum_mul_left, ← tsum_mul_left]
    _ = A 0 + ∑' k, (A (k + 1) + B k) := by
        rw [hA.tsum_eq_zero_add, add_assoc, ((summable_nat_add_iff 1).mpr hA).tsum_add hB]
    _ = R 0 + ∑' k, R (k + 1) := by rw [hR0]; congr 1; exact tsum_congr fun k => (hRs k).symm
    _ = ∑' k, R k := (hR.tsum_eq_zero_add).symm
    _ = (2 * m + 3) * ∑' k, g0 (m + 1) k x := tsum_mul_left

end

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sbj_rec
