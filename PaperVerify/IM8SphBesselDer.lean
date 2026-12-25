import PaperVerify.IM8SphBesselRec

/-!
# Derivative relations for spherical Bessel functions (DLMF 10.51.2)

* `sbj_der`: `x j_l′(x) = l j_l(x) − x j_{l+1}(x)` (from the identity `2k c^{(l)}_k = −c^{(l+1)}_{k−1}` for the
  coefficients);
* `sbj_der'`: `x j_{m+1}′ = x j_m − (m+2) j_{m+1}` (combined with the three-term recurrence).
-/

open Finset Nat

namespace PaperVerify.IM8

noncomputable section

theorem cK_der (l k : ℕ) : 2 * ((k : ℝ) + 1) * cK l (k + 1) = -cK (l + 1) k := by
  unfold cK
  have e1 : 2 * l + 2 * (k + 1) + 1 = 2 * (l + 1) + 2 * k + 1 := by ring
  rw [e1, factorial_succ]
  have hd : (0 : ℝ) < ((2 * (l + 1) + 2 * k + 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast factorial_pos k
  push_cast
  field_simp
  ring

theorem sbj_der (l : ℕ) (x : ℝ) : x * deriv (sbj l) x = l * sbj l x - x * sbj (l + 1) x := by
  obtain ⟨s0, s1, -⟩ := summable_g l x
  obtain ⟨t0, -, -⟩ := summable_g (l + 1) x
  rw [deriv_sbj, sbj_eq_S0, sbj_eq_S0]
  dsimp only
  set D : ℕ → ℝ := fun k => x * g1 l k x
  set A : ℕ → ℝ := fun k => (l : ℝ) * g0 l k x
  set B : ℕ → ℝ := fun k => x * g0 (l + 1) k x
  have hD : Summable D := s1.mul_left x
  have hA : Summable A := s0.mul_left _
  have hB : Summable B := t0.mul_left x
  have hD0 : D 0 = A 0 := by
    simp only [D, A, g1, g0]
    have := pow_sub_one_mul (l + 2 * 0) x
    simp only [mul_zero, add_zero] at this ⊢
    linear_combination cK l 0 * this
  have hDs : ∀ k, D (k + 1) = A (k + 1) - B k := by
    intro k
    simp only [D, A, B, g1, g0]
    have h1 := pow_sub_one_mul (l + 2 * (k + 1)) x
    have h := cK_der l k
    have e : (l + 1 + 2 * k : ℕ) + 1 = l + 2 * (k + 1) := by ring
    rw [← e, pow_succ] at h1 ⊢
    push_cast at h1 ⊢
    linear_combination cK l (k + 1) * h1 + (x ^ (l + 1 + 2 * k) * x) * h
  calc x * ∑' k, g1 l k x = ∑' k, D k := tsum_mul_left.symm
    _ = D 0 + ∑' k, D (k + 1) := hD.tsum_eq_zero_add
    _ = A 0 + ∑' k, (A (k + 1) - B k) := by rw [hD0]; congr 1; exact tsum_congr hDs
    _ = (A 0 + ∑' k, A (k + 1)) - ∑' k, B k := by
        rw [((summable_nat_add_iff 1).mpr hA).tsum_sub hB]; ring
    _ = ∑' k, A k - ∑' k, B k := by rw [← hA.tsum_eq_zero_add]
    _ = _ := by rw [tsum_mul_left, tsum_mul_left]

theorem sbj_der' (m : ℕ) (x : ℝ) :
    x * deriv (sbj (m + 1)) x = x * sbj m x - (m + 2) * sbj (m + 1) x := by
  rw [sbj_der]
  have h := sbj_rec m x
  push_cast
  linear_combination -h

end

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sbj_der
#print axioms PaperVerify.IM8.sbj_der'
