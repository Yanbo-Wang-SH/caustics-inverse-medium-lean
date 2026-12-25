import PaperVerify.IM8SphBessel

/-!
# The series `j_l` satisfies the spherical Bessel equation

`x² j_l″ + 2x j_l′ + (x² − l(l+1)) j_l = 0` (DLMF 10.47.1) for all real `x`.
The series is differentiated term by term (`hasDerivAt_tsum_of_isPreconnected`, on a ball around each point, with
the bounds `|c_k| ≤ 1/k!` and `n ≤ 2^n`). The coefficients satisfy `c_{k+1}(2k+2)(2l+2k+3) = −c_k`, so the terms
cancel after a shift of the index.
-/

open Finset Nat

namespace PaperVerify.IM8

noncomputable section

/-- The coefficients `c_k = (−1)^k/(2^k k!(2l+2k+1)!!)`. -/
def cK (l k : ℕ) : ℝ := (-1) ^ k / (2 ^ k * (k.factorial : ℝ) * ((2 * l + 2 * k + 1)‼ : ℝ))

theorem sbjTerm_eq (l : ℕ) (x : ℝ) (k : ℕ) : sbjTerm l x k = cK l k * x ^ (l + 2 * k) := by
  unfold sbjTerm cK; ring

theorem cK_abs (l k : ℕ) : |cK l k| ≤ 1 / (k.factorial : ℝ) := by
  unfold cK
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ((2 * l + 2 * k + 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast factorial_pos k
  rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  apply div_le_div_of_nonneg_left (by norm_num) hf
  nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]

theorem cK_succ (l k : ℕ) :
    cK l (k + 1) * ((2 * k + 2) * (2 * l + 2 * k + 3)) = -cK l k := by
  unfold cK
  have e : 2 * l + 2 * (k + 1) + 1 = (2 * l + 2 * k + 1) + 2 := by ring
  rw [e, doubleFactorial_add_two, factorial_succ]
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast factorial_pos k
  have hd : (0 : ℝ) < ((2 * l + 2 * k + 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  push_cast
  field_simp
  ring

def g0 (l k : ℕ) (y : ℝ) : ℝ := cK l k * y ^ (l + 2 * k)
def g1 (l k : ℕ) (y : ℝ) : ℝ := cK l k * (((l + 2 * k : ℕ) : ℝ) * y ^ (l + 2 * k - 1))
def g2 (l k : ℕ) (y : ℝ) : ℝ :=
  cK l k * (((l + 2 * k : ℕ) : ℝ) * (((l + 2 * k - 1 : ℕ) : ℝ) * y ^ (l + 2 * k - 1 - 1)))

theorem g0_der (l k : ℕ) (y : ℝ) : HasDerivAt (g0 l k) (g1 l k y) y :=
  (hasDerivAt_pow _ y).const_mul _

theorem g1_der (l k : ℕ) (y : ℝ) : HasDerivAt (g1 l k) (g2 l k y) y :=
  (((hasDerivAt_pow _ y).const_mul _).const_mul _)

theorem nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by
  exact_mod_cast (Nat.lt_two_pow_self).le

/-- A common bound: for `|y| ≤ M` (`M ≥ 1`) the three kinds of terms are all `≤ (4M)^l ((4M)²)^k / k!`. -/
theorem g_bounds (l k : ℕ) {M y : ℝ} (hM : 1 ≤ M) (hy : |y| ≤ M) :
    |g0 l k y| ≤ (4 * M) ^ l * ((4 * M) ^ 2) ^ k / (k.factorial : ℝ) ∧
    |g1 l k y| ≤ (4 * M) ^ l * ((4 * M) ^ 2) ^ k / (k.factorial : ℝ) ∧
    |g2 l k y| ≤ (4 * M) ^ l * ((4 * M) ^ 2) ^ k / (k.factorial : ℝ) := by
  set n := l + 2 * k
  have hM0 : 0 ≤ M := by linarith
  have hc := cK_abs l k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast factorial_pos k
  have hpow : ∀ j ≤ n, |y| ^ j ≤ M ^ n := fun j hj =>
    (pow_le_pow_left₀ (abs_nonneg _) hy j).trans (pow_le_pow_right₀ hM hj)
  have hn : (n : ℝ) ≤ 2 ^ n := nat_le_two_pow n
  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ 2 ^ n :=
    (nat_le_two_pow _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  have hbig : (4 * M) ^ l * ((4 * M) ^ 2) ^ k = 4 ^ n * M ^ n := by
    simp only [n]; rw [← pow_mul, ← pow_add, mul_pow]
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have h42 : (2 : ℝ) ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
  have hMn : 0 ≤ M ^ n := by positivity
  rw [hbig]
  refine ⟨?_, ?_, ?_⟩
  · unfold g0
    rw [abs_mul, abs_pow, div_eq_mul_one_div, mul_comm (4 ^ n * M ^ n)]
    have := hpow n le_rfl
    calc |cK l k| * |y| ^ n ≤ 1 / k.factorial * (1 * M ^ n) := by
          gcongr; linarith
      _ ≤ 1 / k.factorial * (4 ^ n * M ^ n) := by gcongr
  · unfold g1
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, div_eq_mul_one_div, mul_comm (4 ^ n * M ^ n)]
    have := hpow (n - 1) (Nat.sub_le _ _)
    calc |cK l k| * ((n : ℝ) * |y| ^ (n - 1)) ≤ 1 / k.factorial * (2 ^ n * M ^ n) := by gcongr
      _ ≤ 1 / k.factorial * (4 ^ n * M ^ n) := by
          gcongr; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)]
  · unfold g2
    rw [abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast, div_eq_mul_one_div,
      mul_comm (4 ^ n * M ^ n)]
    have := hpow (n - 1 - 1) ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
    calc |cK l k| * ((n : ℝ) * (((n - 1 : ℕ) : ℝ) * |y| ^ (n - 1 - 1)))
        ≤ 1 / k.factorial * (2 ^ n * (2 ^ n * M ^ n)) := by gcongr
      _ = 1 / k.factorial * (4 ^ n * M ^ n) := by rw [← h42]; ring

theorem bound_summable (l : ℕ) (M : ℝ) :
    Summable fun k : ℕ => (4 * M) ^ l * ((4 * M) ^ 2) ^ k / (k.factorial : ℝ) := by
  have := (Real.summable_pow_div_factorial ((4 * M) ^ 2)).mul_left ((4 * M) ^ l)
  convert this using 1; funext k; ring

theorem summable_g (l : ℕ) (y : ℝ) :
    Summable (fun k => g0 l k y) ∧ Summable (fun k => g1 l k y) ∧ Summable (fun k => g2 l k y) := by
  have hM : 1 ≤ |y| + 1 := by linarith [abs_nonneg y]
  have hb := bound_summable l (|y| + 1)
  refine ⟨?_, ?_, ?_⟩ <;>
  refine Summable.of_norm_bounded hb fun k => ?_ <;> rw [Real.norm_eq_abs]
  · exact (g_bounds l k hM (by linarith)).1
  · exact (g_bounds l k hM (by linarith)).2.1
  · exact (g_bounds l k hM (by linarith)).2.2


theorem hasDerivAt_S0 (l : ℕ) (y : ℝ) :
    HasDerivAt (fun z => ∑' k, g0 l k z) (∑' k, g1 l k y) y := by
  set M := |y| + 1
  have hM : 1 ≤ M := by linarith [abs_nonneg y]
  refine hasDerivAt_tsum_of_isPreconnected (bound_summable l M) Metric.isOpen_ball
    (convex_ball (0 : ℝ) M).isPreconnected (fun k z _ => g0_der l k z) (fun k z hz => ?_)
    (Metric.mem_ball_self (by linarith : (0:ℝ) < M)) (summable_g l 0).1
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
  rw [Real.norm_eq_abs]; exact (g_bounds l k hM hz.le).2.1

theorem hasDerivAt_S1 (l : ℕ) (y : ℝ) :
    HasDerivAt (fun z => ∑' k, g1 l k z) (∑' k, g2 l k y) y := by
  set M := |y| + 1
  have hM : 1 ≤ M := by linarith [abs_nonneg y]
  refine hasDerivAt_tsum_of_isPreconnected (bound_summable l M) Metric.isOpen_ball
    (convex_ball (0 : ℝ) M).isPreconnected (fun k z _ => g1_der l k z) (fun k z hz => ?_)
    (Metric.mem_ball_self (by linarith : (0:ℝ) < M)) (summable_g l 0).2.1
    (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
  rw [Real.norm_eq_abs]; exact (g_bounds l k hM hz.le).2.2

theorem sbj_eq_S0 (l : ℕ) : sbj l = fun z => ∑' k, g0 l k z := by
  funext z; unfold sbj; exact tsum_congr fun k => sbjTerm_eq l z k

theorem deriv_sbj (l : ℕ) : deriv (sbj l) = fun z => ∑' k, g1 l k z := by
  funext y; rw [sbj_eq_S0]; exact (hasDerivAt_S0 l y).deriv

theorem deriv2_sbj (l : ℕ) : deriv (deriv (sbj l)) = fun z => ∑' k, g2 l k z := by
  funext y; rw [deriv_sbj]; exact (hasDerivAt_S1 l y).deriv

theorem pow_sub_one_mul (n : ℕ) (y : ℝ) : (n : ℝ) * y ^ (n - 1) * y = n * y ^ n := by
  rcases n with _ | n
  · simp
  · simp [pow_succ]; ring

theorem pow_sub_two_mul (n : ℕ) (y : ℝ) :
    (n : ℝ) * (((n - 1 : ℕ) : ℝ) * y ^ (n - 1 - 1)) * y ^ 2 = n * ((n : ℝ) - 1) * y ^ n := by
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [Nat.add_sub_cancel, show n + 1 + 1 - 1 - 1 = n by omega]
    push_cast
    ring

/-- **The spherical Bessel equation.** -/
theorem sbj_ode (l : ℕ) (y : ℝ) :
    y ^ 2 * deriv (deriv (sbj l)) y + 2 * y * deriv (sbj l) y +
      (y ^ 2 - (l : ℝ) * (l + 1)) * sbj l y = 0 := by
  obtain ⟨s0, s1, s2⟩ := summable_g l y
  rw [deriv2_sbj, deriv_sbj, sbj_eq_S0]
  dsimp only
  set T : ℕ → ℝ := fun k => cK l k * ((((l + 2 * k : ℕ) : ℝ) * ((l + 2 * k : ℕ) + 1) -
    (l : ℝ) * (l + 1)) * y ^ (l + 2 * k))
  have hT : ∀ k, y ^ 2 * g2 l k y + 2 * y * g1 l k y - (l : ℝ) * (l + 1) * g0 l k y = T k := by
    intro k
    simp only [g0, g1, g2, T]
    have e1 := pow_sub_one_mul (l + 2 * k) y
    have e2 := pow_sub_two_mul (l + 2 * k) y
    linear_combination cK l k * (y ^ 2 * 0) + cK l k * e2 + 2 * cK l k * e1
  have hsT : Summable T := by
    have : Summable fun k => y ^ 2 * g2 l k y + 2 * y * g1 l k y - (l : ℝ) * (l + 1) * g0 l k y :=
      ((s2.mul_left _).add (s1.mul_left _)).sub (s0.mul_left _)
    exact this.congr hT
  have hsum : y ^ 2 * ∑' k, g2 l k y + 2 * y * ∑' k, g1 l k y - (l : ℝ) * (l + 1) * ∑' k, g0 l k y =
      ∑' k, T k := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
      ← (s2.mul_left _).tsum_add (s1.mul_left _), ← ((s2.mul_left _).add (s1.mul_left _)).tsum_sub
        (s0.mul_left _)]
    exact tsum_congr hT
  have hT0 : T 0 = 0 := by simp [T]
  have hTs : ∀ k, T (k + 1) = -(y ^ 2 * g0 l k y) := by
    intro k
    simp only [T, g0]
    have h := cK_succ l k
    have e : (l + 2 * (k + 1) : ℕ) = (l + 2 * k) + 2 := by ring
    rw [e, pow_add]
    push_cast
    linear_combination (y ^ (l + 2 * k) * y ^ 2) * h
  have hsplit : ∑' k, T k = -(y ^ 2 * ∑' k, g0 l k y) := by
    rw [hsT.tsum_eq_zero_add, hT0, zero_add, ← tsum_mul_left, ← tsum_neg]
    exact tsum_congr hTs
  linear_combination hsum + hsplit

end

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sbj_ode
