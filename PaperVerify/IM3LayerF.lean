import PaperVerify.IM3Trans
import PaperVerify.IM3Layer

/-!
# The translation formula `layer_formula` for single layer potentials

If `|z| < R`, `k > 0`, `Y = p|_{S²}` and `p ∈ SH l`, then
`∫ Φ_k(Rη − z) Y dσ = i^{l+1} k h_l(kR) · (4π)⁻¹ ∫ e^{−ikη·z} Y dσ`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open PaperVerify.PDE PaperVerify.IM8

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## The far-field limit of the kernel -/

/-- `R e^{−ikR}` -/
noncomputable def eR (k R : ℝ) : ℂ := (R : ℂ) * cexp (-(I * ((k * R : ℝ) : ℂ)))

/-- `(4π)⁻¹ e^{−ikη·z}` -/
noncomputable def pwv (k : ℝ) (η z : E3) : ℂ := (((4 * Real.pi)⁻¹ : ℝ) : ℂ) * cexp (-(I * ((k * ⟪η, z⟫_ℝ : ℝ) : ℂ)))

lemma norm_exp_I (t : ℝ) : ‖cexp (-(I * (t : ℂ)))‖ = 1 := by
  rw [show -(I * (t : ℂ)) = ((-t : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

lemma norm_eR (k : ℝ) {R : ℝ} (hR : 0 ≤ R) : ‖eR k R‖ = R := by
  rw [eR, norm_mul, norm_exp_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg hR]

section Far

variable {η z : E3} (hη : ‖η‖ = 1)
include hη

lemma far_lower {R : ℝ} (hR : 2 * ‖z‖ ≤ R) : R / 2 ≤ ‖R • η - z‖ := by
  have hR0 : 0 ≤ R := by linarith [norm_nonneg z]
  have h1 : ‖R • η‖ = R := by rw [norm_smul, hη, mul_one, Real.norm_eq_abs, abs_of_nonneg hR0]
  have := norm_sub_norm_le (R • η) z
  linarith

lemma far_sq (R : ℝ) : ‖R • η - z‖ ^ 2 = R ^ 2 - 2 * R * ⟪η, z⟫_ℝ + ‖z‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, hη, real_inner_smul_left, mul_one, Real.norm_eq_abs, sq_abs]; ring

lemma tendsto_ratio : Tendsto (fun R : ℝ => ‖R • η - z‖ / R) atTop (𝓝 1) := by
  have h1 : Tendsto (fun R : ℝ => 1 - 2 * ⟪η, z⟫_ℝ * R⁻¹ + ‖z‖ ^ 2 * (R⁻¹ * R⁻¹)) atTop
      (𝓝 (1 - 2 * ⟪η, z⟫_ℝ * 0 + ‖z‖ ^ 2 * (0 * 0))) :=
    (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul _)).add
      ((tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero).const_mul _)
  have h2 := h1.sqrt
  have e : Real.sqrt (1 - 2 * ⟪η, z⟫_ℝ * 0 + ‖z‖ ^ 2 * (0 * 0)) = 1 := by simp
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [show 1 - 2 * ⟪η, z⟫_ℝ * R⁻¹ + ‖z‖ ^ 2 * (R⁻¹ * R⁻¹) = (‖R • η - z‖ / R) ^ 2 by
    rw [div_pow, far_sq hη]; field_simp]
  exact Real.sqrt_sq (by positivity)

lemma tendsto_phase : Tendsto (fun R : ℝ => ‖R • η - z‖ - R) atTop (𝓝 (-⟪η, z⟫_ℝ)) := by
  have h0 := tendsto_ratio (z := z) hη
  have h1 : Tendsto (fun R : ℝ => (-(2 * ⟪η, z⟫_ℝ) + ‖z‖ ^ 2 * R⁻¹) / (‖R • η - z‖ / R + 1)) atTop
      (𝓝 ((-(2 * ⟪η, z⟫_ℝ) + ‖z‖ ^ 2 * 0) / (1 + 1))) :=
    (tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul _)).div
      (h0.add tendsto_const_nhds) (by norm_num)
  have e : (-(2 * ⟪η, z⟫_ℝ) + ‖z‖ ^ 2 * 0) / (1 + 1) = -⟪η, z⟫_ℝ := by ring
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have h2 : 0 < ‖R • η - z‖ / R + 1 := by positivity
  rw [div_eq_iff h2.ne']
  have h3 := far_sq (z := z) hη R
  field_simp
  nlinarith

/-- The exact form of `R e^{−ikR} Φ_k(Rη − z)` -/
lemma eR_Phi (k : ℝ) {R : ℝ} (hR : 0 < R) : eR k R * Phi k (R • η - z) =
    (((4 * Real.pi)⁻¹ * (‖R • η - z‖ / R)⁻¹ : ℝ) : ℂ) *
      cexp (I * ((k * (‖R • η - z‖ - R) : ℝ) : ℂ)) := by
  rw [Phi_eq_exp, eR]
  have e : cexp (I * ((k * (‖R • η - z‖ - R) : ℝ) : ℂ)) =
      cexp (-(I * ((k * R : ℝ) : ℂ))) * cexp (I * k * ‖R • η - z‖) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e, inv_div, mul_inv]
  push_cast
  ring

lemma far_tendsto (k : ℝ) :
    Tendsto (fun R : ℝ => eR k R * Phi k (R • η - z)) atTop (𝓝 (pwv k η z)) := by
  have h1 : Tendsto (fun R : ℝ => (((4 * Real.pi)⁻¹ * (‖R • η - z‖ / R)⁻¹ : ℝ) : ℂ)) atTop
      (𝓝 (((4 * Real.pi)⁻¹ * (1 : ℝ)⁻¹ : ℝ) : ℂ)) :=
    (continuous_ofReal.tendsto _).comp
      (((tendsto_ratio (z := z) hη).inv₀ one_ne_zero).const_mul _)
  have h2 : Tendsto (fun R : ℝ => cexp (I * ((k * (‖R • η - z‖ - R) : ℝ) : ℂ))) atTop
      (𝓝 (cexp (I * ((k * -⟪η, z⟫_ℝ : ℝ) : ℂ)))) := by
    have hc : Continuous fun t : ℝ => cexp (I * ((k * t : ℝ) : ℂ)) := by fun_prop
    exact (hc.tendsto _).comp (tendsto_phase (z := z) hη)
  have h3 := h1.mul h2
  have e : (((4 * Real.pi)⁻¹ * (1 : ℝ)⁻¹ : ℝ) : ℂ) * cexp (I * ((k * -⟪η, z⟫_ℝ : ℝ) : ℂ)) =
      pwv k η z := by
    rw [pwv, inv_one, mul_one]; congr 2; push_cast; ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR using (eR_Phi hη k hR).symm

lemma far_bound (k : ℝ) {R : ℝ} (hR : 0 < R) (hz : 2 * ‖z‖ ≤ R) :
    ‖eR k R * Phi k (R • η - z)‖ ≤ 1 := by
  have h1 := far_lower (z := z) hη hz
  have h0 : 0 < ‖R • η - z‖ := by linarith
  rw [norm_mul, norm_eR k hR.le, norm_Phi, ← div_eq_mul_inv, div_le_one (by positivity)]
  nlinarith [Real.pi_gt_three]

/-- The radiation condition for the radial derivative -/
lemma far_der (k : ℝ) {R : ℝ} (hR : 0 < R) (hz : 2 * ‖z‖ < R) :
    eR k R * (fderiv ℝ (Phi k) (R • η - z) η - I * k * Phi k (R • η - z)) =
      eR k R * Phi k (R • η - z) *
        ((((R - ⟪η, z⟫_ℝ) / ‖R • η - z‖ - 1 : ℝ) : ℂ) * (I * k) -
          (((R - ⟪η, z⟫_ℝ) / ‖R • η - z‖ * ‖R • η - z‖⁻¹ : ℝ) : ℂ)) := by
  have h1 := far_lower (z := z) hη hz.le
  have h0 : R • η - z ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : ⟪R • η - z, η⟫_ℝ = R - ⟪η, z⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hη, real_inner_comm]; ring
  rw [fderiv_Phi_apply k h0, e]
  push_cast
  ring

lemma tendsto_far_der (k : ℝ) : Tendsto (fun R : ℝ =>
    eR k R * (fderiv ℝ (Phi k) (R • η - z) η - I * k * Phi k (R • η - z))) atTop (𝓝 0) := by
  have h0 := tendsto_ratio (z := z) hη
  have hi : Tendsto (fun R : ℝ => ‖R • η - z‖⁻¹) atTop (𝓝 0) := by
    have := (h0.inv₀ one_ne_zero).mul tendsto_inv_atTop_zero
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [← mul_inv, div_mul_cancel₀ _ hR.ne']
  have hc : Tendsto (fun R : ℝ => (R - ⟪η, z⟫_ℝ) / ‖R • η - z‖) atTop (𝓝 1) := by
    have h1 : Tendsto (fun R : ℝ => (‖R • η - z‖ / R)⁻¹ - ⟪η, z⟫_ℝ * ‖R • η - z‖⁻¹) atTop
        (𝓝 ((1 : ℝ)⁻¹ - ⟪η, z⟫_ℝ * 0)) := (h0.inv₀ one_ne_zero).sub (hi.const_mul _)
    rw [inv_one, mul_zero, sub_zero] at h1
    refine h1.congr fun R => ?_
    rw [inv_div]; ring
  have h2 : Tendsto (fun R : ℝ => (((R - ⟪η, z⟫_ℝ) / ‖R • η - z‖ - 1 : ℝ) : ℂ) * (I * k) -
      (((R - ⟪η, z⟫_ℝ) / ‖R • η - z‖ * ‖R • η - z‖⁻¹ : ℝ) : ℂ)) atTop
      (𝓝 (((1 - 1 : ℝ) : ℂ) * (I * k) - ((1 * 0 : ℝ) : ℂ))) :=
    (((continuous_ofReal.tendsto _).comp (hc.sub_const 1)).mul_const _).sub
      ((continuous_ofReal.tendsto _).comp (hc.mul hi))
  have h3 := (far_tendsto (z := z) hη k).mul h2
  have e : pwv k η z * (((1 - 1 : ℝ) : ℂ) * (I * k) - ((1 * 0 : ℝ) : ℂ)) = 0 := by simp
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (2 * ‖z‖), eventually_gt_atTop 0] with R hR hR0
  exact (far_der hη k hR0 hR).symm

lemma far_der_bound (k : ℝ) {R : ℝ} (hR : 1 ≤ R) (hz : 2 * ‖z‖ < R) :
    ‖eR k R * (fderiv ℝ (Phi k) (R • η - z) η - I * k * Phi k (R • η - z))‖ ≤ 2 * |k| + 2 := by
  have hR0 : 0 < R := by linarith
  have h1 := far_lower (z := z) hη hz.le
  have h0 : 0 < ‖R • η - z‖ := by linarith
  rw [far_der hη k hR0 hz, norm_mul]
  have hc : |(R - ⟪η, z⟫_ℝ) / ‖R • η - z‖| ≤ 1 := by
    have e : ⟪R • η - z, η⟫_ℝ = R - ⟪η, z⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hη, real_inner_comm]; ring
    rw [abs_div, abs_of_pos h0, div_le_one h0, ← e]
    have := abs_real_inner_le_norm (R • η - z) η
    rwa [hη, mul_one] at this
  have hi : ‖R • η - z‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ h0 (by norm_num)]; linarith
  have b1 := far_bound (z := z) hη k hR0 hz.le
  have b2 : ‖(((R - ⟪η, z⟫_ℝ) / ‖R • η - z‖ - 1 : ℝ) : ℂ) * (I * k) -
      (((R - ⟪η, z⟫_ℝ) / ‖R • η - z‖ * ‖R • η - z‖⁻¹ : ℝ) : ℂ)‖ ≤ 2 * |k| + 2 := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_real, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg k)
      exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
    · rw [norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 h0)]
      nlinarith [abs_nonneg ((R - ⟪η, z⟫_ℝ) / ‖R • η - z‖), inv_pos.2 h0]
  calc _ ≤ 1 * (2 * |k| + 2) := mul_le_mul b1 b2 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end Far

/-! ## Asymptotics of Hankel functions -/

/-- `x h_l(x) e^{−ix}` -/
noncomputable def Vh (l : ℕ) (x : ℝ) : ℂ := (x : ℂ) * hl l x * cexp (-(I * (x : ℂ)))

lemma exp_cancel (x : ℝ) : ((Real.cos x : ℂ) + Real.sin x * I) * cexp (-(I * (x : ℂ))) = 1 := by
  rw [ofReal_cos, ofReal_sin, ← exp_mul_I, ← Complex.exp_add]
  rw [show (x : ℂ) * I + -(I * (x : ℂ)) = 0 by ring, Complex.exp_zero]

lemma Vh_tendsto : ∀ l, Tendsto (Vh l) atTop (𝓝 ((-I) ^ (l + 1)))
  | 0 => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have h := exp_cancel x
    rw [Vh, hl, sbj_zero' hx.ne']
    simp only [sby]
    have e : (x : ℂ) * (((Real.sin x / x : ℝ) : ℂ) + I * ((-Real.cos x / x : ℝ) : ℂ)) =
        -I * ((Real.cos x : ℂ) + Real.sin x * I) := by
      push_cast; field_simp; ring_nf; rw [I_sq]; ring
    rw [e, mul_assoc, h]; ring
  | 1 => by
    have h1 : Tendsto (fun x : ℝ => (-1 : ℂ) - I * ((x⁻¹ : ℝ) : ℂ)) atTop (𝓝 (-1 - I * ((0 : ℝ) : ℂ))) :=
      tendsto_const_nhds.sub (((continuous_ofReal.tendsto _).comp tendsto_inv_atTop_zero).const_mul _)
    have e0 : (-1 : ℂ) - I * ((0 : ℝ) : ℂ) = (-I) ^ (1 + 1) := by
      rw [show (1 + 1 : ℕ) = 2 from rfl, neg_sq, I_sq]; simp
    rw [e0] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have h := exp_cancel x
    rw [Vh, hl, sbj_one hx.ne']
    simp only [sby]
    have e : (x : ℂ) * (((Real.sin x / x ^ 2 - Real.cos x / x : ℝ) : ℂ) +
        I * ((-Real.cos x / x ^ 2 - Real.sin x / x : ℝ) : ℂ)) =
        (-1 - I * ((x⁻¹ : ℝ) : ℂ)) * ((Real.cos x : ℂ) + Real.sin x * I) := by
      push_cast; field_simp; ring_nf; rw [I_sq]; ring
    rw [e, mul_assoc, h, mul_one]
  | l + 2 => by
    have h1 := Vh_tendsto l
    have h2 := Vh_tendsto (l + 1)
    have h3 : Tendsto (fun x : ℝ => (((2 * l + 3) * x⁻¹ : ℝ) : ℂ)) atTop (𝓝 (((2 * l + 3) * 0 : ℝ) : ℂ)) :=
      (continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero.const_mul _)
    have h4 := (h3.mul h2).sub h1
    have e0 : (((2 * l + 3) * 0 : ℝ) : ℂ) * (-I) ^ (l + 1 + 1) - (-I) ^ (l + 1) = (-I) ^ (l + 2 + 1) := by
      rw [show l + 2 + 1 = (l + 1) + 2 by ring, pow_add (-I) (l + 1) 2, neg_sq, I_sq]; simp
    rw [e0] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Vh]
    rw [bseq_h.rc l x hx]
    push_cast; ring

/-! ## The translation formula -/

/-- `∫ Φ_k(Rη − z) Y dσ` -/
noncomputable def aI (k : ℝ) (z : E3) (Y : S2 → ℂ) (R : ℝ) : ℂ :=
  ∫ η : S2, Phi k (R • (η : E3) - z) * Y η ∂sigma2

lemma Phi_ext (k : ℝ) (z : E3) : ExtSol k ‖z‖ fun x => Phi k (x - z) := by
  intro x hx
  have h0 : x - z ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hx; exact lt_irrefl _ hx
  have h1 : ContDiffAt ℝ 2 (fun x => Phi k (x - z)) x :=
    ContDiffAt.comp (g := Phi k) (f := fun x => x - z) x (Phi_contDiffAt k h0)
      (contDiffAt_id.sub contDiffAt_const)
  refine ⟨h1, ?_⟩
  have h2 : Δ (fun x => Phi k (x - z)) x = Δ (Phi k : E3 → ℂ) (x - z) := by
    rw [laplacian_eq_sum, laplacian_eq_sum]
    have e1 : ∀ y, fderiv ℝ (fun x => Phi k (x - z)) y = fderiv ℝ (Phi k) (y - z) := fun y =>
      fderiv_comp_sub z
    have e2 : fderiv ℝ (fun x => Phi k (x - z)) = fun y => fderiv ℝ (Phi k) (y - z) := funext e1
    rw [e2]
    have e3 : fderiv ℝ (fun y => fderiv ℝ (Phi k) (y - z)) x = fderiv ℝ (fderiv ℝ (Phi k)) (x - z) :=
      fderiv_comp_sub z
    rw [e3]
  rw [h2]
  have h3 := helmholtz_fundamental (E := E3) finE3 h0 k
  have e : (fun y : E3 => cexp (I * k * ‖y‖) * fsolC ‖y‖) = Phi k := by
    funext y; rw [Phi_eq_exp, fsolC, fsol]; push_cast; ring
  have e' : cexp (I * k * ‖x - z‖) * fsolC ‖x - z‖ = Phi k (x - z) := congrFun e (x - z)
  rw [e, e'] at h3
  have h4 := eq_neg_of_add_eq_zero_left h3
  rw [h4]; push_cast; ring

/-- The value and the radial derivative of `w_l` on the sphere -/
lemma wS_sphere {z : ℕ → ℝ → ℂ} (hz : BSeq z) {k : ℝ} (hk : 0 < k) (l : ℕ) {p : E3 → ℝ}
    (hp : SH l p) {R : ℝ} (hR : 0 < R) (η : S2) :
    wS z k l p (R • (η : E3)) = z l (k * R) * (res p η : ℂ) ∧
    fderiv ℝ (wS z k l p) (R • (η : E3)) (η : E3) =
      (((l / R : ℝ) : ℂ) * z l (k * R) - k * z (l + 1) (k * R)) * (res p η : ℂ) := by
  have val : ∀ r : ℝ, 0 < r → wS z k l p (r • (η : E3)) = z l (k * r) * (res p η : ℂ) := fun r hr => by
    have hn : ‖r • (η : E3)‖ = r := by
      rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have hr' : ((r ^ l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hr l).ne'
    rw [wS, hn, rG, hp.1.2, res, ofReal_mul]
    field_simp
  refine ⟨val R hR, ?_⟩
  have hn : 0 < ‖R • (η : E3)‖ := by
    rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hR]; exact hR
  have hd := ((wS_ext hz hk l hp) _ hn).1.differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun r : ℝ => wS z k l p (r • (η : E3)))
      (fderiv ℝ (wS z k l p) (R • (η : E3)) (η : E3)) R := by
    have h2 : HasDerivAt (fun r : ℝ => r • (η : E3)) (η : E3) R := by
      simpa using (hasDerivAt_id R).smul_const (η : E3)
    exact hd.hasFDerivAt.comp_hasDerivAt R h2
  have h3 : HasDerivAt (fun r : ℝ => z l (k * r) * (res p η : ℂ))
      ((((l / R : ℝ) : ℂ) * z l (k * R) - k * z (l + 1) (k * R)) * (res p η : ℂ)) R := by
    have h4 : HasDerivAt (fun r : ℝ => k * r) k R := by simpa using (hasDerivAt_id R).const_mul k
    have h5 := (hz.der l (k * R) (mul_pos hk hR)).scomp R h4
    refine (h5.mul_const (res p η : ℂ)).congr_deriv ?_
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    rw [real_smul]; push_cast; field_simp
  have h6 : (fun r : ℝ => wS z k l p (r • (η : E3))) =ᶠ[𝓝 R] fun r => z l (k * r) * (res p η : ℂ) := by
    filter_upwards [Ioi_mem_nhds hR] with r hr using val r hr
  exact h1.unique (h3.congr_of_eventuallyEq h6)

set_option maxHeartbeats 1000000 in
/-- **The translation formula** -/
theorem layer_formula {k : ℝ} (hk : 0 < k) (l : ℕ) {p : E3 → ℝ} (hp : SH l p) {z : E3} {R : ℝ}
    (hR : ‖z‖ < R) : aI k z (fun η => (res p η : ℂ)) R =
      I ^ (l + 1) * k * hl l (k * R) * ∫ η : S2, pwv k η z * (res p η : ℂ) ∂sigma2 := by
  set Y : S2 → ℂ := fun η => (res p η : ℂ) with hY
  have hYc : Continuous Y := continuous_ofReal.comp (hp.1.1.continuous.comp cont_S2)
  obtain ⟨CY, hCY⟩ := isCompact_univ.exists_bound_of_continuousOn hYc.continuousOn
  have hCY' : ∀ η, ‖Y η‖ ≤ CY := fun η => hCY η (mem_univ η)
  have hCY0 : 0 ≤ CY := (norm_nonneg _).trans (hCY' ⟨EuclideanSpace.single 0 1, by simp⟩)
  set u : E3 → ℂ := fun x => Phi k (x - z) with hu
  have hue := Phi_ext k z
  set a' : ℝ → ℂ := fun R => ∫ η : S2, fderiv ℝ u (R • (η : E3)) (η : E3) * Y η ∂sigma2 with ha'
  -- express `b` through `a, a'`
  have bform : ∀ {ζ : ℕ → ℝ → ℂ}, BSeq ζ → ∀ S, ‖z‖ < S → bC u (wS ζ k l p) S =
      (S : ℂ) ^ 2 * (aI k z Y S * (((l / S : ℝ) : ℂ) * ζ l (k * S) - k * ζ (l + 1) (k * S)) -
        a' S * ζ l (k * S)) := by
    intro ζ hζ S hS
    have hS0 : 0 < S := (norm_nonneg z).trans_lt hS
    obtain ⟨c1, c2⟩ := hue.cont hS0 hS
    have I1 : Integrable (fun η : S2 => Phi k (S • (η : E3) - z) * Y η *
        (((l / S : ℝ) : ℂ) * ζ l (k * S) - k * ζ (l + 1) (k * S))) sigma2 :=
      (integrable_S2 (c1.mul hYc)).mul_const _
    have I2 : Integrable (fun η : S2 => fderiv ℝ u (S • (η : E3)) (η : E3) * Y η *
        ζ l (k * S)) sigma2 := (integrable_S2 (c2.mul hYc)).mul_const _
    show _ = (S : ℂ) ^ 2 * ((∫ η : S2, Phi k (S • (η : E3) - z) * Y η ∂sigma2) *
      (((l / S : ℝ) : ℂ) * ζ l (k * S) - k * ζ (l + 1) (k * S)) -
      (∫ η : S2, fderiv ℝ u (S • (η : E3)) (η : E3) * Y η ∂sigma2) * ζ l (k * S))
    rw [bC, ← integral_mul_const, ← integral_mul_const, ← integral_sub I1 I2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    obtain ⟨v1, v2⟩ := wS_sphere hζ hk l hp hS0 η
    show u (S • (η : E3)) * _ - _ * _ = Phi k (S • (η : E3) - z) * Y η * _ - _ * Y η * _
    rw [v1, v2]; simp only [hu, hY]; ring
  have bconst : ∀ {ζ : ℕ → ℝ → ℂ}, BSeq ζ → ∀ S S', ‖z‖ < S → S ≤ S' →
      bC u (wS ζ k l p) S = bC u (wS ζ k l p) S' := fun hζ S S' h1 h2 =>
    bC_const (norm_nonneg z) h1 h2 hue fun x hx =>
      wS_ext hζ hk l hp x ((norm_nonneg z).trans_lt hx)
  -- the limit
  set A : ℂ := ∫ η : S2, pwv k η z * Y η ∂sigma2 with hA
  have La : Tendsto (fun S => eR k S * aI k z Y S) atTop (𝓝 A) := by
    have e : ∀ S, eR k S * aI k z Y S =
        ∫ η : S2, eR k S * Phi k (S • (η : E3) - z) * Y η ∂sigma2 := fun S => by
      rw [aI, ← integral_const_mul]; simp_rw [mul_assoc]
    simp_rw [e]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => CY) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop ‖z‖] with S hS
      exact ((continuous_const.mul (hue.cont ((norm_nonneg z).trans_lt hS) hS).1).mul
        hYc).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (2 * ‖z‖), eventually_gt_atTop 0] with S hS hS0
      refine Eventually.of_forall fun η => ?_
      rw [norm_mul]
      calc _ ≤ 1 * CY := mul_le_mul (far_bound (norm_S2 η) k hS0 hS) (hCY' η) (norm_nonneg _) zero_le_one
        _ = CY := one_mul _
    · exact Eventually.of_forall fun η => (far_tendsto (norm_S2 η) k).mul_const _
  have fdu : ∀ x v, fderiv ℝ u x v = fderiv ℝ (Phi k) (x - z) v := fun x v => by
    rw [show fderiv ℝ u x = fderiv ℝ (Phi k) (x - z) from fderiv_comp_sub z]
  have La' : Tendsto (fun S => eR k S * (a' S - I * k * aI k z Y S)) atTop (𝓝 0) := by
    have e : (fun S => eR k S * (a' S - I * k * aI k z Y S)) =ᶠ[atTop] fun S =>
        ∫ η : S2, eR k S * (fderiv ℝ (Phi k) (S • (η : E3) - z) η -
          I * k * Phi k (S • (η : E3) - z)) * Y η ∂sigma2 := by
      filter_upwards [eventually_gt_atTop ‖z‖] with S hS
      obtain ⟨c1, c2⟩ := hue.cont ((norm_nonneg z).trans_lt hS) hS
      have I1 : Integrable (fun η : S2 => fderiv ℝ u (S • (η : E3)) (η : E3) * Y η) sigma2 :=
        integrable_S2 (c2.mul hYc)
      have I2 : Integrable (fun η : S2 => I * k * (Phi k (S • (η : E3) - z) * Y η)) sigma2 :=
        (integrable_S2 (c1.mul hYc)).const_mul _
      show eR k S * ((∫ η : S2, fderiv ℝ u (S • (η : E3)) (η : E3) * Y η ∂sigma2) -
        I * k * ∫ η : S2, Phi k (S • (η : E3) - z) * Y η ∂sigma2) = _
      rw [← integral_const_mul, ← integral_sub I1 I2, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      show eR k S * (fderiv ℝ u (S • (η : E3)) η * Y η - I * k * (Phi k (S • (η : E3) - z) * Y η)) = _
      rw [fdu]; ring
    refine Tendsto.congr' e.symm ?_
    have h0 : (0 : ℂ) = ∫ η : S2, 0 * Y η ∂sigma2 := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * |k| + 2) * CY) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [eventually_gt_atTop ‖z‖] with S hS
      obtain ⟨c1, c2⟩ := hue.cont ((norm_nonneg z).trans_lt hS) hS
      have c2' : Continuous fun η : S2 => fderiv ℝ (Phi k) (S • (η : E3) - z) (η : E3) :=
        c2.congr fun η => fdu _ _
      exact ((continuous_const.mul (c2'.sub (continuous_const.mul c1))).mul hYc).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (2 * ‖z‖), eventually_ge_atTop 1] with S hS hS0
      refine Eventually.of_forall fun η => ?_
      rw [norm_mul]
      exact mul_le_mul (far_der_bound (norm_S2 η) k hS0 hS) (hCY' η) (norm_nonneg _) (by positivity)
    · exact Eventually.of_forall fun η => (tendsto_far_der (norm_S2 η) k).mul_const _
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hkt : Tendsto (fun S : ℝ => k * S) atTop atTop := tendsto_id.const_mul_atTop hk
  have Lh : ∀ m, Tendsto (fun S => eR k S * hl m (k * S)) atTop (𝓝 ((k : ℂ)⁻¹ * (-I) ^ (m + 1))) := by
    intro m
    refine (((Vh_tendsto m).comp hkt).const_mul (k : ℂ)⁻¹).congr fun S => ?_
    simp only [Function.comp, Vh, eR]; push_cast; field_simp
  -- `b(h) = 0`
  have b0 : ∀ S, ‖z‖ < S → bC u (wS hl k l p) S = 0 := by
    intro S hS
    have T1 : Tendsto (fun S' => cexp (-(I * ((k * S' : ℝ) : ℂ))) ^ 2 * bC u (wS hl k l p) S') atTop (𝓝 0) := by
      have T2 := La.mul (((((continuous_ofReal.tendsto _).comp
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (l : ℝ))).mul (Lh l)).sub
        ((Lh (l + 1)).const_mul (k : ℂ))).sub ((Lh l).const_mul (I * k)))
      have T3 := La'.mul (Lh l)
      have T4 := T2.sub T3
      have e0 : A * (((l * 0 : ℝ) : ℂ) * ((k : ℂ)⁻¹ * (-I) ^ (l + 1)) -
          k * ((k : ℂ)⁻¹ * (-I) ^ (l + 1 + 1)) - I * k * ((k : ℂ)⁻¹ * (-I) ^ (l + 1))) -
          0 * ((k : ℂ)⁻¹ * (-I) ^ (l + 1)) = 0 := by
        rw [pow_succ (-I) (l + 1)]; push_cast; field_simp; ring
      rw [e0] at T4
      refine T4.congr' ?_
      filter_upwards [eventually_gt_atTop ‖z‖] with S' hS'
      have hS0 : (S' : ℂ) ≠ 0 := by exact_mod_cast ((norm_nonneg z).trans_lt hS').ne'
      rw [bform bseq_h S' hS']
      simp only [Function.comp, eR]
      push_cast; field_simp; ring
    have T5 : Tendsto (fun S' => ‖cexp (-(I * ((k * S' : ℝ) : ℂ))) ^ 2 * bC u (wS hl k l p) S'‖) atTop
        (𝓝 ‖bC u (wS hl k l p) S‖) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop S] with S' hS'
      rw [norm_mul, norm_pow, norm_exp_I, one_pow, one_mul, ← bconst bseq_h S S' hS hS']
    have := tendsto_nhds_unique T5 (by simpa using T1.norm)
    exact norm_eq_zero.1 this
  -- proportionality
  set β := bC u (wS (fun l x => (sbj l x : ℂ)) k l p) R with hβ
  have prop : ∀ S, R ≤ S → aI k z Y S = I * k * β * hl l (k * S) := by
    intro S hS
    have hS1 : ‖z‖ < S := hR.trans_le hS
    have hS0 : 0 < S := (norm_nonneg z).trans_lt hS1
    have h1 := b0 S hS1
    have h2 := bconst bseq_j R S hR hS
    rw [bform bseq_h S hS1] at h1
    rw [← hβ, bform bseq_j S hS1] at h2
    have hx : k * S ≠ 0 := (mul_pos hk hS0).ne'
    have hW := wronski_rec l hx
    have hkS : ((k : ℂ) * S) ≠ 0 := by exact_mod_cast hx
    have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS0.ne'
    have hW' : ((sbj (l + 1) (k * S) : ℂ) * sby l (k * S) - sbj l (k * S) * sby (l + 1) (k * S)) *
        ((k : ℂ) * S) ^ 2 = 1 := by
      have := congrArg (fun t : ℝ => (t : ℂ)) hW
      push_cast at this
      rw [this, inv_mul_cancel₀ (pow_ne_zero 2 hkS)]
    simp only [hl] at h1 ⊢
    have h1' : aI k z Y S * (((l / S : ℝ) : ℂ) * ((sbj l (k * S) : ℂ) + I * sby l (k * S)) -
        k * ((sbj (l + 1) (k * S) : ℂ) + I * sby (l + 1) (k * S))) -
        a' S * ((sbj l (k * S) : ℂ) + I * sby l (k * S)) = 0 :=
      (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hSc)
    linear_combination (-(I * k * ((sbj l (k * S) : ℂ) + I * sby l (k * S)))) * h2 +
      (-(I * k * (S : ℂ) ^ 2 * (sbj l (k * S) : ℂ))) * h1' +
      (-(aI k z Y S)) * hW' +
      (((k : ℂ) * S) ^ 2 * aI k z Y S * ((sbj (l + 1) (k * S) : ℂ) * sby l (k * S) -
        sbj l (k * S) * sby (l + 1) (k * S))) * I_sq
  have hβA : I * β = A * I ^ (l + 1) := by
    have h1 : Tendsto (fun S => eR k S * aI k z Y S) atTop
        (𝓝 (I * k * β * ((k : ℂ)⁻¹ * (-I) ^ (l + 1)))) := by
      refine ((Lh l).const_mul (I * k * β)).congr' ?_
      filter_upwards [eventually_ge_atTop R] with S hS
      rw [prop S hS]; ring
    have h2 := tendsto_nhds_unique La h1
    rw [h2]
    have h3 : (-I) ^ (l + 1) * I ^ (l + 1) = 1 := by
      rw [← mul_pow]; simp
    calc I * β = I * β * ((-I) ^ (l + 1) * I ^ (l + 1)) := by rw [h3, mul_one]
      _ = _ := by field_simp
  rw [prop R le_rfl]
  linear_combination (k * hl l (k * R)) * hβA

end PaperVerify.IM3

#print axioms PaperVerify.IM3.layer_formula
