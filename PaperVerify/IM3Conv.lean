import PaperVerify.PDE.WKBMain
import PaperVerify.IM3Defs

/-!
# Regularity gain for the volume potential `Φ_k * h`

`PDE.contDiff_conv` maps `C^{n+1}` to `C^n`, which is not enough for the bootstrap in the
Lippmann–Schwinger equation. Here we prove:
* `continuous_conv_L2`: if `h ∈ L²` has bounded support, then `Φ_k * h` is continuous;
* `norm_conv_sq_le`: `|Φ_k * h(x)|² ≤ J ∫|h|²`, where `J` depends only on the radius of the support
  (uniform in `x` and `k`);
* `contDiff_one_conv`: if `h` is continuous with compact support, then `Φ_k * h ∈ C¹`;
* `contDiff_conv_succ`: if `h ∈ C^n_c`, then `Φ_k * h ∈ C^{n+1}`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Complex Function
open PaperVerify.PDE
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

lemma finE3 : Module.finrank ℝ E3 = 3 := by simp [E3, PaperVerify.IM8.E3]

/-! ## Convolution of a locally integrable kernel with a continuous compactly supported function -/

section Shift

variable {𝕜 : Type*} [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F]

/-- Integrable on every ball -/
def LocInt (K : E3 → F) : Prop := ∀ R : ℝ, IntegrableOn K (ball 0 R)

lemma exists_radius {h : E3 → 𝕜} (hhs : HasCompactSupport h) :
    ∃ ρ : ℝ, ∀ y, ρ ≤ ‖y‖ → h y = 0 := by
  obtain ⟨ρ, hρ⟩ := hhs.isCompact.isBounded.subset_ball (0 : E3)
  refine ⟨ρ, fun y hy => image_eq_zero_of_notMem_tsupport fun h' => ?_⟩
  have := mem_ball_zero_iff.1 (hρ h')
  linarith

lemma shift_eq {K : E3 → F} {h : E3 → 𝕜} {ρ R : ℝ} (hρ : ∀ y, ρ ≤ ‖y‖ → h y = 0) {x : E3}
    (hR : ρ + ‖x‖ ≤ R) (w : E3) : h (x + w) • K w = h (x + w) • (ball (0 : E3) R).indicator K w := by
  by_cases hw : w ∈ ball (0 : E3) R
  · rw [indicator_of_mem hw]
  · have h1 : R ≤ ‖w‖ := by simpa using hw
    have h2 : ‖w‖ ≤ ‖x + w‖ + ‖x‖ := by
      calc ‖w‖ = ‖(x + w) - x‖ := by simp
        _ ≤ _ := norm_sub_le _ _
    rw [hρ (x + w) (by linarith), zero_smul, zero_smul]

lemma shift_meas {K : E3 → F} (hK : LocInt K) {h : E3 → 𝕜} (hh : Continuous h) (x : E3) (R : ℝ) :
    AEStronglyMeasurable (fun w => h (x + w) • (ball (0 : E3) R).indicator K w) volume :=
  (hh.comp (continuous_const.add continuous_id)).aestronglyMeasurable.smul
    ((hK R).integrable_indicator measurableSet_ball).aestronglyMeasurable

lemma integrable_shift {K : E3 → F} (hK : LocInt K) {h : E3 → 𝕜} (hh : Continuous h)
    (hhs : HasCompactSupport h) (x : E3) : Integrable (fun w => h (x + w) • K w) := by
  obtain ⟨ρ, hρ⟩ := exists_radius hhs
  obtain ⟨M, hM⟩ := hh.bounded_above_of_compact_support hhs
  simp_rw [shift_eq (K := K) hρ (le_refl (ρ + ‖x‖))]
  refine Integrable.mono' (((hK (ρ + ‖x‖)).integrable_indicator measurableSet_ball).norm.const_mul M)
    (shift_meas hK hh x _) (Eventually.of_forall fun w => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

lemma continuous_shift {K : E3 → F} (hK : LocInt K) {h : E3 → 𝕜} (hh : Continuous h)
    (hhs : HasCompactSupport h) : Continuous fun x => ∫ w, h (x + w) • K w := by
  obtain ⟨ρ, hρ⟩ := exists_radius hhs
  obtain ⟨M, hM⟩ := hh.bounded_above_of_compact_support hhs
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  set R := ρ + (‖x0‖ + 1)
  have hx : ∀ x ∈ ball x0 1, ρ + ‖x‖ ≤ R := fun x hx => by
    have h1 : ‖x - x0‖ < 1 := by simpa [dist_eq_norm] using hx
    have h2 : ‖x‖ ≤ ‖x - x0‖ + ‖x0‖ := by
      calc ‖x‖ = ‖(x - x0) + x0‖ := by simp
        _ ≤ _ := norm_add_le _ _
    simp only [R]; linarith
  refine continuousAt_of_dominated
    (bound := fun w => M * ‖(ball (0 : E3) R).indicator K w‖) ?_ ?_
    (((hK R).integrable_indicator measurableSet_ball).norm.const_mul M) ?_
  · filter_upwards [ball_mem_nhds x0 one_pos] with x hxb
    exact (shift_meas hK hh x R).congr
      (Eventually.of_forall fun w => (shift_eq (K := K) hρ (hx x hxb) w).symm)
  · filter_upwards [ball_mem_nhds x0 one_pos] with x hxb
    refine Eventually.of_forall fun w => ?_
    rw [shift_eq (K := K) hρ (hx x hxb) w, norm_smul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · exact Eventually.of_forall fun w =>
      ((hh.comp (continuous_id.add continuous_const)).continuousAt).smul continuousAt_const

end Shift

/-! ## The kernels `Φ_k` and `∇Φ_k` are locally integrable -/

lemma locInt_fderiv_Phi (k : ℝ) : LocInt (fun w : E3 => -(fderiv ℝ (Phi k) w)) := by
  intro R
  have hae : ∀ᵐ w ∂(volume : Measure E3).restrict (ball 0 R), w ≠ 0 :=
    ae_restrict_of_ae (Measure.ae_ne volume 0)
  refine integrableOn_ball_of_norm_le_rpow (C := |k| * |R| + 1) (α := 2) (by rw [finE3]; norm_num)
    (by rw [finE3]; norm_num) ?_ (measurable_fderiv ℝ (Phi k)).neg.aestronglyMeasurable
  filter_upwards [hae, ae_restrict_mem measurableSet_ball] with w hw hwR
  have hr : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hR : ‖w‖ ≤ |R| := (mem_ball_zero_iff.1 hwR).le.trans (le_abs_self R)
  rw [norm_neg]
  refine (norm_fderiv_Phi_le k hw).trans ?_
  have e : ‖w‖ ^ (-2 : ℝ) = (‖w‖ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le]; norm_num
  rw [e]
  have e2 : (|k| + ‖w‖⁻¹) * (4 * Real.pi * ‖w‖)⁻¹ =
      (|k| * ‖w‖ + 1) * (4 * Real.pi)⁻¹ * (‖w‖ ^ 2)⁻¹ := by field_simp
  rw [e2]
  have h4 : (4 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
  have h5 : |k| * ‖w‖ + 1 ≤ |k| * |R| + 1 := by gcongr
  have h6 : 0 ≤ |k| * ‖w‖ + 1 := by positivity
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (|k| * ‖w‖ + 1) * (4 * Real.pi)⁻¹ ≤ (|k| * ‖w‖ + 1) * 1 :=
        mul_le_mul_of_nonneg_left h4 h6
    _ ≤ _ := by linarith

lemma LocInt.apply {K : E3 → E3 →L[ℝ] ℂ} (hK : LocInt K) (v : E3) : LocInt fun w => K w v :=
  fun R => (ContinuousLinearMap.apply ℝ ℂ v).integrable_comp (hK R)

lemma LocInt.norm' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : E3 → F}
    (hK : LocInt K) : LocInt fun w => ‖K w‖ := fun R => (hK R).norm

/-! ## If `h` is continuous with compact support, then `Φ_k * h ∈ C¹` -/

/-- The derivative of `Φ_k * h`, with the derivative falling on the kernel -/
noncomputable def dconv (k : ℝ) (h : E3 → ℂ) (x : E3) : E3 →L[ℝ] ℂ :=
  ∫ w, h (x + w) • (-(fderiv ℝ (Phi k) w))

lemma continuous_dconv (k : ℝ) {h : E3 → ℂ} (hh : Continuous h) (hhs : HasCompactSupport h) :
    Continuous (dconv k h) := continuous_shift (locInt_fderiv_Phi k) hh hhs

lemma dconv_apply (k : ℝ) {h : E3 → ℂ} (hh : Continuous h) (hhs : HasCompactSupport h)
    (x v : E3) : dconv k h x v = ∫ y, -(fderiv ℝ (Phi k) (y - x) v) * h y := by
  rw [dconv, ContinuousLinearMap.integral_apply (integrable_shift (locInt_fderiv_Phi k) hh hhs x)]
  rw [← integral_add_left_eq_self (μ := (volume : Measure E3))
    (fun y => -(fderiv ℝ (Phi k) (y - x) v) * h y) x]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp [mul_comm]

/-- At points off the line: the Newton–Leibniz formula for the kernel along a segment -/
lemma Phi_segment (k : ℝ) {z v : E3} (hz : z ∉ Submodule.span ℝ {v}) :
    Phi k (z - v) - Phi k z = ∫ s in (0:ℝ)..1, -(fderiv ℝ (Phi k) (z - s • v) v) := by
  have hne : ∀ s : ℝ, z - s • v ≠ 0 := fun s h0 => hz (by
    rw [sub_eq_zero.1 h0]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  have hd : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => Phi k (z - s • v))
      (-(fderiv ℝ (Phi k) (z - s • v) v)) s := fun s _ => by
    have h1 : HasDerivAt (fun s : ℝ => z - s • v) (-v) s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_sub z
    have h2 := (differentiableAt_Phi k (hne s)).hasFDerivAt.comp_hasDerivAt s h1
    rw [map_neg] at h2
    exact h2
  have hc : Continuous fun s : ℝ => -(fderiv ℝ (Phi k) (z - s • v) v) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have h1 : ContinuousAt (fderiv ℝ (Phi (E := E3) k)) (z - s • v) :=
      ((Phi_contDiffAt k (hne s)).fderiv_right (m := 1) (by norm_num)).continuousAt
    have h2 : ContinuousAt (fun s : ℝ => z - s • v) s := by fun_prop
    exact ((ContinuousAt.comp (f := fun s : ℝ => z - s • v) h1 h2).clm_apply
      continuousAt_const).neg
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [this]; simp

lemma ae_notMem_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
    [ν.IsAddHaarMeasure] (S : Submodule ℝ E) (hS : S ≠ ⊤) (x : E) : ∀ᵐ y ∂ν, y - x ∉ S := by
  have h0 := Measure.addHaar_submodule ν S hS
  have h1 : ∀ᵐ w ∂ν, w ∉ (S : Set E) := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 := (measurePreserving_sub_right ν x).quasiMeasurePreserving.tendsto_ae
  exact h2.eventually h1

lemma span_ne_top (v : E3) : Submodule.span ℝ ({v} : Set E3) ≠ ⊤ := fun h => by
  have h1 : finrank ℝ (Submodule.span ℝ ({v} : Set E3)) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({v} : Set E3)
  rw [h, finrank_top, finE3] at h1
  omega

lemma ae_notMem_line (x v : E3) : ∀ᵐ y : E3, y - x ∉ Submodule.span ℝ ({v} : Set E3) :=
  ae_notMem_sub volume _ (span_ne_top v) x

/-- Newton–Leibniz: `(Φ_k*h)(x+v) − (Φ_k*h)(x) = ∫₀¹ D(Φ_k*h)(x+sv) v ds` -/
lemma conv_add_sub (k : ℝ) {h : E3 → ℂ} (hh : Continuous h) (hhs : HasCompactSupport h)
    (x v : E3) :
    conv k h (x + v) - conv k h x = ∫ s in (0:ℝ)..1, dconv k h (x + s • v) v := by
  set K : E3 → ℂ := fun w => -(fderiv ℝ (Phi k) w v) with hKdef
  have hK : LocInt K := (locInt_fderiv_Phi k).apply v
  have hKm : Measurable K := (measurable_fderiv_apply_const ℝ (Phi k) v).neg
  set g : ℝ → E3 → ℂ := fun s y => K (y - (x + s • v)) * h y with hg
  have hgs : ∀ s, Integrable (g s) := fun s => by
    have := (integrable_shift hK hh hhs (x + s • v)).comp_sub_right (x + s • v)
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp [hg, mul_comm]
  have hgm : AEStronglyMeasurable (uncurry g) ((volume.restrict (uIoc (0:ℝ) 1)).prod volume) := by
    have h1 : Measurable fun p : ℝ × E3 => p.2 - (x + p.1 • v) := by
      have : Continuous fun p : ℝ × E3 => p.2 - (x + p.1 • v) := by fun_prop
      exact this.measurable
    exact ((hKm.comp h1).mul (hh.measurable.comp measurable_snd)).aestronglyMeasurable
  have hgi : Integrable (uncurry g) ((volume.restrict (uIoc (0:ℝ) 1)).prod volume) := by
    refine (integrable_prod_iff hgm).2 ⟨Eventually.of_forall hgs, ?_⟩
    have hc : Continuous fun z => ∫ w, ‖h (z + w)‖ • ‖K w‖ :=
      continuous_shift (𝕜 := ℝ) (h := fun y => ‖h y‖) hK.norm' hh.norm hhs.norm
    have hc2 : Continuous fun s : ℝ => ∫ w, ‖h ((x + s • v) + w)‖ • ‖K w‖ :=
      hc.comp (by fun_prop : Continuous fun s : ℝ => x + s • v)
    have h3 : IntegrableOn (fun s : ℝ => ∫ w, ‖h ((x + s • v) + w)‖ • ‖K w‖) (uIoc (0:ℝ) 1) := by
      rw [uIoc_of_le zero_le_one]
      exact hc2.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine h3.congr (Eventually.of_forall fun s => ?_)
    show _ = ∫ y, ‖g s y‖
    rw [← integral_add_left_eq_self (μ := (volume : Measure E3)) (fun y => ‖g s y‖) (x + s • v)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [hg, mul_comm]
  have hswap := intervalIntegral_integral_swap hgi
  have hL : ∀ s : ℝ, dconv k h (x + s • v) v = ∫ y, g s y := fun s =>
    dconv_apply k hh hhs (x + s • v) v
  simp_rw [hL]
  rw [hswap]
  unfold conv
  rw [← integral_sub (integrable_conv_integrand' finE3 k hh hhs (x + v))
    (integrable_conv_integrand' finE3 k hh hhs x)]
  refine integral_congr_ae ?_
  filter_upwards [ae_notMem_line x v] with y hy
  have h1 := Phi_segment k hy
  have e : ∀ s : ℝ, y - (x + s • v) = y - x - s • v := fun s => by abel
  simp only [hg, hKdef, e]
  rw [intervalIntegral.integral_mul_const, ← h1, sub_mul, sub_sub]

/-- **If `h` is continuous with compact support, then `Φ_k * h` is differentiable, with the derivative
falling on the kernel** -/
theorem hasFDerivAt_conv_cont (k : ℝ) {h : E3 → ℂ} (hh : Continuous h)
    (hhs : HasCompactSupport h) (x : E3) : HasFDerivAt (conv k h) (dconv k h x) x := by
  have hD := continuous_dconv k hh hhs
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 (hD.continuousAt (x := x)) ε hε
  filter_upwards [ball_mem_nhds (0 : E3) hδ] with v hv
  have hv' : ‖v‖ < δ := by simpa using hv
  have hc : Continuous fun s : ℝ => dconv k h (x + s • v) v :=
    (hD.comp (by fun_prop : Continuous fun s : ℝ => x + s • v)).clm_apply continuous_const
  have e : conv k h (x + v) - conv k h x - dconv k h x v =
      ∫ s in (0:ℝ)..1, (dconv k h (x + s • v) v - dconv k h x v) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), conv_add_sub k hh hhs]
    simp
  rw [e]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := ε * ‖v‖)
    (f := fun s : ℝ => dconv k h (x + s • v) v - dconv k h x v) (fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      rw [← ContinuousLinearMap.sub_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 : dist (x + s • v) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
        nlinarith [norm_nonneg v, hs.2]
      have := H h1
      rw [dist_eq_norm] at this
      exact this.le)
  simpa using this

theorem contDiff_one_conv (k : ℝ) {h : E3 → ℂ} (hh : Continuous h) (hhs : HasCompactSupport h) :
    ContDiff ℝ 1 (conv k h) :=
  contDiff_one_iff_hasFDerivAt.2
    ⟨dconv k h, continuous_dconv k hh hhs, hasFDerivAt_conv_cont k hh hhs⟩

/-- **`h ∈ C^n_c ⇒ Φ_k * h ∈ C^{n+1}`** -/
theorem contDiff_conv_succ (k : ℝ) (n : ℕ) : ∀ {h : E3 → ℂ}, ContDiff ℝ n h →
    HasCompactSupport h → ContDiff ℝ (n + 1 : ℕ) (conv k h) := by
  induction n with
  | zero =>
    intro h hh hhs
    simpa using contDiff_one_conv k hh.continuous hhs
  | succ n ih =>
    intro h hh hhs
    have hh1 : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast (by omega : 1 ≤ n + 1))
    rw [show ((n + 1 + 1 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : WithTop ℕ∞) + 1 by push_cast; rfl]
    refine contDiff_succ_iff_fderiv_apply.2
      ⟨fun x => (hasFDerivAt_conv finE3 k hh1 hhs x).differentiableAt, by simp, fun v => ?_⟩
    have e : (fun x => fderiv ℝ (conv k h) x v) = conv k (fun y => fderiv ℝ h y v) :=
      funext fun x => fderiv_conv_apply finE3 k hh1 hhs x v
    rw [e]
    refine ih ?_ (hasCompactSupport_fderiv_apply hhs v)
    exact (hh.fderiv_right (m := (n : WithTop ℕ∞)) (by push_cast; rfl)).clm_apply contDiff_const

theorem contDiff_infty_conv (k : ℝ) {h : E3 → ℂ} (hh : ContDiff ℝ ∞ h)
    (hhs : HasCompactSupport h) : ContDiff ℝ ∞ (conv k h) :=
  contDiff_infty.2 fun n => (contDiff_conv_succ k n (contDiff_infty.1 hh n) hhs).of_le
    (by exact_mod_cast Nat.le_succ n)

/-! ## `L²` sources -/

/-- `∫_{B₁}|Φ|² + |B_ρ|` -/
noncomputable def Jc (ρ : ℝ) : ℝ :=
  (∫ w in ball (0 : E3) 1, ((4 * Real.pi * ‖w‖)⁻¹) ^ 2) + volume.real (ball (0 : E3) ρ)

lemma Jc_nonneg (ρ : ℝ) : 0 ≤ Jc ρ :=
  add_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ => by positivity) measureReal_nonneg

noncomputable def qk (k ρ : ℝ) (x y : E3) : ℝ :=
  ((ball x 1).indicator (fun y => ‖Phi k (y - x)‖) y) ^ 2 + (ball (0 : E3) ρ).indicator 1 y

lemma qk_nonneg (k ρ : ℝ) (x y : E3) : 0 ≤ qk k ρ x y :=
  add_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)

lemma integrable_ind (ρ : ℝ) :
    Integrable (fun y : E3 => (ball (0 : E3) ρ).indicator (1 : E3 → ℝ) y) :=
  (integrableOn_const (C := (1:ℝ)) measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

lemma integrable_qk (k ρ : ℝ) (x : E3) : Integrable (qk k ρ x) :=
  (integrable_Phi_sq_translate finE3 k 1 x).add (integrable_ind ρ)

lemma integral_qk (k ρ : ℝ) (x : E3) : ∫ y, qk k ρ x y = Jc ρ := by
  unfold qk
  rw [integral_add (integrable_Phi_sq_translate finE3 k 1 x) (integrable_ind ρ), Phi_sq_translate,
    integral_indicator_one measurableSet_ball, Jc]

lemma norm_Phi_le_sqrt (k : ℝ) {ρ : ℝ} (x : E3) {y : E3} (hy : ‖y‖ < ρ) :
    ‖Phi k (y - x)‖ ≤ Real.sqrt (qk k ρ x y) := by
  apply Real.le_sqrt_of_sq_le
  have h1 : (ball (0 : E3) ρ).indicator (1 : E3 → ℝ) y = 1 :=
    indicator_of_mem (mem_ball_zero_iff.2 hy) _
  rw [qk, h1]
  by_cases hb : y ∈ ball x 1
  · rw [indicator_of_mem hb]; linarith
  · have h2 : 1 ≤ ‖y - x‖ := by simpa [dist_eq_norm] using hb
    have h3 : ‖Phi k (y - x)‖ ≤ 1 := by
      rw [norm_Phi]
      exact inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
    have := sq_nonneg ((ball x 1).indicator (fun y => ‖Phi k (y - x)‖) y)
    nlinarith [norm_nonneg (Phi k (y - x))]

lemma norm_integrand_le (k : ℝ) {ρ : ℝ} {g : E3 → ℂ} (hg0 : ∀ y, ρ ≤ ‖y‖ → g y = 0) (x y : E3) :
    ‖Phi k (y - x) * g y‖ ≤ Real.sqrt (qk k ρ x y) * ‖g y‖ := by
  rcases lt_or_ge ‖y‖ ρ with hy | hy
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_Phi_le_sqrt k x hy) (norm_nonneg _)
  · simp [hg0 y hy]

/-- A Cauchy–Schwarz bound uniform in `x` -/
theorem norm_conv_sq_le (k : ℝ) {ρ : ℝ} {g : E3 → ℂ} (hg : MemLp g 2)
    (hg0 : ∀ y, ρ ≤ ‖y‖ → g y = 0) (x : E3) :
    ‖conv k g x‖ ^ 2 ≤ Jc ρ * ∫ y, ‖g y‖ ^ 2 := by
  have hs : ∀ y, Real.sqrt (qk k ρ x y) ^ 2 = qk k ρ x y := fun y =>
    Real.sq_sqrt (qk_nonneg k ρ x y)
  have := norm_integral_sq_le (μ := (volume : Measure E3)) (norm_integrand_le k hg0 x)
    (by simp_rw [hs]; exact integrable_qk k ρ x) ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg)
  simp_rw [hs] at this
  rwa [integral_qk] at this

lemma integrable_conv_L2 (k : ℝ) {ρ : ℝ} {g : E3 → ℂ} (hg : MemLp g 2)
    (hg0 : ∀ y, ρ ≤ ‖y‖ → g y = 0) (x : E3) : Integrable fun y => Phi k (y - x) * g y := by
  have hi : Integrable fun y => (qk k ρ x y + ‖g y‖ ^ 2) / 2 :=
    ((integrable_qk k ρ x).add ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg)).div_const 2
  refine hi.mono' (((measurable_Phi k).comp
    (measurable_id.sub_const x)).aestronglyMeasurable.mul hg.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  refine (norm_integrand_le k hg0 x y).trans ?_
  have hs := Real.sq_sqrt (qk_nonneg k ρ x y)
  nlinarith [sq_nonneg (Real.sqrt (qk k ρ x y) - ‖g y‖)]

lemma conv_sub_L2 (k : ℝ) {ρ : ℝ} {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2)
    (hf0 : ∀ y, ρ ≤ ‖y‖ → f y = 0) (hg0 : ∀ y, ρ ≤ ‖y‖ → g y = 0) (x : E3) :
    conv k (fun y => f y - g y) x = conv k f x - conv k g x := by
  unfold conv
  rw [← integral_sub (integrable_conv_L2 k hf hf0 x) (integrable_conv_L2 k hg hg0 x)]
  simp_rw [mul_sub]

/-- A continuous cutoff -/
noncomputable def chi (ρ : ℝ) (y : E3) : ℝ := max 0 (min 1 (ρ + 1 - ‖y‖))

lemma continuous_chi (ρ : ℝ) : Continuous (chi ρ) := by unfold chi; fun_prop

lemma chi_one {ρ : ℝ} {y : E3} (hy : ‖y‖ ≤ ρ) : chi ρ y = 1 := by
  rw [chi, min_eq_left (by linarith), max_eq_right zero_le_one]

lemma chi_zero {ρ : ℝ} {y : E3} (hy : ρ + 1 ≤ ‖y‖) : chi ρ y = 0 := by
  rw [chi, max_eq_left ((min_le_right _ _).trans (by linarith))]

lemma chi_abs_le (ρ : ℝ) (y : E3) : |chi ρ y| ≤ 1 := by
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

/-- **If `h ∈ L²` has bounded support, then `Φ_k * h` is continuous** -/
theorem continuous_conv_L2 (k : ℝ) {ρ : ℝ} {h : E3 → ℂ} (hh : MemLp h 2)
    (hh0 : ∀ y, ρ ≤ ‖y‖ → h y = 0) : Continuous (conv k h) := by
  have hh0' : ∀ y, ρ + 1 ≤ ‖y‖ → h y = 0 := fun y hy => hh0 y (by linarith)
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  set J := Jc (ρ + 1) with hJ
  have hJ0 : 0 ≤ J := Jc_nonneg _
  have hη : 0 < ε ^ 2 / (2 * (J + 1)) := by positivity
  have hh' : MemLp h (ENNReal.ofReal 2) := by simpa using hh
  obtain ⟨g, hgs, hgε, hgc, hgL⟩ :=
    hh'.exists_hasCompactSupport_integral_rpow_sub_le two_pos hη
  have hgL2 : MemLp g 2 := by simpa using hgL
  set g' : E3 → ℂ := fun y => (chi ρ y : ℂ) * g y with hg'
  have hg'c : Continuous g' := (continuous_ofReal.comp (continuous_chi ρ)).mul hgc
  have hg'0 : ∀ y, ρ + 1 ≤ ‖y‖ → g' y = 0 := fun y hy => by simp [hg', chi_zero hy]
  have hg's : HasCompactSupport g' := hgs.mul_left
  have hg'L : MemLp g' 2 := hg'c.memLp_of_hasCompactSupport hg's
  have hle : ∀ y, ‖h y - g' y‖ ≤ ‖h y - g y‖ := fun y => by
    rcases le_total ‖y‖ ρ with hy | hy
    · simp [hg', chi_one hy]
    · rw [hh0 y hy, zero_sub, zero_sub, norm_neg, norm_neg, hg', norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (chi_abs_le ρ y)
  refine ⟨conv k g', (contDiff_one_conv k hg'c hg's).continuous, fun x => hεu ?_⟩
  rw [dist_eq_norm, ← conv_sub_L2 k hh hg'L hh0' hg'0 x]
  have hd0 : ∀ y, ρ + 1 ≤ ‖y‖ → h y - g' y = 0 := fun y hy => by rw [hh0' y hy, hg'0 y hy, sub_zero]
  have h1 := norm_conv_sq_le k (hh.sub hg'L) hd0 x
  have h2 : ∫ y, ‖h y - g' y‖ ^ 2 ≤ ε ^ 2 / (2 * (J + 1)) := by
    refine le_trans ?_ hgε
    have hi : Integrable fun y => ‖h y - g y‖ ^ (2:ℝ) := by
      have := (memLp_two_iff_integrable_sq_norm (hh.sub hgL2).aestronglyMeasurable).1 (hh.sub hgL2)
      simpa using this
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _) hi
      (Eventually.of_forall fun y => ?_)
    have := pow_le_pow_left₀ (norm_nonneg _) (hle y) 2
    simpa using this
  have h3 : ‖conv k (fun y => h y - g' y) x‖ ^ 2 < ε ^ 2 := by
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 hJ0)).trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hε]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h3

end PaperVerify.IM3

#print axioms PaperVerify.IM3.contDiff_conv_succ
#print axioms PaperVerify.IM3.continuous_conv_L2
