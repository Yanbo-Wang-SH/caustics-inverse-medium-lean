import Mathlib

/-!
# Hilbert–Schmidt bound for weakly singular kernels

Let `E` be finite-dimensional, `μ` a Haar measure, `0 ≤ α < dim E`, and `D ⊆ B(0,R)` measurable. Then
`∫⁻_D ∫⁻_D ‖x−z‖^{−α} dμ(z) dμ(x) < ∞`. With `E = ℝ³`, `α = 2` and `|Φ(x−z)|² ≤ C|x−z|^{−2}` this is the
integrability needed to show that the volume potential is a Hilbert–Schmidt operator (for the step from the
kernel to a compact operator see `IM8IntOp3`).
-/

open MeasureTheory Metric Set

namespace PaperVerify.IM8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem ball_rpow_fin (hd : 1 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < Module.finrank ℝ E) (r : ℝ) :
    ∫⁻ w in ball (0 : E) r, ENNReal.ofReal (‖w‖ ^ (-α)) ∂μ ≠ ⊤ := by
  have hmeas : Measurable fun w : E => ‖w‖ ^ (-α) := measurable_norm.pow_const _
  have hint : IntegrableOn (fun w : E => ‖w‖ ^ (-α)) (ball 0 r) μ := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) hd hα (ae_of_all _ fun w => ?_)
      hmeas.aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  exact (Integrable.lintegral_lt_top hint).ne

theorem hs_kernel_fin (hd : 1 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < Module.finrank ℝ E) {D : Set E} {R : ℝ} (hDm : MeasurableSet D) (hD : D ⊆ ball 0 R) :
    ∫⁻ x in D, ∫⁻ z in D, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ∂μ ≠ ⊤ := by
  set g : E → ENNReal := fun w => ENNReal.ofReal (‖w‖ ^ (-α)) with hg
  have hgm : Measurable g := (measurable_norm.pow_const _).ennreal_ofReal
  set K := ∫⁻ w in ball (0 : E) (2 * R), g w ∂μ with hK
  have hKfin : K ≠ ⊤ := ball_rpow_fin μ hd hα0 hα (2 * R)
  have inner : ∀ x ∈ D, ∫⁻ z in D, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ ≤ K := by
    intro x hx
    have hxR : ‖x‖ < R := mem_ball_zero_iff.mp (hD hx)
    calc ∫⁻ z in D, ENNReal.ofReal (‖x - z‖ ^ (-α)) ∂μ
        ≤ ∫⁻ z in D, (ball (0 : E) (2 * R)).indicator g (z - x) ∂μ := by
          refine setLIntegral_mono' hDm fun z hz => ?_
          have hzR : ‖z‖ < R := mem_ball_zero_iff.mp (hD hz)
          have hin : z - x ∈ ball (0 : E) (2 * R) := by
            rw [mem_ball_zero_iff]
            calc ‖z - x‖ ≤ ‖z‖ + ‖x‖ := norm_sub_le _ _
              _ < 2 * R := by linarith
          rw [indicator_of_mem hin, hg, norm_sub_rev]
      _ ≤ ∫⁻ z, (ball (0 : E) (2 * R)).indicator g (z - x) ∂μ := setLIntegral_le_lintegral _ _
      _ = ∫⁻ w, (ball (0 : E) (2 * R)).indicator g w ∂μ :=
          lintegral_sub_right_eq_self _ x
      _ = K := lintegral_indicator measurableSet_ball _
  have hDfin : μ D ≠ ⊤ := (measure_mono hD |>.trans_lt measure_ball_lt_top).ne
  refine ne_top_of_le_ne_top (b := ∫⁻ _x in D, K ∂μ) ?_ ?_
  · rw [setLIntegral_const]; exact ENNReal.mul_ne_top hKfin hDfin
  · exact setLIntegral_mono' hDm fun x hx => inner x hx

end PaperVerify.IM8

#print axioms PaperVerify.IM8.ball_rpow_fin
#print axioms PaperVerify.IM8.hs_kernel_fin
