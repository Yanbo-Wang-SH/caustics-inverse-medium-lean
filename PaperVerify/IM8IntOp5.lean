import PaperVerify.IM8IntOp4
import PaperVerify.IM8HSKernel

/-!
# The integral operator with the free Helmholtz kernel

Let `Φ(x,z) = e^{ik|x−z|}/(4π|x−z|)` (`k` real) and let `D ⊆ ℝ³` be measurable and bounded. Then
`∫_D∫_D |Φ|² < ∞`, and the integral operator on `L²(D)` with kernel `Φ` is a compact continuous linear operator.
(On the diagonal `x = z` the conventions of Lean give `Φ = 0`; this is a null set and plays no role.)
-/

open MeasureTheory ENNReal Filter Metric

namespace PaperVerify.IM8

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The free Helmholtz kernel (real points). -/
noncomputable def PhiK (kk : ℝ) (p : R3 × R3) : ℂ :=
  Complex.exp (((kk * ‖p.1 - p.2‖ : ℝ) : ℂ) * Complex.I) / ((4 * Real.pi * ‖p.1 - p.2‖ : ℝ) : ℂ)

theorem PhiK_measurable (kk : ℝ) : StronglyMeasurable (PhiK kk) := by
  have h1 : Continuous fun p : R3 × R3 => ‖p.1 - p.2‖ := by fun_prop
  have hn : Measurable fun p : R3 × R3 =>
      Complex.exp (((kk * ‖p.1 - p.2‖ : ℝ) : ℂ) * Complex.I) := by
    have : Continuous fun p : R3 × R3 =>
        Complex.exp (((kk * ‖p.1 - p.2‖ : ℝ) : ℂ) * Complex.I) := by fun_prop
    exact this.measurable
  have hd : Measurable fun p : R3 × R3 => ((4 * Real.pi * ‖p.1 - p.2‖ : ℝ) : ℂ) := by
    have : Continuous fun p : R3 × R3 => ((4 * Real.pi * ‖p.1 - p.2‖ : ℝ) : ℂ) := by fun_prop
    exact this.measurable
  exact (hn.div hd).stronglyMeasurable

theorem norm_PhiK_le (kk : ℝ) (p : R3 × R3) : ‖PhiK kk p‖ ≤ ‖p.1 - p.2‖ ^ (-1 : ℝ) := by
  set r := ‖p.1 - p.2‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hn : ‖PhiK kk p‖ = 1 / |4 * Real.pi * r| := by
    simp only [PhiK, norm_div, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, ← hr]
  rw [hn, Real.rpow_neg_one]
  rcases hr0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · rw [abs_of_pos (by positivity), one_div]
    apply inv_anti₀ hpos
    nlinarith [Real.pi_gt_three]

theorem enorm_PhiK_sq_le (kk : ℝ) (p : R3 × R3) :
    ‖PhiK kk p‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (‖p.1 - p.2‖ ^ (-2 : ℝ)) := by
  rw [enorm_rpow_two]
  apply ENNReal.ofReal_le_ofReal
  have h := norm_PhiK_le kk p
  have hrp : (‖p.1 - p.2‖ ^ (-1 : ℝ)) ^ 2 = ‖p.1 - p.2‖ ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  rw [← hrp]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem PhiK_L2_fin (kk : ℝ) {D : Set R3} (hDm : MeasurableSet D) {R : ℝ} (hD : D ⊆ ball 0 R) :
    ∫⁻ p, ‖PhiK kk p‖ₑ ^ (2 : ℝ) ∂((volume.restrict D).prod (volume.restrict D)) ≠ ∞ := by
  have hfin := hs_kernel_fin (volume : Measure R3) (by simp) (α := 2) (by norm_num)
    (by simp; norm_num) hDm hD
  refine ne_top_of_le_ne_top hfin ?_
  have hmeas : Measurable fun p : R3 × R3 => ‖PhiK kk p‖ₑ ^ (2 : ℝ) :=
    (PhiK_measurable kk).measurable.enorm.pow_const _
  rw [lintegral_prod _ hmeas.aemeasurable]
  exact lintegral_mono fun x => lintegral_mono fun z => enorm_PhiK_sq_le kk (x, z)

/-- The integral operator on `L²(D)` with kernel `Φ` is a compact continuous linear operator. -/
theorem lem_analytic_a (kk : ℝ) {D : Set R3} (hDm : MeasurableSet D) {R : ℝ}
    (hD : D ⊆ ball 0 R) :
    ∃ V : Lp ℂ 2 (volume.restrict D) →L[ℂ] Lp ℂ 2 (volume.restrict D),
      IsCompactOperator V ∧
      ∀ f, (V f : R3 → ℂ) =ᵐ[volume.restrict D]
        fun x => ∫ z, PhiK kk (x, z) * f z ∂(volume.restrict D) := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  refine ⟨Vop _ (PhiK_measurable kk) (PhiK_L2_fin kk hDm hD), ?_, fun f => Vop_apply_ae _ _ _ f⟩
  exact Vop_compact_sep _ _ _

end PaperVerify.IM8

#print axioms PaperVerify.IM8.lem_analytic_a
