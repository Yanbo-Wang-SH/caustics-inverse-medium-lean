import PaperVerify.IM8IntOp

/-!
# Integral operators, part 2: `V : L²(μ) →L L²(μ)` with `‖V‖ ≤ K^{1/2}`

Let `K = ∫⁻∫⁻‖k‖² < ∞`. We construct `Vop μ k hk hK : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` with `(Vf)(x) = ∫ k(x,z)f(z)dμ(z)`
almost everywhere, and prove `‖Vf‖ ≤ K^{1/2}‖f‖`.
-/

open MeasureTheory ENNReal Filter

namespace PaperVerify.IM8

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]
variable {k : α × α → ℂ}

theorem ae_kx_fin (hk : StronglyMeasurable k) (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) : ∀ᵐ x ∂μ, ∫⁻ z, ‖k (x, z)‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
  have hmeas : Measurable fun p : α × α => ‖k p‖ₑ ^ (2 : ℝ) := hk.measurable.enorm.pow_const _
  rw [lintegral_prod _ hmeas.aemeasurable] at hK
  exact ae_lt_top (hmeas.lintegral_prod_right' (ν := μ)) hK

theorem eLpNorm_two (g : α → ℂ) (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ofNat_ne_top hg]
  norm_num

theorem lint_f2 (f : Lp ℂ 2 μ) : ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ ≠ ∞ := by
  have h := Lp.eLpNorm_lt_top f
  rw [eLpNorm_two μ _ (Lp.aestronglyMeasurable f)] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h |>.ne

theorem memLp_Vf (hk : StronglyMeasurable k) (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) (f : Lp ℂ 2 μ) : MemLp (Vfun μ k f) 2 μ := by
  rw [memLp_iff_eLpNorm_of_pos (by norm_num)]
  · rw [eLpNorm_two μ _ (Vf_stronglyMeasurable μ hk (Lp.stronglyMeasurable f)).aestronglyMeasurable]
    have h := lintegral_Vf_le μ hk (Lp.aestronglyMeasurable f)
    have hfin : ∫⁻ x, ‖Vfun μ k f x‖ₑ ^ (2 : ℝ) ∂μ < ∞ :=
      lt_of_le_of_lt h (ENNReal.mul_lt_top hK.lt_top (lint_f2 μ f).lt_top)
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne

theorem integrable_kf (hk : StronglyMeasurable k) {x : α} (hx : ∫⁻ z, ‖k (x, z)‖ₑ ^ (2 : ℝ) ∂μ < ∞) (f : Lp ℂ 2 μ) :
    Integrable (fun z => k (x, z) * f z) μ := by
  refine ⟨((hk.comp_measurable measurable_prodMk_left).aestronglyMeasurable).mul
    (Lp.aestronglyMeasurable f), ?_⟩
  show ∫⁻ z, ‖k (x, z) * f z‖ₑ ∂μ < ∞
  have hkx : AEMeasurable (fun z => ‖k (x, z)‖ₑ) μ :=
    ((hk.comp_measurable measurable_prodMk_left).measurable.enorm).aemeasurable
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hkx
    (Lp.aestronglyMeasurable f).eNorm
  have e : (fun z => ‖k (x, z) * f z‖ₑ) = (fun z => ‖k (x, z)‖ₑ) * fun z => ‖f z‖ₑ := by
    funext z; simp [eNorm_mul]
  rw [e]
  refine lt_of_le_of_lt h2 (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lint_f2 μ f)

theorem Vfun_add (hk : StronglyMeasurable k) (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) (f g : Lp ℂ 2 μ) :
    Vfun μ k (⇑(f + g)) =ᵐ[μ] Vfun μ k f + Vfun μ k g := by
  filter_upwards [ae_kx_fin μ hk hK] with x hx
  simp only [Vfun, Pi.add_apply]
  rw [← integral_add (integrable_kf μ hk hx f) (integrable_kf μ hk hx g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with z hz
  rw [hz, Pi.add_apply, mul_add]

theorem Vfun_smul (c : ℂ) (f : Lp ℂ 2 μ) :
    Vfun μ k (⇑(c • f)) = c • Vfun μ k f := by
  funext x
  simp only [Vfun, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with z hz
  rw [hz, Pi.smul_apply, smul_eq_mul]; ring

/-- The integral operator as a linear map on `L²`. -/
noncomputable def VopL (hk : StronglyMeasurable k) (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (memLp_Vf μ hk hK f).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Vfun_add μ hk hK f g)
  map_smul' c f := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (by rw [Vfun_smul])

theorem VopL_norm_le (hk : StronglyMeasurable k) (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) (f : Lp ℂ 2 μ) :
    ‖VopL μ hk hK f‖ ≤ ((∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / (2 : ℝ))).toReal * ‖f‖ := by
  show ‖(memLp_Vf μ hk hK f).toLp _‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK) (Lp.eLpNorm_ne_top f)
  · rw [eLpNorm_two μ _ (Vf_stronglyMeasurable μ hk (Lp.stronglyMeasurable f)).aestronglyMeasurable,
      eLpNorm_two μ _ (Lp.aestronglyMeasurable f), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow (lintegral_Vf_le μ hk (Lp.aestronglyMeasurable f)) (by norm_num)

/-- The integral operator `V : L² →L L²`. -/
noncomputable def Vop (hk : StronglyMeasurable k) (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous (VopL μ hk hK)
    ((∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)) ^ (1 / (2 : ℝ))).toReal (VopL_norm_le μ hk hK)

theorem Vop_apply_ae (hk : StronglyMeasurable k) (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) (f : Lp ℂ 2 μ) : (Vop μ hk hK f : α → ℂ) =ᵐ[μ] Vfun μ k f :=
  MemLp.coeFn_toLp (memLp_Vf μ hk hK f)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Vop_apply_ae
