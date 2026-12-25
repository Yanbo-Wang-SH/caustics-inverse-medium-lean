import Mathlib

/-!
# Integral operators with `L²` kernels, part 1: pointwise bounds and integrability

Let `μ` be σ-finite, `k : α × α → ℂ` strongly measurable, and `K = ∫⁻∫⁻ ‖k(x,z)‖² dμ(z)dμ(x) < ∞`. For `f : α → ℂ`
write `(Vf)(x) = ∫ k(x,z) f(z) dμ(z)`.
* `pointwise_bound`: `‖(Vf)(x)‖² ≤ (∫⁻‖k(x,·)‖²)·(∫⁻‖f‖²)` (Hölder/Cauchy–Schwarz, for every `x`).
* `lintegral_Vf_le`: `∫⁻‖Vf‖² ≤ K·∫⁻‖f‖²`.
* `Vf_stronglyMeasurable`: `Vf` is strongly measurable if `f` is.
-/

open MeasureTheory ENNReal

namespace PaperVerify.IM8

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ]

/-- The integral operator acting on functions. -/
noncomputable def Vfun (k : α × α → ℂ) (f : α → ℂ) (x : α) : ℂ := ∫ z, k (x, z) * f z ∂μ

theorem pointwise_bound {k : α × α → ℂ} (hk : StronglyMeasurable k) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) (x : α) :
    ‖Vfun μ k f x‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ z, ‖k (x, z)‖ₑ ^ (2 : ℝ) ∂μ) * ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ := by
  have h1 : ‖Vfun μ k f x‖ₑ ≤ ∫⁻ z, ‖k (x, z)‖ₑ * ‖f z‖ₑ ∂μ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    congr 1; funext z; rw [enorm_mul]
  have hkx : AEMeasurable (fun z => ‖k (x, z)‖ₑ) μ :=
    ((hk.comp_measurable measurable_prodMk_left).enorm).aemeasurable
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hkx hf.enorm
  have h3 : ‖Vfun μ k f x‖ₑ ≤ (∫⁻ z, ‖k (x, z)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
      (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := h1.trans h2
  calc ‖Vfun μ k f x‖ₑ ^ (2 : ℝ)
      ≤ ((∫⁻ z, ‖k (x, z)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h3 (by norm_num)
    _ = (∫⁻ z, ‖k (x, z)‖ₑ ^ (2 : ℝ) ∂μ) * ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

theorem Vf_stronglyMeasurable {k : α × α → ℂ} (hk : StronglyMeasurable k) {f : α → ℂ}
    (hf : StronglyMeasurable f) : StronglyMeasurable (Vfun μ k f) := by
  have : StronglyMeasurable fun p : α × α => k p * f p.2 := hk.mul (hf.comp_measurable measurable_snd)
  exact this.integral_prod_right'

theorem lintegral_Vf_le {k : α × α → ℂ} (hk : StronglyMeasurable k) {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖Vfun μ k f x‖ₑ ^ (2 : ℝ) ∂μ ≤
      (∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ)) * ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂μ := by
  have hmeas : Measurable fun p : α × α => ‖k p‖ₑ ^ (2 : ℝ) := hk.measurable.enorm.pow_const _
  rw [lintegral_prod _ hmeas.aemeasurable,
    ← lintegral_mul_const _ (hmeas.lintegral_prod_right' (ν := μ))]
  exact lintegral_mono fun x => pointwise_bound μ hk hf x

end PaperVerify.IM8

#print axioms PaperVerify.IM8.pointwise_bound
#print axioms PaperVerify.IM8.lintegral_Vf_le
#print axioms PaperVerify.IM8.Vf_stronglyMeasurable
