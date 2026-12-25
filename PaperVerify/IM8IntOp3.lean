import PaperVerify.IM8IntOp2
import PaperVerify.IM8HSCompact

/-!
# Integral operators, part 3: Hilbert–Schmidt sums and compactness

For every Hilbert basis `b` of `L²(μ)`, `∑ₙ ‖V bₙ‖² ≤ ∫∫|k|² < ∞` (pointwise Bessel inequality, then integration
over `x`), so `V` is compact by `hs_basis_compact`.
-/

open MeasureTheory ENNReal Filter ComplexConjugate

namespace PaperVerify.IM8

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] {k : α × α → ℂ}

theorem enorm_rpow_two (a : ℂ) : ‖a‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]

theorem memLp_kx (hk : StronglyMeasurable k) {x : α}
    (hx : ∫⁻ z, ‖k (x, z)‖ₑ ^ (2 : ℝ) ∂μ < ∞) :
    MemLp (fun z => conj (k (x, z))) 2 μ := by
  have hm : StronglyMeasurable fun z => conj (k (x, z)) :=
    Complex.continuous_conj.comp_stronglyMeasurable (hk.comp_measurable measurable_prodMk_left)
  rw [memLp_iff_eLpNorm_of_pos (by norm_num), eLpNorm_two μ _ hm.aestronglyMeasurable]
  simp only [RCLike.eNorm_conj]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne

/-- Pointwise Bessel inequality: `∑ₙ |(V bₙ)(x)|² ≤ ∫|k(x,·)|²`. -/
theorem pointwise_bessel (hk : StronglyMeasurable k) (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) {x : α}
    (hx : ∫⁻ z, ‖k (x, z)‖ₑ ^ (2 : ℝ) ∂μ < ∞) :
    ∑' n, ‖Vfun μ k (b n) x‖ₑ ^ (2 : ℝ) ≤ ∫⁻ z, ‖k (x, z)‖ₑ ^ (2 : ℝ) ∂μ := by
  set hg := memLp_kx μ hk hx
  set g : Lp ℂ 2 μ := hg.toLp _
  have hinner : ∀ n, Vfun μ k (b n) x = inner ℂ g (b n) := by
    intro n
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hg] with z hz
    rw [hz, RCLike.inner_apply']
    simp
  have hnorm : ENNReal.ofReal (‖g‖ ^ 2) = ∫⁻ z, ‖k (x, z)‖ₑ ^ (2 : ℝ) ∂μ := by
    have hm : StronglyMeasurable fun z => conj (k (x, z)) :=
      Complex.continuous_conj.comp_stronglyMeasurable (hk.comp_measurable measurable_prodMk_left)
    rw [Lp.norm_toLp, eLpNorm_two μ _ hm.aestronglyMeasurable]
    simp only [RCLike.eNorm_conj]
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    simpa using hx.ne
  have hterm : ∀ n, ‖Vfun μ k (b n) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖inner ℂ (b n) g‖ ^ 2) := by
    intro n; rw [enorm_rpow_two, hinner, norm_inner_symm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (b.orthonormal.inner_products_summable (x := g)), ← hnorm]
  exact ENNReal.ofReal_le_ofReal (b.orthonormal.tsum_inner_products_le g)

theorem tsum_lintegral_le (hk : StronglyMeasurable k)
    (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) :
    ∑' n, ∫⁻ x, ‖Vfun μ k (b n) x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) := by
  have hmeas : Measurable fun p : α × α => ‖k p‖ₑ ^ (2 : ℝ) := hk.measurable.enorm.pow_const _
  rw [← lintegral_tsum (fun n =>
      ((Vf_stronglyMeasurable μ hk (Lp.stronglyMeasurable (b n))).measurable.enorm.pow_const
        _).aemeasurable),
    lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_kx_fin μ hk hK] with x hx
  exact pointwise_bessel μ hk b hx

theorem Vop_norm_sq (hk : StronglyMeasurable k)
    (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) (f : Lp ℂ 2 μ) :
    ‖Vop μ hk hK f‖ ^ (2 : ℝ) = (∫⁻ x, ‖Vfun μ k f x‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (Vop_apply_ae μ hk hK f),
    eLpNorm_two μ _ (Vf_stronglyMeasurable μ hk (Lp.stronglyMeasurable f)).aestronglyMeasurable,
    ENNReal.toReal_rpow, ← ENNReal.rpow_mul]
  norm_num

/-- The Hilbert–Schmidt sum `∑ₙ ‖V bₙ‖²` converges. -/
theorem Vop_hs_summable (hk : StronglyMeasurable k)
    (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) :
    Summable fun n => ‖Vop μ hk hK (b n)‖ ^ (2 : ℝ) := by
  simp_rw [Vop_norm_sq μ hk hK]
  exact ENNReal.summable_toReal (ne_top_of_le_ne_top hK (tsum_lintegral_le μ hk hK b))

/-- An integral operator with a square-integrable kernel is compact on `L²` (if `L²` has a countable Hilbert
basis). -/
theorem Vop_compact (hk : StronglyMeasurable k)
    (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) (b : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) :
    IsCompactOperator (Vop μ hk hK) :=
  hs_basis_compact b _ (Vop_hs_summable μ hk hK b)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Vop_compact
#print axioms PaperVerify.IM8.Vop_hs_summable
