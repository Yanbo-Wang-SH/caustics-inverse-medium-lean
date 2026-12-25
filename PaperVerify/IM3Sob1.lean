import PaperVerify.IM3Strip1
import PaperVerify.PDE.Divergence
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The Sobolev embedding `H² ⊂ C⁰` in dimension three (on balls, a priori estimates for smooth functions)

* `sob_cs`: if `g` is smooth with support in `B_R`, then `σ(S²)|g(0)| ≤ ((J+1)/2)·M` provided that
  `∫_{B_R} ‖D²g‖² ≤ M²`, where `J = ∫_{B_R}|h|⁻²`. Proof: along every ray `g(0) = ∫₀^∞ r·(d²/dr²)g(rω) dr`;
  integration over `ω` and polar coordinates (`PDE.polar_integral`) give
  `σ(S²)g(0) = ∫ |h|⁻¹ D²g(h)(ĥ,ĥ) dh`, and then the Cauchy–Schwarz inequality is used.
* `sob_sc`: for a smooth scalar `f`, `|f(x)| ≤ K·M` provided that `∫_{B(x,R)} Σ_{j≤2}‖D^j f‖² ≤ M²`; `K` depends
  only on `R`.
* **`sob_iter`**: vector-valued functions and any order: `‖D^i f(x)‖ ≤ K·M` provided that
  `∫_{B(x,R)} Σ_{j≤2}‖D^{i+j} f‖² ≤ M²`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

lemma cont_int {φ : E3 → ℝ} (hφ : Continuous φ) (c : E3) (R : ℝ) : IntegrableOn φ (ball c R) :=
  (hφ.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall

lemma iter_cont {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E3 → G}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) : Continuous fun y => ‖iteratedFDeriv ℝ j f y‖ :=
  (hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast le_top)).norm

/-- `J = ∫_{B_R} |h|⁻²` -/
noncomputable def Jsob (R : ℝ) : ℝ := ∫ h in ball (0 : E3) R, (‖h‖⁻¹) ^ 2

lemma inv_sq_int (R : ℝ) : IntegrableOn (fun h : E3 => (‖h‖⁻¹) ^ 2) (ball (0 : E3) R) := by
  have h3 : Module.finrank ℝ E3 = 3 := by simp
  have h1 : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • (y⁻¹) ^ 2) (Ioo 0 R) := by
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 R) :=
      (continuous_const.integrableOn_Icc (a := (0:ℝ)) (b := R)).mono_set Ioo_subset_Icc_self
    refine hc.congr_fun (fun y hy => ?_) measurableSet_Ioo
    have hy0 : y ≠ 0 := hy.1.ne'
    rw [h3, smul_eq_mul]
    show (1 : ℝ) = y ^ 2 * (y⁻¹) ^ 2
    field_simp
  exact (integrableOn_fun_norm_addHaar (μ := (volume : Measure E3))
    (f := fun y : ℝ => (y⁻¹) ^ 2)).2 h1

lemma Jsob_nonneg (R : ℝ) : 0 ≤ Jsob R := integral_nonneg fun _ => sq_nonneg _

set_option maxHeartbeats 1600000 in
/-- The value at the origin of a compactly supported scalar function -/
lemma sob_cs {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) {R : ℝ} (hR : 0 < R)
    (h0 : ∀ y, R ≤ ‖y‖ → g y = 0) {M : ℝ} (hM : 0 ≤ M)
    (hI : ∫ h in ball (0 : E3) R, ‖iteratedFDeriv ℝ 2 g h‖ ^ 2 ≤ M ^ 2) :
    sigma2.real univ * |g 0| ≤ (Jsob R + 1) / 2 * M := by
  have d1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by exact_mod_cast le_top)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ g)) :=
    (d1.fderiv_right (m := ∞) (by exact_mod_cast le_top)).continuous
  have hn2 : ∀ y, ‖fderiv ℝ (fderiv ℝ g) y‖ = ‖iteratedFDeriv ℝ 2 g y‖ := fun y => by
    rw [← norm_iteratedFDeriv_one]
    exact norm_iteratedFDeriv_fderiv
  have hfd0 : ∀ y, R ≤ ‖y‖ → fderiv ℝ g y = 0 := fun y hy => by
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_one, iter_zero_of_ge hg hR h0 1 hy, norm_zero]
  have hD20 : ∀ y, R ≤ ‖y‖ → fderiv ℝ (fderiv ℝ g) y = 0 := fun y hy => by
    have h1 : ‖fderiv ℝ (fderiv ℝ g) y‖ = 0 := by
      rw [hn2, iter_zero_of_ge hg hR h0 2 hy, norm_zero]
    ext a c
    have h2 := (fderiv ℝ (fderiv ℝ g) y).le_opNorm a
    rw [h1, zero_mul] at h2
    have h3 : fderiv ℝ (fderiv ℝ g) y a = 0 := norm_le_zero_iff.1 h2
    rw [h3]; simp
  obtain ⟨F, hFd⟩ : ∃ F : E3 → ℝ, F = fun h =>
      ‖h‖⁻¹ * fderiv ℝ (fderiv ℝ g) h (‖h‖⁻¹ • h) (‖h‖⁻¹ • h) := ⟨_, rfl⟩
  have hFx : ∀ h, F h = ‖h‖⁻¹ * fderiv ℝ (fderiv ℝ g) h (‖h‖⁻¹ • h) (‖h‖⁻¹ • h) := fun h => by
    rw [hFd]
  have hu1 : ∀ h : E3, ‖‖h‖⁻¹ • h‖ ≤ 1 := fun h => by
    rw [norm_smul, norm_inv, norm_norm]
    by_cases hh : h = 0
    · rw [hh, norm_zero, mul_zero]; exact zero_le_one
    · rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hh)]
  have hFb : ∀ h, ‖F h‖ ≤ ‖h‖⁻¹ * ‖iteratedFDeriv ℝ 2 g h‖ := fun h => by
    rw [hFx, norm_mul, norm_inv, norm_norm, ← hn2]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (norm_nonneg _))
    have a1 := (fderiv ℝ (fderiv ℝ g) h (‖h‖⁻¹ • h)).le_opNorm (‖h‖⁻¹ • h)
    have a2 := (fderiv ℝ (fderiv ℝ g) h).le_opNorm (‖h‖⁻¹ • h)
    have a3 := hu1 h
    have a4 := norm_nonneg (fderiv ℝ (fderiv ℝ g) h)
    have a5 := norm_nonneg (‖h‖⁻¹ • h)
    have a6 := norm_nonneg (fderiv ℝ (fderiv ℝ g) h (‖h‖⁻¹ • h))
    nlinarith
  have hF0 : ∀ h, R ≤ ‖h‖ → F h = 0 := fun h hh => by
    rw [hFx, hD20 h hh]; simp
  -- measurability and integrability
  have hcs : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) fun y hy => h0 y (by
      rw [mem_closedBall_zero_iff, not_le] at hy; exact hy.le)
  obtain ⟨B, hB0, hB⟩ := cs_bound hg hcs 2
  have hinvc : ContinuousOn (fun h : E3 => ‖h‖⁻¹) ({0}ᶜ : Set E3) :=
    (continuous_norm.continuousOn).inv₀ fun h hh => norm_ne_zero_iff.2 hh
  have huc : ContinuousOn (fun h : E3 => ‖h‖⁻¹ • h) ({0}ᶜ : Set E3) := hinvc.smul continuousOn_id
  have hFc : ContinuousOn F ({0}ᶜ : Set E3) := by
    rw [hFd]
    exact hinvc.mul ((hD2c.continuousOn.clm_apply huc).clm_apply huc)
  have hFm : AEStronglyMeasurable F volume := by
    have := hFc.aestronglyMeasurable (μ := (volume : Measure E3))
      (measurableSet_singleton (0 : E3)).compl
    rwa [restrict_compl_singleton] at this
  have h3 : Module.finrank ℝ E3 = 3 := by simp
  have hdom : IntegrableOn (fun h : E3 => B * ‖h‖⁻¹) (ball (0 : E3) R) := by
    have h1 : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • (B * y⁻¹)) (Ioo 0 R) := by
      have hc : IntegrableOn (fun y : ℝ => B * y) (Ioo 0 R) :=
        ((continuous_const.mul continuous_id).integrableOn_Icc (a := (0:ℝ)) (b := R)).mono_set
          Ioo_subset_Icc_self
      refine hc.congr_fun (fun y hy => ?_) measurableSet_Ioo
      have hy0 : y ≠ 0 := hy.1.ne'
      rw [h3, smul_eq_mul]
      show B * y = y ^ 2 * (B * y⁻¹)
      field_simp
    exact (integrableOn_fun_norm_addHaar (μ := (volume : Measure E3))
      (f := fun y : ℝ => B * y⁻¹)).2 h1
  have hFion : IntegrableOn F (ball (0 : E3) R) := by
    refine Integrable.mono' hdom hFm.restrict (Eventually.of_forall fun h => ?_)
    refine (hFb h).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hB 2 le_rfl h) (inv_nonneg.2 (norm_nonneg _))
  have hsupp : Function.support F ⊆ ball (0 : E3) R := fun h hh => by
    by_contra hc
    rw [mem_ball_zero_iff, not_lt] at hc
    exact hh (hF0 h hc)
  have hFi : Integrable F := (integrableOn_iff_integrable_of_support_subset hsupp).1 hFion
  -- the radial integral
  have hrad : ∀ θ : S2, PDE.radInt F (θ : E3) = g 0 := by
    intro θ
    obtain ⟨w, hwd⟩ : ∃ w : E3, w = (θ : E3) := ⟨_, rfl⟩
    have hw : ‖w‖ = 1 := by rw [hwd]; exact mem_sphere_zero_iff_norm.1 θ.2
    rw [← hwd]
    have hl : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r • w) w r := fun r => by
      simpa using (hasDerivAt_id r).smul_const w
    have hφ : ∀ r : ℝ, HasDerivAt (fun r : ℝ => g (r • w)) (fderiv ℝ g (r • w) w) r := fun r => by
      have := (hg.differentiable (by simp) (r • w)).hasFDerivAt.comp_hasDerivAt r (hl r)
      exact this
    have hφ' : ∀ r : ℝ, HasDerivAt (fun r : ℝ => fderiv ℝ g (r • w) w)
        (fderiv ℝ (fderiv ℝ g) (r • w) w w) r := fun r => by
      have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ g (r • w)) (fderiv ℝ (fderiv ℝ g) (r • w) w) r := by
        have := (d1.differentiable (by simp) (r • w)).hasFDerivAt.comp_hasDerivAt r (hl r)
        exact this
      have h2 := h1.clm_apply (hasDerivAt_const r w)
      refine h2.congr_deriv ?_
      simp
    have hG : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r * fderiv ℝ g (r • w) w - g (r • w))
        (r * fderiv ℝ (fderiv ℝ g) (r • w) w w) r := fun r => by
      have h := ((hasDerivAt_id r).mul (hφ' r)).sub (hφ r)
      refine h.congr_deriv ?_
      simp only [id]
      ring
    have hkc : Continuous fun r : ℝ => r * fderiv ℝ (fderiv ℝ g) (r • w) w w :=
      continuous_id.mul (((hD2c.comp (continuous_id.smul continuous_const)).clm_apply
        continuous_const).clm_apply continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := R + 1)
      (fun r _ => hG r) (hkc.intervalIntegrable _ _)
    have hnR : ‖(R + 1) • w‖ = R + 1 := by
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have e1 : (R + 1) * fderiv ℝ g ((R + 1) • w) w - g ((R + 1) • w) = 0 := by
      rw [hfd0 _ (by rw [hnR]; linarith), h0 _ (by rw [hnR]; linarith)]; simp
    have e2 : (0:ℝ) * fderiv ℝ g ((0:ℝ) • w) w - g ((0:ℝ) • w) = -g 0 := by
      rw [zero_smul, zero_mul, zero_sub]
    rw [e1, e2, zero_sub, neg_neg, intervalIntegral.integral_of_le (by linarith)] at hftc
    have hset := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure ℝ))
      (f := fun r : ℝ => r ^ (Module.finrank ℝ E3 - 1) * F (r • w)) (t := Ioi (0:ℝ))
      measurableSet_Ioi (s := Ioc 0 (R + 1)) (fun r hr => hr.1) (fun r hr => by
        have hr0 : (0:ℝ) < r := hr.1
        have hr1 : R + 1 < r := by
          by_contra hc
          exact hr.2 ⟨hr0, not_lt.1 hc⟩
        have hn : ‖r • w‖ = r := by
          rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
        show r ^ (Module.finrank ℝ E3 - 1) * F (r • w) = 0
        rw [hF0 _ (by rw [hn]; linarith), mul_zero])
    rw [PDE.radInt, hset, ← hftc]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hr0 : (0:ℝ) < r := hr.1
    have hn : ‖r • w‖ = r := by
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
    have hu : r⁻¹ • (r • w) = w := by rw [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
    show r ^ (Module.finrank ℝ E3 - 1) * F (r • w) = r * fderiv ℝ (fderiv ℝ g) (r • w) w w
    rw [hFx, hn, hu, h3]
    show r ^ 2 * (r⁻¹ * fderiv ℝ (fderiv ℝ g) (r • w) w w) = _
    have hr1 := hr0.ne'
    field_simp
  obtain ⟨-, hpol⟩ := PDE.polar_integral (volume : Measure E3) hFi
  have hval : ∫ h, F h = sigma2.real univ * g 0 := by
    rw [hpol]
    have : ∫ θ : S2, PDE.radInt F (θ : E3) ∂sigma2 = ∫ _θ : S2, g 0 ∂sigma2 :=
      integral_congr_ae (Eventually.of_forall hrad)
    rw [show (∫ θ : sphere (0 : E3) 1, PDE.radInt F θ ∂(volume : Measure E3).toSphere) =
      ∫ θ : S2, PDE.radInt F (θ : E3) ∂sigma2 from rfl, this, integral_const, smul_eq_mul]
  have hV0 : 0 ≤ sigma2.real univ := measureReal_nonneg
  have h1 : sigma2.real univ * |g 0| ≤ ∫ h in ball (0 : E3) R, ‖F h‖ := by
    have e : sigma2.real univ * |g 0| = ‖∫ h, F h‖ := by
      rw [hval, Real.norm_eq_abs, abs_mul, abs_of_nonneg hV0]
    rw [e, setIntegral_eq_integral_of_forall_compl_eq_zero (fun h hh => by
      rw [mem_ball_zero_iff, not_lt] at hh
      rw [hF0 h hh, norm_zero])]
    exact norm_integral_le_integral_norm _
  -- Cauchy–Schwarz
  have hd2 : IntegrableOn (fun h : E3 => ‖iteratedFDeriv ℝ 2 g h‖ ^ 2) (ball (0 : E3) R) :=
    cont_int ((iter_cont hg 2).pow 2) 0 R
  have hJ0 := Jsob_nonneg R
  have key : ∀ t : ℝ, 0 < t → sigma2.real univ * |g 0| ≤ (t * Jsob R + t⁻¹ * M ^ 2) / 2 := by
    intro t ht
    have hs0 : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
    have hst : t⁻¹ * t = 1 := inv_mul_cancel₀ ht.ne'
    have hint : IntegrableOn (fun h : E3 => (t * (‖h‖⁻¹) ^ 2 +
        t⁻¹ * ‖iteratedFDeriv ℝ 2 g h‖ ^ 2) / 2) (ball (0 : E3) R) :=
      (((inv_sq_int R).const_mul t).add (hd2.const_mul t⁻¹)).div_const 2
    have h2 := setIntegral_mono_on hFion.norm hint measurableSet_ball (fun h _ => by
      refine (hFb h).trans ?_
      obtain ⟨a, had⟩ : ∃ a : ℝ, a = ‖h‖⁻¹ := ⟨_, rfl⟩
      obtain ⟨d, hdd⟩ : ∃ d : ℝ, d = ‖iteratedFDeriv ℝ 2 g h‖ := ⟨_, rfl⟩
      rw [← had, ← hdd]
      have e : t⁻¹ * (t * a - d) ^ 2 =
          (t⁻¹ * t) * (t * a ^ 2) - 2 * (t⁻¹ * t) * (a * d) + t⁻¹ * d ^ 2 := by ring
      rw [hst] at e
      have := mul_nonneg hs0 (sq_nonneg (t * a - d))
      linarith)
    have h3' : ∫ h in ball (0 : E3) R, (t * (‖h‖⁻¹) ^ 2 +
        t⁻¹ * ‖iteratedFDeriv ℝ 2 g h‖ ^ 2) / 2 =
        (t * Jsob R + t⁻¹ * ∫ h in ball (0 : E3) R, ‖iteratedFDeriv ℝ 2 g h‖ ^ 2) / 2 := by
      rw [integral_div, integral_add ((inv_sq_int R).const_mul t) (hd2.const_mul t⁻¹),
        integral_const_mul, integral_const_mul, Jsob]
    have h4 := mul_le_mul_of_nonneg_left hI hs0
    rw [h3'] at h2
    linarith
  by_contra hc
  push Not at hc
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = (Jsob R + 1) / 2 := ⟨_, rfl⟩
  rw [← hcd] at hc
  have hc0 : 0 < c := by rw [hcd]; positivity
  obtain ⟨δ, hδd⟩ : ∃ δ : ℝ, δ = (sigma2.real univ * |g 0| - c * M) / (2 * c) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; exact div_pos (by linarith) (by positivity)
  have hcδ : c * δ = (sigma2.real univ * |g 0| - c * M) / 2 := by rw [hδd]; field_simp
  have ht : 0 < M + δ := by linarith
  have h5 := key (M + δ) ht
  have h6 : (M + δ)⁻¹ * M ^ 2 ≤ M + δ := by
    rw [inv_mul_le_iff₀ ht]
    nlinarith
  have h7 : (M + δ) * Jsob R + (M + δ) = 2 * c * (M + δ) := by rw [hcd]; ring
  nlinarith

set_option maxHeartbeats 1600000 in
/-- Scalar functions: `|f(x)| ≤ K (∫_{B(x,R)} Σ_{j≤2} ‖D^j f‖²)^{1/2}` -/
lemma sob_sc {R : ℝ} (hR : 0 < R) : ∃ K : ℝ, 0 ≤ K ∧ ∀ f : E3 → ℝ, ContDiff ℝ ∞ f → ∀ (x : E3)
    (M : ℝ), 0 ≤ M →
    ∫ y in ball x R, ∑ j ∈ Finset.range 3, ‖iteratedFDeriv ℝ j f y‖ ^ 2 ≤ M ^ 2 →
    |f x| ≤ K * M := by
  obtain ⟨b, hbd⟩ : ∃ b : ContDiffBump (0 : E3), b = ⟨R / 2, R, by positivity, by linarith⟩ :=
    ⟨_, rfl⟩
  have hbR : b.rOut = R := by rw [hbd]
  have hbI : b.rIn = R / 2 := by rw [hbd]
  have hbs : ContDiff ℝ ∞ (b : E3 → ℝ) := b.contDiff
  obtain ⟨Bb, hBb0, hBb⟩ := cs_bound hbs b.hasCompactSupport 2
  have hV := IM8.sigma2_pos
  have hJ0 := Jsob_nonneg R
  refine ⟨(Jsob R + 1) / 2 * (4 * Bb) / sigma2.real univ, by positivity, ?_⟩
  intro f hf x M hM hI
  have hft : ContDiff ℝ ∞ fun h : E3 => f (x + h) := hf.comp (contDiff_const.add contDiff_id)
  obtain ⟨g, hgd⟩ : ∃ g : E3 → ℝ, g = fun h => b h • f (x + h) := ⟨_, rfl⟩
  have hgs : ContDiff ℝ ∞ g := by rw [hgd]; exact hbs.smul hft
  have hg0 : g 0 = f x := by
    rw [hgd]
    show b 0 • f (x + 0) = f x
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), add_zero, one_smul]
  have hgz : ∀ y, R ≤ ‖y‖ → g y = 0 := fun y hy => by
    rw [hgd]
    show b y • f (x + y) = 0
    rw [b.zero_of_le_dist (by rw [hbR, dist_zero_right]; exact hy), zero_smul]
  obtain ⟨S, hSd⟩ : ∃ S : E3 → ℝ, S = fun y =>
      ∑ j ∈ Finset.range 3, ‖iteratedFDeriv ℝ j f y‖ ^ 2 := ⟨_, rfl⟩
  have hSc : Continuous S := by
    rw [hSd]; exact continuous_finsetSum _ fun j _ => (iter_cont hf j).pow 2
  have hS0 : ∀ y, 0 ≤ S y := fun y => by
    rw [hSd]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hpt : ∀ h, ‖iteratedFDeriv ℝ 2 g h‖ ^ 2 ≤ (4 * Bb) ^ 2 * S (x + h) := fun h => by
    have hB : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun h : E3 => f (x + h)) h‖ ≤
        Real.sqrt (S (x + h)) := fun i hi => by
      rw [iteratedFDeriv_comp_add_left]
      refine Real.le_sqrt_of_sq_le ?_
      rw [hSd]
      exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f (x + h)‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
    have h1 := iter_smul hbs hft (K := 2) (x := h) (fun i hi => hBb i hi h) hB (i := 2) le_rfl
    have h2 : ‖iteratedFDeriv ℝ 2 g h‖ ≤ 4 * Bb * Real.sqrt (S (x + h)) := by
      rw [hgd]
      refine h1.trans (le_of_eq ?_)
      ring
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, Real.sq_sqrt (hS0 _)] at h3
    exact h3
  have htr : ∫ h in ball (0 : E3) R, S (x + h) = ∫ y in ball x R, S y := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have h1 := integral_add_left_eq_self (μ := (volume : Measure E3))
      (fun y => (ball x R).indicator S y) x
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    show (ball (0 : E3) R).indicator (fun h => S (x + h)) h = (ball x R).indicator S (x + h)
    by_cases hh : h ∈ ball (0 : E3) R
    · have hh' : x + h ∈ ball x R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.1 hh
      rw [indicator_of_mem hh, indicator_of_mem hh']
    · have hh' : x + h ∉ ball x R := fun h2 => hh (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left] at h2; exact mem_ball_zero_iff.2 h2)
      rw [indicator_of_notMem hh, indicator_of_notMem hh']
  have hI2 : ∫ h in ball (0 : E3) R, ‖iteratedFDeriv ℝ 2 g h‖ ^ 2 ≤ (4 * Bb * M) ^ 2 := by
    have hSt : Continuous fun h : E3 => (4 * Bb) ^ 2 * S (x + h) :=
      continuous_const.mul (hSc.comp (continuous_const.add continuous_id))
    have h1 := setIntegral_mono_on (cont_int ((iter_cont hgs 2).pow 2) 0 R) (cont_int hSt 0 R)
      measurableSet_ball (fun h _ => hpt h)
    rw [integral_const_mul, htr] at h1
    have h2 : ∫ y in ball x R, S y ≤ M ^ 2 := by rw [hSd]; exact hI
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (4 * Bb))
    rw [mul_pow]
    exact h1.trans h3
  have h8 := sob_cs hgs hR hgz (by positivity : (0:ℝ) ≤ 4 * Bb * M) hI2
  rw [hg0] at h8
  rw [div_mul_eq_mul_div, le_div_iff₀ hV]
  calc |f x| * sigma2.real univ = sigma2.real univ * |f x| := mul_comm _ _
    _ ≤ (Jsob R + 1) / 2 * (4 * Bb * M) := h8
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **The Sobolev embedding for vector-valued functions and any order** -/
theorem sob_iter {R : ℝ} (hR : 0 < R) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (i : ℕ) (G : Type)
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E3 → G), ContDiff ℝ ∞ f → ∀ (x : E3) (M : ℝ),
    0 ≤ M → ∫ y in ball x R, ∑ j ∈ Finset.range 3, ‖iteratedFDeriv ℝ (i + j) f y‖ ^ 2 ≤ M ^ 2 →
    ‖iteratedFDeriv ℝ i f x‖ ≤ K * M := by
  obtain ⟨K, hK0, HK⟩ := sob_sc hR
  refine ⟨K, hK0, fun i => ?_⟩
  induction i with
  | zero =>
    intro G _ _ f hf x M hM hI
    obtain ⟨φ, hφ1, hφx⟩ := exists_dual_vector'' ℝ (f x)
    have hφs : ContDiff ℝ ∞ fun y => φ (f y) := φ.contDiff.comp hf
    have hc1 : Continuous fun y => ∑ j ∈ Finset.range 3,
        ‖iteratedFDeriv ℝ j (fun y => φ (f y)) y‖ ^ 2 :=
      continuous_finsetSum _ fun j _ => (iter_cont hφs j).pow 2
    have hc2 : Continuous fun y => ∑ j ∈ Finset.range 3, ‖iteratedFDeriv ℝ (0 + j) f y‖ ^ 2 :=
      continuous_finsetSum _ fun j _ => (iter_cont hf (0 + j)).pow 2
    have h1 := setIntegral_mono_on (cont_int hc1 x R) (cont_int hc2 x R) measurableSet_ball
      (fun y _ => Finset.sum_le_sum fun j _ => by
        have h2 := iter_clm φ hf j y
        have h3 : ‖iteratedFDeriv ℝ j (fun y => φ (f y)) y‖ ≤ ‖iteratedFDeriv ℝ j f y‖ :=
          h2.trans (mul_le_of_le_one_left (norm_nonneg _) hφ1)
        rw [zero_add]
        exact pow_le_pow_left₀ (norm_nonneg _) h3 2)
    have h4 := HK (fun y => φ (f y)) hφs x M hM (h1.trans hI)
    rw [norm_iteratedFDeriv_zero]
    have h5 : φ (f x) = ‖f x‖ := hφx
    rw [h5, abs_of_nonneg (norm_nonneg _)] at h4
    exact h4
  | succ i ih =>
    intro G _ _ f hf x M hM hI
    have e : ∀ (y : E3) (j : ℕ), ‖iteratedFDeriv ℝ (i + j) (fderiv ℝ f) y‖ =
        ‖iteratedFDeriv ℝ (i + 1 + j) f y‖ := fun y j => by
      rw [norm_iteratedFDeriv_fderiv, Nat.add_right_comm]
    have h1 := ih (E3 →L[ℝ] G) (fderiv ℝ f) (hf.fderiv_right (by exact_mod_cast le_top)) x M hM
      (by simp_rw [e]; exact hI)
    rw [norm_iteratedFDeriv_fderiv] at h1
    exact h1

end PaperVerify.IM3

#print axioms PaperVerify.IM3.sob_cs
#print axioms PaperVerify.IM3.sob_iter
