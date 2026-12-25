import PaperVerify.IM3LayerF

/-!
# A common formula for the near-field and far-field pairings (used for lem:far)

For an incidence kernel `K(η,z)` (`η ∈ S²`, `|z| < 1`, continuous), `wI K φ z = ∫ K(η,z)φ(η) dσ(η)`.
* `gen_pair`: if `P(ξ,η) = c·BB(K₁(η,·), K₂(ξ,·))`, then `⟨Pφ,ψ⟩ = c·BB(wI K₁ φ, wI K₂ ψ̄)`;
* `near_form`: `G^s(ξ,η) = BB(Φ_k(η−·), Φ_k(ξ−·))`;
* `far_form`: `A(θ,d) = (4π)⁻¹ BB(e^{ikd·}, e^{−ikθ·})`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex Function
open PaperVerify.PDE PaperVerify.IM8

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- Admissible incidence kernels -/
def KH (K : E3 → E3 → ℂ) : Prop :=
  ContinuousOn (fun q : E3 × E3 => K q.1 q.2) (sphere 0 1 ×ˢ ball 0 1)

/-- The incident field -/
noncomputable def wI (K : E3 → E3 → ℂ) (φ : S2 → ℂ) (z : E3) : ℂ := ∫ η : S2, K η z * φ η ∂sigma2

section KH

variable {K : E3 → E3 → ℂ} (hK : KH K)
include hK

lemma KH.bound {r : ℝ} (hr : r < 1) : ∃ B, 0 ≤ B ∧ ∀ (η : S2) z, ‖z‖ ≤ r → ‖K η z‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_sphere (0 : E3) 1).prod (isCompact_closedBall (0 : E3) r)).exists_bound_of_continuousOn
    (hK.mono (prod_mono subset_rfl (closedBall_subset_ball hr)))
  refine ⟨max B 0, le_max_right _ _, fun η z hz => (hB ((η : E3), z) ⟨η.2, ?_⟩).trans (le_max_left _ _)⟩
  rwa [mem_closedBall_zero_iff]

lemma KH.cont_z (η : S2) : ContinuousOn (K η) (ball 0 1) :=
  hK.comp (f := fun z : E3 => ((η : E3), z)) (by fun_prop) fun _ hz => ⟨η.2, hz⟩

lemma KH.cont_eta {z : E3} (hz : ‖z‖ < 1) : Continuous fun η : S2 => K η z :=
  hK.comp_continuous (f := fun η : S2 => ((η : E3), z)) (cont_S2.prodMk continuous_const)
    fun η => ⟨η.2, mem_ball_zero_iff.2 hz⟩

lemma KH.inc {r₀ : ℝ} (hr : r₀ < 1) (η : S2) : Inc r₀ (K η) := by
  obtain ⟨B, hB0, hB⟩ := hK.bound hr
  exact ⟨hK.cont_z η, B, hB0, fun z hz => hB η z hz.le⟩

lemma wI_le {φ : S2 → ℂ} (hφ : Integrable φ sigma2) {r B : ℝ}
    (hB : ∀ (η : S2) z, ‖z‖ ≤ r → ‖K η z‖ ≤ B) {z : E3} (hz : ‖z‖ ≤ r) :
    ‖wI K φ z‖ ≤ B * ∫ η, ‖φ η‖ ∂sigma2 := by
  rw [wI, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hφ.norm.const_mul B) (Eventually.of_forall fun η => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB η z hz) (norm_nonneg _)

lemma wI_inc {r₀ : ℝ} (hr : r₀ < 1) {φ : S2 → ℂ} (hφ : Integrable φ sigma2) : Inc r₀ (wI K φ) := by
  obtain ⟨B, hB0, hB⟩ := hK.bound hr
  refine ⟨fun z₀ hz₀ => ContinuousAt.continuousWithinAt ?_, B * ∫ η, ‖φ η‖ ∂sigma2,
    mul_nonneg hB0 (integral_nonneg fun _ => norm_nonneg _), fun z hz => wI_le hK hφ hB hz.le⟩
  have hz1 : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀
  obtain ⟨r, h1, h2⟩ := exists_between hz1
  obtain ⟨B', -, hB'⟩ := hK.bound h2
  have hn : ∀ᶠ z in 𝓝 z₀, ‖z‖ < r := (isOpen_lt continuous_norm continuous_const).mem_nhds h1
  refine continuousAt_of_dominated (bound := fun η => B' * ‖φ η‖) ?_ ?_ (hφ.norm.const_mul B') ?_
  · filter_upwards [hn] with z hz
    exact (hK.cont_eta (hz.trans h2)).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  · filter_upwards [hn] with z hz
    refine Eventually.of_forall fun η => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB' η z hz.le) (norm_nonneg _)
  · exact Eventually.of_forall fun η =>
      ((hK.cont_z η).continuousAt (isOpen_ball.mem_nhds hz₀)).mul continuousAt_const

lemma wI_add {φ ψ : S2 → ℂ} (hφ : Integrable φ sigma2) (hψ : Integrable ψ sigma2) {z : E3}
    (hz : ‖z‖ < 1) : wI K (fun η => φ η + ψ η) z = wI K φ z + wI K ψ z := by
  obtain ⟨B, -, hB⟩ := hK.bound hz
  have hi : ∀ {φ : S2 → ℂ}, Integrable φ sigma2 → Integrable (fun η : S2 => K η z * φ η) sigma2 :=
    fun hφ => hφ.bdd_mul (c := B) (hK.cont_eta hz).aestronglyMeasurable
      (Eventually.of_forall fun η => hB η z le_rfl)
  rw [wI, wI, wI, ← integral_add (hi hφ) (hi hψ)]
  simp_rw [mul_add]

lemma KH.cont_pair : ContinuousOn (fun q : S2 × E3 => K (q.1 : E3) q.2) {q | ‖q.2‖ < 1} := by
  have hf : Continuous fun q : S2 × E3 => ((q.1 : E3), q.2) :=
    (cont_S2.comp continuous_fst).prodMk continuous_snd
  have hm : MapsTo (fun q : S2 × E3 => ((q.1 : E3), q.2)) {q | ‖q.2‖ < 1}
      (sphere (0 : E3) 1 ×ˢ ball (0 : E3) 1) := fun q hq =>
    ⟨q.1.2, mem_ball_zero_iff.2 hq⟩
  exact ContinuousOn.comp (g := fun p : E3 × E3 => K p.1 p.2) hK hf.continuousOn hm

lemma KH.cont_mul {r₀ : ℝ} (hr : r₀ < 1) {g : E3 → ℂ}
    (hg : Continuous g) (hg0 : ∀ x, r₀ ≤ ‖x‖ → g x = 0) :
    Continuous fun q : S2 × E3 => K (q.1 : E3) q.2 * g q.2 := by
  have hn : Continuous fun q : S2 × E3 => ‖q.2‖ := continuous_snd.norm
  refine continuous_iff_continuousAt.2 fun q => ?_
  rcases lt_or_ge ‖q.2‖ 1 with hq | hq
  · have ho : IsOpen {q : S2 × E3 | ‖q.2‖ < 1} := isOpen_lt hn continuous_const
    exact (hK.cont_pair.continuousAt (ho.mem_nhds hq)).mul (hg.comp continuous_snd).continuousAt
  · have ho : IsOpen {q : S2 × E3 | r₀ < ‖q.2‖} := isOpen_lt continuous_const hn
    have : (fun q : S2 × E3 => K (q.1 : E3) q.2 * g q.2) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [ho.mem_nhds (show r₀ < ‖q.2‖ by linarith)] with y hy
      rw [hg0 _ (le_of_lt hy), mul_zero]
    exact continuousAt_const.congr this.symm

/-- Fubini: `∫_η (∫_z K g) φ = ∫_z (wI K φ) g` -/
lemma kernel_fubini {r₀ : ℝ} (hr : r₀ < 1) {φ : S2 → ℂ} (hφ : Integrable φ sigma2) {g : E3 → ℂ}
    (hg : Continuous g) (hg0 : ∀ x, r₀ ≤ ‖x‖ → g x = 0) :
    Integrable (fun η : S2 => (∫ z, K η z * g z) * φ η) sigma2 ∧
      ∫ η : S2, (∫ z, K η z * g z) * φ η ∂sigma2 = ∫ z, wI K φ z * g z := by
  obtain ⟨B, hB0, hB⟩ := hK.bound hr
  have hc := hK.cont_mul hr hg hg0
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport (hcs_of_zero hg0)
  have hH : Integrable (fun q : S2 × E3 => K q.1 q.2 * g q.2 * φ q.1) (sigma2.prod volume) := by
    refine ((hφ.norm.mul_prod hgi.norm).const_mul B).mono'
      (hc.aestronglyMeasurable.mul hφ.aestronglyMeasurable.comp_fst) (Eventually.of_forall fun q => ?_)
    rw [norm_mul, norm_mul]
    rcases lt_or_ge ‖q.2‖ r₀ with hq | hq
    · have := mul_le_mul_of_nonneg_right (hB q.1 q.2 hq.le) (norm_nonneg (g q.2))
      have := mul_le_mul_of_nonneg_right this (norm_nonneg (φ q.1))
      linarith
    · rw [hg0 _ hq]; simp
  have e1 : ∀ η : S2, (∫ z, K η z * g z) * φ η = ∫ z, K η z * g z * φ η := fun η => by
    rw [integral_mul_const]
  refine ⟨?_, ?_⟩
  · simp_rw [e1]; exact hH.integral_prod_left
  · simp_rw [e1]
    rw [integral_integral_swap hH]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show ∫ η : S2, K η z * g z * φ η ∂sigma2 = wI K φ z * g z
    rw [wI, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show K η z * g z * φ η = K η z * φ η * g z
    ring

end KH

section Pair

variable {r₀ μ M : ℝ}

/-- **The common pairing formula**, together with integrability -/
theorem gen_pair (hμ : 0 < μ) (hr : r₀ < 1) {n : E3 → ℝ} (hn : Cls r₀ μ M n) {k : ℝ} (hk : 1 ≤ k)
    {K₁ K₂ P : E3 → E3 → ℂ} (h₁ : KH K₁) (h₂ : KH K₂) {c : ℂ}
    (hP : ∀ ξ η : S2, P ξ η = c * BB r₀ n k (K₁ η) (K₂ ξ)) {φ ψ : S2 → ℂ}
    (hφ : Integrable φ sigma2) (hψ : Integrable ψ sigma2) :
    (∀ ξ : S2, Integrable (fun η : S2 => P ξ η * φ η) sigma2) ∧
    Integrable (fun ξ : S2 => (∫ η : S2, P ξ η * φ η ∂sigma2) * ψ ξ) sigma2 ∧
    ∫ ξ : S2, (∫ η : S2, P ξ η * φ η ∂sigma2) * ψ ξ ∂sigma2 =
      c * BB r₀ n k (wI K₁ φ) (wI K₂ ψ) := by
  have iφ := wI_inc h₁ hr hφ
  have iψ := wI_inc h₂ hr hψ
  obtain ⟨g, hg⟩ := iφ.exists_dens hμ hr hn hk
  have inner : ∀ ξ : S2, Integrable (fun η : S2 => P ξ η * φ η) sigma2 ∧
      ∫ η : S2, P ξ η * φ η ∂sigma2 = c * ∫ z, K₂ ξ z * g z := fun ξ => by
    have i2 := h₂.inc hr ξ
    obtain ⟨g', hg'⟩ := i2.exists_dens hμ hr hn hk
    have e : ∀ η : S2, P ξ η * φ η = c * ((∫ z, K₁ η z * g' z) * φ η) := fun η => by
      have i1 := h₁.inc hr η
      rw [hP, BB_symm hμ hr hn hk i1 i2, BB_eq hμ hr hn hk i2.1 i1.1 i1.2 hg']; ring
    obtain ⟨f1, f2⟩ := kernel_fubini h₁ hr hφ hg'.cont hg'.zero
    simp_rw [e]
    refine ⟨f1.const_mul c, ?_⟩
    rw [integral_const_mul, f2, ← BB_eq hμ hr hn hk i2.1 iφ.1 iφ.2 hg', BB_symm hμ hr hn hk i2 iφ,
      BB_eq hμ hr hn hk iφ.1 i2.1 i2.2 hg]
  obtain ⟨f1, f2⟩ := kernel_fubini h₂ hr hψ hg.cont hg.zero
  refine ⟨fun ξ => (inner ξ).1, ?_, ?_⟩
  · simp_rw [fun ξ => (inner ξ).2, mul_assoc]
    exact f1.const_mul c
  · simp_rw [fun ξ => (inner ξ).2, mul_assoc]
    rw [integral_const_mul, f2, BB_eq hμ hr hn hk iφ.1 iψ.1 iψ.2 hg]

/-! ## Near field -/

/-- The incidence kernel of point sources -/
noncomputable def KN (k : ℝ) (η z : E3) : ℂ := Phi k (η - z)

lemma KN_KH (k : ℝ) : KH (KN k) := by
  intro q hq
  have h1 : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.1 hq.1
  have h2 : ‖q.2‖ < 1 := mem_ball_zero_iff.1 hq.2
  have h0 : q.1 - q.2 ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at h1; linarith
  have hc : ContinuousAt (fun q : E3 × E3 => q.1 - q.2) q := by fun_prop
  exact (ContinuousAt.comp (f := fun q : E3 × E3 => q.1 - q.2)
    (Phi_contDiffAt k h0).continuousAt hc).continuousWithinAt

lemma near_form (hμ : 0 < μ) (hr : r₀ < 1) {n : E3 → ℝ} (hn : Cls r₀ μ M n) {k : ℝ} (hk : 1 ≤ k)
    {Gs : E3 → E3 → ℂ} (hG : IsScatGreen r₀ n k Gs) (ξ η : S2) :
    Gs ξ η = 1 * BB r₀ n k (KN k η) (KN k ξ) := by
  have hη : r₀ < ‖(η : E3)‖ := by rw [norm_S2]; exact hr
  obtain ⟨g, hg, hg0, hg1, hg2⟩ := scatGreen_eq_conv hμ hn.med hk hG hη
  have hD : Dens r₀ n k (KN k η) g := ⟨hg.continuous, hg0, fun x => by
    rw [hg1 x, ← hg2, KN, ← Phi_neg k (x - (η : E3)), neg_sub]⟩
  rw [one_mul, BB_eq hμ hr hn hk ((KN_KH k).cont_z η) ((KN_KH k).cont_z ξ) ((KN_KH k).inc hr ξ).2 hD,
    hg2, conv]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show Phi k (z - ξ) * g z = Phi k (ξ - z) * g z
  rw [← Phi_neg k (z - (ξ : E3)), neg_sub]

/-! ## Far field -/

/-- The incidence kernel `e^{ikη·z}` of plane waves -/
noncomputable def KE (k : ℝ) (η z : E3) : ℂ := cexp (I * ((k * ⟪η, z⟫_ℝ : ℝ) : ℂ))

/-- `e^{−ikη·z}` -/
noncomputable def KM (k : ℝ) (η z : E3) : ℂ := cexp (-(I * ((k * ⟪η, z⟫_ℝ : ℝ) : ℂ)))

lemma KE_KH (k : ℝ) : KH (KE k) := by
  unfold KH KE; exact Continuous.continuousOn (by fun_prop)

lemma KM_KH (k : ℝ) : KH (KM k) := by
  unfold KH KM; exact Continuous.continuousOn (by fun_prop)

lemma pwv_eq (k : ℝ) (η z : E3) : pwv k η z = (((4 * Real.pi)⁻¹ : ℝ) : ℂ) * KM k η z := rfl

lemma far_form (hμ : 0 < μ) (hr : r₀ < 1) {n : E3 → ℝ} (hn : Cls r₀ μ M n) {k : ℝ} (hk : 1 ≤ k)
    {A : E3 → E3 → ℂ} (hA : IsFarPattern n k A) (θ d : S2) :
    A θ d = (((4 * Real.pi)⁻¹ : ℝ) : ℂ) * BB r₀ n k (KE k d) (KM k θ) := by
  obtain ⟨us, hus, hlim⟩ := hA
  obtain ⟨t1, t2, t3⟩ := hus d (norm_S2 d)
  set F : E3 → ℂ := fun x => pot n k x * KE k d x with hF
  have hKc : ContDiff ℝ 1 (KE k (d : E3)) := by
    unfold KE
    exact Complex.contDiff_exp.comp (contDiff_const.mul (ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))))
  have hFc : ContDiff ℝ 1 F := (hn.med.pot_contDiff k).mul hKc
  have hF0 : ∀ x, r₀ ≤ ‖x‖ → F x = 0 := fun x hx => by simp [hF, hn.med.pot_zero k hx]
  obtain ⟨g, hg, hg0, hfix⟩ := exists_outgoing hμ hn.med hk hFc le_rfl hF0
  obtain ⟨s1, s2, s3⟩ := sol_of_fix hn.med k hg (hcs_of_zero hg0) hfix
  have hu := outgoing_unique hμ hn.med hk t1 s1 (F := F) (fun x => by
    rw [t2 x]; simp only [hF, pot, KE]; ring) s2 t3 s3
  have hD : Dens r₀ n k (KE k d) g := ⟨hg.continuous, hg0, fun x => by rw [hfix x]; simp only [hF]; ring⟩
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport (hcs_of_zero hg0)
  have L : Tendsto (fun r : ℝ => eR k r * conv k g (r • (θ : E3))) atTop (𝓝 (∫ y, pwv k θ y * g y)) := by
    have e : ∀ r : ℝ, eR k r * conv k g (r • (θ : E3)) =
        ∫ y, eR k r * Phi k (r • (θ : E3) - y) * g y := fun r => by
      rw [conv, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      show eR k r * (Phi k (y - r • (θ : E3)) * g y) = _
      rw [← Phi_neg k (y - r • (θ : E3)), neg_sub]; ring
    simp_rw [e]
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g y‖) ?_ ?_ hgi.norm ?_
    · refine Eventually.of_forall fun r => ?_
      have hm : Measurable fun y : E3 => Phi k (r • (θ : E3) - y) :=
        (measurable_Phi k).comp (measurable_const.sub measurable_id)
      exact ((measurable_const.mul hm).mul hg.continuous.measurable).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 2] with r hr2
      refine Eventually.of_forall fun y => ?_
      rcases lt_or_ge ‖y‖ r₀ with hy | hy
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (far_bound (norm_S2 θ) k (by linarith) (by linarith))
      · rw [hg0 y hy]; simp
    · exact Eventually.of_forall fun y => (far_tendsto (norm_S2 θ) k).mul_const _
  have hl := hlim θ d (norm_S2 θ) (norm_S2 d)
  have hl' : Tendsto (fun r : ℝ => eR k r * conv k g (r • (θ : E3))) atTop (𝓝 (A θ d)) := by
    refine hl.congr fun r => ?_
    rw [show us (r • (θ : E3)) d = conv k g (r • (θ : E3)) from congrFun hu _]; rfl
  rw [tendsto_nhds_unique hl' L, BB_eq hμ hr hn hk ((KE_KH k).cont_z d) ((KM_KH k).cont_z θ)
    ((KM_KH k).inc hr θ).2 hD, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show pwv k θ y * g y = _
  rw [pwv_eq]; ring

end Pair

end PaperVerify.IM3

#print axioms PaperVerify.IM3.gen_pair
#print axioms PaperVerify.IM3.near_form
#print axioms PaperVerify.IM3.far_form
