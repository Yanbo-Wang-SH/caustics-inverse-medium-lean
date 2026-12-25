import PaperVerify.IM3Src
import PaperVerify.IM3Packet

/-!
# Volume sources in a shell are controlled by the data on `∂Ω`

If `F, G` are supported in `{1 ≤ |x| ≤ 2}` and `|F(y)| ≤ A e^{−ck|y−a|²}`, `|a| = 3/2` (similarly for `G`), then
`|PP n₁ F G − PP n₂ F G| ≤ C A A' δ/k²` (`data_blob`).

The single layer potential of a spherical harmonic density on the sphere of radius `R ≥ 1` differs from the one
on the unit sphere only by the factor `h_l(kR)/h_l(k)`, whose modulus is `≤ 1/R`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open PaperVerify.PDE PaperVerify.IM8

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## `h_l(kR)/h_l(k)` -/

lemma Fh_anti (l : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Fh l y ≤ Fh l x := by
  have hy : 0 < y := hx.trans_le hxy
  rw [Fh_eq l hx.ne', Fh_eq l hy.ne']
  refine Finset.sum_le_sum fun j hj => ?_
  have h1 : y⁻¹ ≤ x⁻¹ := inv_anti₀ hx hxy
  have h2 : y⁻¹ ^ (2 * j) ≤ x⁻¹ ^ (2 * j) := pow_le_pow_left₀ (by positivity) h1 _
  exact mul_le_mul_of_nonneg_left h2 (cf_nonneg l j)

/-- The ratio -/
noncomputable def rat (k R : ℝ) (l : ℕ) : ℂ := hl l (k * R) / hl l k

lemma hl_ne (l : ℕ) {x : ℝ} (hx : 0 < x) : hl l x ≠ 0 := fun h => by
  have h1 := norm_hl_sq l x
  rw [h, mul_zero, norm_zero] at h1
  have := Fh_ge_one l hx.ne'
  norm_num at h1; linarith

lemma rat_norm (l : ℕ) {k R : ℝ} (hk : 0 < k) (hR : 1 ≤ R) : ‖rat k R l‖ ≤ R⁻¹ := by
  have hR0 : 0 < R := by linarith
  have h1 := norm_hl_sq l k
  have h2 := norm_hl_sq l (k * R)
  have h3 := Fh_anti l hk (le_mul_of_one_le_right hk.le hR)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le] at h1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  have h4 : (k * R * ‖hl l (k * R)‖) ^ 2 ≤ (k * ‖hl l k‖) ^ 2 := by rw [h1, h2]; exact h3
  have h5 := (abs_le_of_sq_le_sq' h4 (by positivity)).2
  have h6 : 0 < ‖hl l k‖ := norm_pos_iff.2 (hl_ne l hk)
  rw [rat, norm_div, div_le_iff₀ h6, inv_mul_eq_div, le_div_iff₀ hR0]
  have h7 : k * (‖hl l (k * R)‖ * R) ≤ k * ‖hl l k‖ := by linarith
  exact le_of_mul_le_mul_left h7 hk

lemma nn_mul_le (φ : FS) {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ l, ‖a l‖ ≤ B) :
    nn (φ.mul a).f ≤ B * nn φ.f := by
  have h1 : nn (φ.mul a).f ^ 2 ≤ (B * nn φ.f) ^ 2 := by
    rw [(φ.mul a).nn_f, mul_pow, φ.nn_f, Finset.mul_sum]
    show ∑ l ∈ Finset.range φ.N, _ ≤ _
    refine Finset.sum_le_sum fun l _ => ?_
    rw [nn_sq, nn_sq, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((integrable_S2 ((φ.c_cont l).norm.pow 2)).const_mul _) (Eventually.of_forall fun η => ?_)
    simp only
    rw [φ.mul_c, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha l) 2) (sq_nonneg _)
  exact (abs_le_of_sq_le_sq' h1 (mul_nonneg hB (nn_nonneg _))).2

/-- For a finite sum of harmonics, the single layer potential of radius `R` equals the one of radius 1 with the
density multiplied by the ratios -/
lemma aI_ratio {k : ℝ} (hk : 0 < k) (φ : FS) {z : E3} (hz : ‖z‖ < 1) {R : ℝ} (hR : 1 ≤ R) :
    aI k z φ.f R = aI k z (φ.mul (rat k R)).f 1 := by
  have hs : ∀ (χ : FS) (ρ : ℝ), 1 ≤ ρ → aI k z χ.f ρ = ∑ l ∈ Finset.range χ.N, aI k z (χ.c l) ρ := by
    intro χ ρ hρ
    simp only [aI, FS.f, Finset.mul_sum]
    exact integral_finsetSum _ fun l _ => integrable_S2
      ((((Phi_ext k z).cont (by linarith) (by linarith)).1).mul (χ.c_cont l))
  rw [hs φ R hR, hs _ 1 le_rfl]
  show _ = ∑ l ∈ Finset.range φ.N, _
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : (φ.mul (rat k R)).c l = fun η => rat k R l * φ.c l η := funext fun η => φ.mul_c _ l η
  have e1 : aI k z (fun η => rat k R l * φ.c l η) 1 = rat k R l * aI k z (φ.c l) 1 := by
    rw [aI, aI, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun η => by ring)
  rw [e, e1]
  have h1 := aI_fc hk (φ.hp l) (φ.hq l) (R := R) (z := z) (by linarith)
  have h2 := aI_fc hk (φ.hp l) (φ.hq l) (R := 1) (z := z) hz
  rw [FS.c, h1, h2, mul_one, rat]
  have := hl_ne l hk
  field_simp

/-! ## The field on spheres -/

section

variable {r₀ k : ℝ} {D : E3 → ℂ}

/-- The kernel `Φ_k(Rη − z)` -/
noncomputable def KR (k R : ℝ) (η z : E3) : ℂ := Phi k (R • η - z)

lemma KR_KH (k : ℝ) {R : ℝ} (hR : 1 ≤ R) : KH (KR k R) := by
  intro q hq
  have h1 : ‖q.1‖ = 1 := by simpa using hq.1
  have h2 : ‖q.2‖ < 1 := by simpa using hq.2
  have h3 : R • q.1 - q.2 ≠ 0 := fun h => by
    have h4 : ‖R • q.1‖ = ‖q.2‖ := by rw [sub_eq_zero.1 h]
    rw [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h4
    linarith
  have h5 : ContinuousAt (Phi (E := E3) k) (R • q.1 - q.2) := (Phi_contDiffAt k h3).continuousAt
  have h6 : ContinuousAt (fun q : E3 × E3 => R • q.1 - q.2) q := by fun_prop
  exact (ContinuousAt.comp (f := fun q : E3 × E3 => R • q.1 - q.2) h5 h6).continuousWithinAt

lemma wI_KR (k R : ℝ) (φ : S2 → ℂ) (z : E3) : wI (KR k R) φ z = aI k z φ R := rfl

lemma KR_conv (k R : ℝ) (D : E3 → ℂ) (η : E3) : ∫ z, KR k R η z * D z = conv k D (R • η) := by
  rw [conv]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show Phi k (R • η - z) * D z = Phi k (z - R • η) * D z
  rw [← Phi_neg k (z - R • η), neg_sub]

/-- `∫_{S²} φ(η) v(Rη) dσ = ∫ (single layer potential) D`, where `v = Φ_k * D` -/
lemma sph_pair (hr : r₀ < 1) (hD : Continuous D) (hD0 : ∀ x, r₀ ≤ ‖x‖ → D x = 0) {φ : S2 → ℂ}
    (hφ : Continuous φ) {R : ℝ} (hR : 1 ≤ R) :
    ∫ η : S2, φ η * conv k D (R • (η : E3)) ∂sigma2 = ∫ z, aI k z φ R * D z := by
  have h := (kernel_fubini (KR_KH k hR) hr (integrable_S2 hφ) hD hD0).2
  simp only [KR_conv, wI_KR] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun η => mul_comm _ _)

/-- **The `L²` norm on the spheres of the shell decays like `1/R`** -/
lemma sph_decay (hk : 0 < k) (hr : r₀ < 1) (hD : Continuous D) (hD0 : ∀ x, r₀ ≤ ‖x‖ → D x = 0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ χ : FS, ‖∫ η : S2, χ.f η * conv k D η ∂sigma2‖ ≤ B * nn χ.f)
    {φ : S2 → ℂ} (hφ : Continuous φ) {R : ℝ} (hR : 1 ≤ R) :
    ‖∫ η : S2, φ η * conv k D (R • (η : E3)) ∂sigma2‖ ≤ B * (R⁻¹ * nn φ) := by
  have hv : Continuous (conv k D) := (contDiff_one_conv k hD (hcs_of_zero hD0)).continuous
  have hvR : Continuous fun η : S2 => conv k D (R • (η : E3)) := hv.comp (cont_S2.const_smul R)
  have hR0 : 0 ≤ R⁻¹ := by positivity
  have hfs : ∀ χ : FS, ‖∫ η : S2, χ.f η * conv k D (R • (η : E3)) ∂sigma2‖ ≤ B * (R⁻¹ * nn χ.f) := by
    intro χ
    have e : ∫ η : S2, χ.f η * conv k D (R • (η : E3)) ∂sigma2 =
        ∫ η : S2, (χ.mul (rat k R)).f η * conv k D η ∂sigma2 := by
      have h1 := sph_pair (k := k) hr hD hD0 (χ.mul (rat k R)).f_cont le_rfl
      simp only [one_smul] at h1
      rw [sph_pair hr hD hD0 χ.f_cont hR, h1]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show aI k z χ.f R * D z = _ * D z
      rcases lt_or_ge ‖z‖ r₀ with hz | hz
      · rw [aI_ratio hk χ (by linarith) hR]
      · rw [hD0 z hz, mul_zero, mul_zero]
    rw [e]
    exact (hB _).trans (mul_le_mul_of_nonneg_left (nn_mul_le χ hR0 fun l => rat_norm l hk hR) hB0)
  obtain ⟨S, hS⟩ := isCompact_univ.exists_bound_of_continuousOn hvR.continuousOn
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS ⟨EuclideanSpace.single 0 1, by simp⟩ (mem_univ _))
  have hσ : 0 ≤ σr := Real.sqrt_nonneg _
  have key : ∀ ε : ℝ, 0 < ε → ‖∫ η : S2, φ η * conv k D (R • (η : E3)) ∂sigma2‖ ≤
      B * (R⁻¹ * (nn φ + ε)) + S * (σr * ε) := by
    intro ε hε
    obtain ⟨χ, hχ⟩ := fs_dense (cont_memLp hφ) hε
    have md : MemLp (fun η => φ η - χ.f η) 2 sigma2 := cont_memLp (hφ.sub χ.f_cont)
    have i1 : Integrable (fun η : S2 => χ.f η * conv k D (R • (η : E3))) sigma2 :=
      integrable_S2 (χ.f_cont.mul hvR)
    have i2 : Integrable (fun η : S2 => (φ η - χ.f η) * conv k D (R • (η : E3))) sigma2 :=
      integrable_S2 ((hφ.sub χ.f_cont).mul hvR)
    have e : ∫ η : S2, φ η * conv k D (R • (η : E3)) ∂sigma2 =
        (∫ η : S2, χ.f η * conv k D (R • (η : E3)) ∂sigma2) +
        ∫ η : S2, (φ η - χ.f η) * conv k D (R • (η : E3)) ∂sigma2 := by
      rw [← integral_add i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun η => by ring)
    have b1 : ‖∫ η : S2, (φ η - χ.f η) * conv k D (R • (η : E3)) ∂sigma2‖ ≤ S * (σr * ε) := by
      refine (norm_integral_le_of_norm_le ((memLp_int md).norm.const_mul S)
        (Eventually.of_forall fun η => ?_)).trans ?_
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hS η (mem_univ _)) (norm_nonneg _)
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((l1_le_nn md).trans (mul_le_mul_of_nonneg_left hχ hσ)) hS0
    have b2 : nn χ.f ≤ nn φ + ε := by
      have h1 := nn_add_le (cont_memLp hφ) (cont_memLp (χ.f_cont.sub hφ))
      have e1 : (fun η => φ η + (χ.f - φ) η) = χ.f := by funext η; simp
      have e2 : nn (χ.f - φ) = nn (fun η => φ η - χ.f η) := by
        simp only [nn, Pi.sub_apply]; simp_rw [norm_sub_rev]
      rw [e1, e2] at h1; linarith
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((hfs χ).trans ?_) b1)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 hR0) hB0
  have hlim : Tendsto (fun ε : ℝ => B * (R⁻¹ * (nn φ + ε)) + S * (σr * ε)) (𝓝[>] 0)
      (𝓝 (B * (R⁻¹ * nn φ))) := by
    have hc : Continuous fun ε : ℝ => B * (R⁻¹ * (nn φ + ε)) + S * (σr * ε) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

end

/-! ## Integration in polar coordinates -/

/-- `r²dr` -/
noncomputable abbrev νr : Measure (Ioi (0 : ℝ)) := Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)

lemma polar_c {f : E3 → ℂ} (hf : Integrable f) :
    Integrable (fun r : Ioi (0 : ℝ) => ∫ η : S2, f ((r : ℝ) • (η : E3)) ∂sigma2) νr ∧
    ∫ x, f x = ∫ r : Ioi (0 : ℝ), ∫ η : S2, f ((r : ℝ) • (η : E3)) ∂sigma2 ∂νr := by
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have emb := (homeomorphUnitSphereProd E3).measurableEmbedding
  have h0 : MeasurableSet ({0}ᶜ : Set E3) := (measurableSet_singleton 0).compl
  have e1 : ∀ a : ({0}ᶜ : Set E3), ((homeomorphUnitSphereProd E3 a).2 : ℝ) •
      ((homeomorphUnitSphereProd E3 a).1 : E3) = a := fun a => by
    rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 a.2), one_smul]
  have i0 : Integrable (fun a : ({0}ᶜ : Set E3) => f a) ((volume : Measure E3).comap (↑)) :=
    (integrableOn_iff_comap_subtypeVal h0).1 hf.integrableOn
  have i1 : Integrable (fun q : S2 × Ioi (0 : ℝ) => f ((q.2 : ℝ) • (q.1 : E3))) (sigma2.prod νr) := by
    refine (hmp.integrable_comp_emb emb).1 (i0.congr (Eventually.of_forall fun a => ?_))
    simp only [Function.comp, e1]
  have i2 := i1.swap
  refine ⟨i2.integral_prod_left, ?_⟩
  have h1 : ∫ x, f x = ∫ a : ({0}ᶜ : Set E3), f a ∂((volume : Measure E3).comap (↑)) := by
    rw [integral_subtype_comap h0 f, restrict_compl_singleton]
  have h2 := hmp.integral_comp emb (fun q : S2 × Ioi (0 : ℝ) => f ((q.2 : ℝ) • (q.1 : E3)))
  simp only [e1] at h2
  rw [h1]
  exact h2.trans (integral_prod_symm _ i1)

lemma KN_conv (k : ℝ) (D : E3 → ℂ) (η : E3) : ∫ z, KN k η z * D z = conv k D η := by
  rw [conv]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show Phi k (η - z) * D z = Phi k (z - η) * D z
  rw [← Phi_neg k (z - η), neg_sub]

lemma sph_pair1 (k : ℝ) {r₀ : ℝ} (hr : r₀ < 1) {D : E3 → ℂ} (hD : Continuous D)
    (hD0 : ∀ x, r₀ ≤ ‖x‖ → D x = 0) {φ : S2 → ℂ} (hφ : Continuous φ) :
    ∫ η : S2, φ η * conv k D η ∂sigma2 = ∫ x, wI (KN k) φ x * D x := by
  have h := (kernel_fubini (KN_KH k) hr (integrable_S2 hφ) hD hD0).2
  simp only [KN_conv] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall fun η => mul_comm _ _)

/-! ## Volume sources shaped like wave packets -/

/-- The Gaussian integral on the unit sphere -/
lemma sph_gauss {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k → ∀ y : E3, ‖y‖ = 1 →
    ∫ η : S2, Real.exp (-(c * k * ‖(η : E3) - y‖ ^ 2)) ∂sigma2 ≤ C / k := by
  set V := sigma2.real univ with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set C₁ := Real.exp 1 * Real.pi ^ ((3 : ℝ) / 2) * (2 / c) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  refine ⟨C₁ + V * (2 / c), by positivity, fun k hk y hy => ?_⟩
  have hk0 : 0 < k := by linarith
  have hck : 0 < c * k / 2 := by positivity
  rcases le_or_gt 1 (c * k / 2) with h | h
  · have h1 := gauss_sphere h hy
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun η => (Real.exp_pos _).le)
      (Continuous.aestronglyMeasurable (by fun_prop))]
    have e : 2 * (c * k / 2) = c * k := by ring
    rw [e] at h1
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans ?_
    have h2 : (Real.pi / (c * k / 2)) ^ ((3 : ℝ) / 2) * Real.sqrt (c * k / 2) =
        Real.pi ^ ((3 : ℝ) / 2) * (c * k / 2)⁻¹ := by
      rw [Real.div_rpow Real.pi_pos.le hck.le, Real.sqrt_eq_rpow, div_mul_eq_mul_div, mul_div_assoc,
        ← Real.rpow_sub hck, ← Real.rpow_neg_one]
      norm_num
    rw [mul_assoc, h2, add_div]
    have h3 : Real.exp 1 * (Real.pi ^ ((3 : ℝ) / 2) * (c * k / 2)⁻¹) = C₁ / k := by
      rw [hC₁]; field_simp
    rw [h3]
    have : 0 ≤ V * (2 / c) / k := by positivity
    linarith
  · have h1 : ∫ η : S2, Real.exp (-(c * k * ‖(η : E3) - y‖ ^ 2)) ∂sigma2 ≤ ∫ _η : S2, (1 : ℝ) ∂sigma2 :=
      integral_mono_of_nonneg (Eventually.of_forall fun η => (Real.exp_pos _).le) (integrable_const _)
        (Eventually.of_forall fun η => Real.exp_le_one_iff.2 (by
          have : 0 ≤ c * k * ‖(η : E3) - y‖ ^ 2 := by positivity
          linarith))
    refine h1.trans ?_
    have h2 : ∫ _η : S2, (1 : ℝ) ∂sigma2 = V := by simp [hV]
    rw [h2, le_div_iff₀ hk0]
    have h3 : k ≤ 2 / c := by rw [le_div_iff₀ hc]; linarith
    have := mul_le_mul_of_nonneg_left h3 hV0
    linarith

/-- A source shaped like a wave packet: supported in `{1 ≤ |x| ≤ 2}`, `|F(y)| ≤ A e^{−ck|y−a|²}`, `|a| = 3/2` -/
structure Blob (c k A : ℝ) (F : E3 → ℂ) : Prop where
  sr : Sr F
  lo : ∀ x, ‖x‖ < 1 → F x = 0
  hi : ∀ x, 2 < ‖x‖ → F x = 0
  A0 : 0 ≤ A
  bd : ∃ a : E3, ‖a‖ = 3 / 2 ∧ ∀ y, ‖F y‖ ≤ A * Real.exp (-(c * k * ‖y - a‖ ^ 2))

/-- The radial Gaussian weight -/
noncomputable def gw (c k r : ℝ) : ℝ := Real.exp (-(c * k * (r - 3 / 2) ^ 2))

lemma blob_sph {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k → ∀ A F, Blob c k A F →
    ∀ r : ℝ, 1 ≤ r → nn (fun η : S2 => F (r • (η : E3))) ≤ C * A * (Real.sqrt k)⁻¹ * gw c k r := by
  obtain ⟨C, hC, H⟩ := sph_gauss (by positivity : 0 < 2 * c)
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, fun k hk A F hF r hr => ?_⟩
  have hk0 : 0 < k := by linarith
  obtain ⟨a, ha, hb⟩ := hF.bd
  have hA := hF.A0
  set ω : E3 := (2 / 3 : ℝ) • a with hω
  have hω1 : ‖ω‖ = 1 := by rw [hω, norm_smul, ha, Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have haω : a = (3 / 2 : ℝ) • ω := by rw [hω, smul_smul]; norm_num
  have hpt : ∀ η : S2, ‖F (r • (η : E3))‖ ^ 2 ≤
      A ^ 2 * gw c k r ^ 2 * Real.exp (-(2 * c * k * ‖(η : E3) - ω‖ ^ 2)) := fun η => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hb (r • (η : E3))) 2
    refine h1.trans ?_
    have hη : ‖(η : E3)‖ = 1 := norm_S2 η
    have h2 : ‖(η : E3) - ω‖ ^ 2 = 2 - 2 * ⟪(η : E3), ω⟫_ℝ := by
      rw [norm_sub_sq_real, hη, hω1]; ring
    have h3 : ‖r • (η : E3) - a‖ ^ 2 = (r - 3 / 2) ^ 2 + r * (3 / 2) * ‖(η : E3) - ω‖ ^ 2 := by
      rw [h2, haω, norm_sub_sq_real, norm_smul, norm_smul, hη, hω1, real_inner_smul_left,
        real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
      ring
    have h4 : (r - 3 / 2) ^ 2 + ‖(η : E3) - ω‖ ^ 2 ≤ ‖r • (η : E3) - a‖ ^ 2 := by
      rw [h3]; nlinarith [sq_nonneg ‖(η : E3) - ω‖]
    rw [mul_pow, gw, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc (A ^ 2), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ c * k)
    push_cast; linarith
  have h6 : nn (fun η : S2 => F (r • (η : E3))) ^ 2 ≤ (Real.sqrt C * A * (Real.sqrt k)⁻¹ * gw c k r) ^ 2 := by
    rw [nn_sq]
    calc ∫ η : S2, ‖F (r • (η : E3))‖ ^ 2 ∂sigma2 ≤
          ∫ η : S2, A ^ 2 * gw c k r ^ 2 * Real.exp (-(2 * c * k * ‖(η : E3) - ω‖ ^ 2)) ∂sigma2 := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
            (integrable_S2 (by fun_prop)) (Eventually.of_forall hpt)
      _ ≤ A ^ 2 * gw c k r ^ 2 * (C / k) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (H k hk ω hω1) (by positivity)
      _ = _ := by
          rw [mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hk0.le]
          field_simp
  exact (abs_le_of_sq_le_sq' h6 (by unfold gw; positivity)).2

/-- `∫_{1≤r≤2} e^{−ck(r−3/2)²} r² dr ≤ C k^{−1/2}` -/
lemma gw_int {c : ℝ} (hc : 0 < c) {k : ℝ} (hk : 1 ≤ k) :
    Integrable (fun r : Ioi (0 : ℝ) => (Icc (1 : ℝ) 2).indicator (gw c k) r) νr ∧
    ∫ r : Ioi (0 : ℝ), (Icc (1 : ℝ) 2).indicator (gw c k) r ∂νr ≤
      4 * Real.sqrt (Real.pi / c) * (Real.sqrt k)⁻¹ := by
  have hk0 : 0 < k := by linarith
  have hgc : Continuous (gw c k) := by unfold gw; fun_prop
  have hd : Measurable fun r : Ioi (0 : ℝ) => Real.toNNReal ((r : ℝ) ^ 2) :=
    (measurable_subtype_coe.pow_const _).real_toNNReal
  have hν : νr = (Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
      fun r : Ioi (0 : ℝ) => ((Real.toNNReal ((r : ℝ) ^ 2) : NNReal) : ENNReal) := by
    rw [νr, finE3', Measure.volumeIoiPow]; rfl
  set G : ℝ → ℝ := fun r => r ^ 2 * (Icc (1 : ℝ) 2).indicator (gw c k) r with hG
  have hGi : Integrable G := by
    have h1 : IntegrableOn (fun r => r ^ 2 * gw c k r) (Icc 1 2) :=
      ((continuous_pow 2).mul hgc).continuousOn.integrableOn_compact isCompact_Icc
    refine (h1.integrable_indicator measurableSet_Icc).congr (Eventually.of_forall fun r => ?_)
    simp only [hG, indicator]
    split_ifs <;> simp
  have hsm : ∀ r : Ioi (0 : ℝ), Real.toNNReal ((r : ℝ) ^ 2) • (Icc (1 : ℝ) 2).indicator (gw c k) r = G r :=
    fun r => by rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]
  have hGc : Integrable (fun r : Ioi (0 : ℝ) => G r) (Measure.comap Subtype.val (volume : Measure ℝ)) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).1 hGi.integrableOn
  refine ⟨?_, ?_⟩
  · rw [hν, integrable_withDensity_iff_integrable_smul hd]
    simp_rw [hsm]; exact hGc
  · rw [hν, integral_withDensity_eq_integral_smul hd]
    simp_rw [hsm]
    rw [integral_subtype_comap measurableSet_Ioi G]
    have hE : Integrable fun r : ℝ => 4 * Real.exp (-(c * k) * (r - 3 / 2) ^ 2) :=
      ((integrable_exp_neg_mul_sq (by positivity : 0 < c * k)).comp_sub_right (3 / 2)).const_mul 4
    calc ∫ r in Ioi 0, G r ≤ ∫ r in Ioi (0 : ℝ), 4 * Real.exp (-(c * k) * (r - 3 / 2) ^ 2) := by
          refine setIntegral_mono hGi.integrableOn hE.integrableOn fun r => ?_
          simp only [hG, indicator]
          split_ifs with h
          · have h1 : r ^ 2 ≤ 4 := by nlinarith [h.1, h.2]
            rw [gw, neg_mul]
            exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          · rw [mul_zero]; positivity
      _ ≤ ∫ r : ℝ, 4 * Real.exp (-(c * k) * (r - 3 / 2) ^ 2) :=
          setIntegral_le_integral hE (Eventually.of_forall fun r => by positivity)
      _ = 4 * Real.sqrt (Real.pi / (c * k)) := by
          rw [integral_const_mul, integral_sub_right_eq_self (fun r : ℝ => Real.exp (-(c * k) * r ^ 2)),
            integral_gaussian]
      _ = _ := by
          rw [← div_div, Real.sqrt_div (by positivity)]; ring

/-- One step: `|∫ (Φ*F) D| ≤ C A B / k` -/
lemma blob_step {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k → ∀ A F, Blob c k A F →
    ∀ (r₀ : ℝ) (D : E3 → ℂ), r₀ < 1 → Continuous D → (∀ x, r₀ ≤ ‖x‖ → D x = 0) → ∀ B, 0 ≤ B →
      (∀ χ : FS, ‖∫ η : S2, χ.f η * conv k D η ∂sigma2‖ ≤ B * nn χ.f) →
      ‖∫ x, conv k F x * D x‖ ≤ C * A * B / k := by
  obtain ⟨C, hC, H⟩ := blob_sph hc
  refine ⟨C * (4 * Real.sqrt (Real.pi / c)), by positivity, fun k hk A F hF r₀ D hr hD hD0 B hB0 hB => ?_⟩
  have hk0 : 0 < k := by linarith
  have hDs := hcs_of_zero hD0
  have hv : Continuous (conv k D) := (contDiff_one_conv k hD hDs).continuous
  have hFc := hF.sr.c1.continuous
  have hi : Integrable fun x => F x * conv k D x :=
    (hFc.mul hv).integrable_of_hasCompactSupport hF.sr.cs.mul_right
  obtain ⟨g1, g2⟩ := gw_int hc hk
  rw [conv_symm k hFc hF.sr.cs hD hDs, (polar_c hi).2]
  have hA := hF.A0
  set K := B * (C * A * (Real.sqrt k)⁻¹) with hK
  have hK0 : 0 ≤ K := by positivity
  refine (norm_integral_le_of_norm_le (g1.const_mul K) (Eventually.of_forall fun r => ?_)).trans ?_
  · have hr0 : (0 : ℝ) < r := r.2
    have hηn : ∀ η : S2, ‖(r : ℝ) • (η : E3)‖ = r := fun η => by
      rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
    by_cases h : (r : ℝ) ∈ Icc (1 : ℝ) 2
    · rw [indicator_of_mem h]
      have h1 := sph_decay hk0 hr hD hD0 hB0 hB (φ := fun η : S2 => F ((r : ℝ) • (η : E3)))
        (hFc.comp (by fun_prop : Continuous fun η : S2 => (r : ℝ) • (η : E3))) h.1
      refine h1.trans ?_
      have h2 := H k hk A F hF r h.1
      have h3 : ((r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h.1
      have h4 : ((r : ℝ))⁻¹ * nn (fun η : S2 => F ((r : ℝ) • (η : E3))) ≤ C * A * (Real.sqrt k)⁻¹ * gw c k r :=
        (mul_le_of_le_one_left (nn_nonneg _) h3).trans h2
      calc _ ≤ B * (C * A * (Real.sqrt k)⁻¹ * gw c k r) := mul_le_mul_of_nonneg_left h4 hB0
        _ = _ := by rw [hK]; ring
    · rw [indicator_of_notMem h, mul_zero]
      have h0 : ∀ η : S2, F ((r : ℝ) • (η : E3)) = 0 := fun η => by
        rw [mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · exact hF.lo _ (by rw [hηn]; exact h)
        · exact hF.hi _ (by rw [hηn]; exact h)
      simp [h0]
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left g2 hK0).trans (le_of_eq ?_)
    have h5 : (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ = k⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hk0.le]
    rw [hK]
    calc _ = B * (C * A) * (4 * Real.sqrt (Real.pi / c)) * ((Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹) := by ring
      _ = _ := by rw [h5]; field_simp

/-- A representation of the difference of the quadratic forms -/
lemma DB_repr {r₀ μ M : ℝ} (hμ : 0 < μ) (hr : r₀ < 1) {n₁ n₂ : E3 → ℝ} (h₁ : Cls r₀ μ M n₁)
    (h₂ : Cls r₀ μ M n₂) {k : ℝ} (hk : 1 ≤ k) {w' : E3 → ℂ} (hw' : Inc r₀ w') :
    ∃ D : E3 → ℂ, Continuous D ∧ (∀ x, r₀ ≤ ‖x‖ → D x = 0) ∧
      ∀ w, Inc r₀ w → DB r₀ n₁ n₂ k w w' = ∫ x, w x * D x := by
  obtain ⟨g₁, d₁⟩ := hw'.exists_dens hμ hr h₁ hk
  obtain ⟨g₂, d₂⟩ := hw'.exists_dens hμ hr h₂ hk
  refine ⟨fun x => g₁ x - g₂ x, d₁.cont.sub d₂.cont, fun x hx => by
    simp only; rw [d₁.zero x hx, d₂.zero x hx, sub_zero], fun w hw => ?_⟩
  rw [DB, BB_symm hμ hr h₁ hk hw hw', BB_symm hμ hr h₂ hk hw hw', BB_eq hμ hr h₁ hk hw'.1 hw.1 hw.2 d₁,
    BB_eq hμ hr h₂ hk hw'.1 hw.1 hw.2 d₂,
    ← integral_sub (mul_int hr d₁.cont d₁.zero hw.1) (mul_int hr d₂.cont d₂.zero hw.1)]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

lemma inc_of_cont {r₀ : ℝ} {w : E3 → ℂ} (hw : Continuous w) : Inc r₀ w := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E3) r₀).exists_bound_of_continuousOn hw.continuousOn
  exact ⟨hw.continuousOn, max A 0, le_max_right _ _, fun x hx =>
    (hA x (by simpa using hx.le)).trans (le_max_left _ _)⟩

set_option maxHeartbeats 1600000 in
/-- **The data control wave-packet sources in the shell** -/
theorem data_blob {μ M c : ℝ} (hμ : 0 < μ) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ (r₀ : ℝ) (n₁ n₂ : E3 → ℝ),
    0 ≤ r₀ → r₀ < 1 → Cls r₀ μ M n₁ → Cls r₀ μ M n₂ → ∀ k : ℝ, 1 ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ,
      IsScatGreen r₀ n₁ k Gs₁ → IsScatGreen r₀ n₂ k Gs₂ → ∀ δ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ →
      ∀ A A' F G, Blob c k A F → Blob c k A' G →
        ‖PP n₁ k F G - PP n₂ k F G‖ ≤ C * A * A' * δ / k ^ 2 := by
  obtain ⟨C, hC, H⟩ := blob_step hc
  refine ⟨C * C, by positivity, ?_⟩
  intro r₀ n₁ n₂ hr0 hr h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A A' F G hF hG
  have hk0 : 0 < k := by linarith
  have hA := hF.A0
  have hA' := hG.A0
  have cF : Inc r₀ (conv k F) := inc_of_cont (contDiff_one_conv k hF.sr.c1.continuous hF.sr.cs).continuous
  have cG : Inc r₀ (conv k G) := inc_of_cont (contDiff_one_conv k hG.sr.c1.continuous hG.sr.cs).continuous
  have hF0 : ∀ x, ‖x‖ < r₀ → F x = 0 := fun x hx => hF.lo x (by linarith)
  have hG0 : ∀ x, ‖x‖ < r₀ → G x = 0 := fun x hx => hG.lo x (by linarith)
  rw [PP_BB hμ h₁.med hk hr h₁.bd hF.sr hG.sr hF0 hG0, PP_BB hμ h₂.med hk hr h₂.bd hF.sr hG.sr hF0 hG0,
    add_sub_add_left_eq_sub]
  show ‖DB r₀ n₁ n₂ k (conv k F) (conv k G)‖ ≤ _
  -- the density on the unit sphere
  have hS : ∀ χ : FS, Inc r₀ (wI (KN k) χ.f) := fun χ =>
    wI_inc (KN_KH k) hr (memLp_int (cont_memLp χ.f_cont))
  have hnorm : ∀ {f : S2 → ℂ} (hf : MemLp f 2 sigma2), ‖hf.toLp f‖ = nn f := fun {f} hf => by
    rw [Lp.norm_toLp, nn, ← toReal_eLpNorm_sq hf, Real.sqrt_sq ENNReal.toReal_nonneg]
  have h0 : ∀ χ ψ : FS, ‖DB r₀ n₁ n₂ k (wI (KN k) χ.f) (wI (KN k) ψ.f)‖ ≤ δ * nn χ.f * nn ψ.f := by
    intro χ ψ
    have mχ := cont_memLp χ.f_cont
    have mψ := cj_memLp (cont_memLp ψ.f_cont)
    have h := hδ (mχ.toLp _) (mψ.toLp _)
    have e : pairing (fun a b => Gs₁ a b - Gs₂ a b) (mχ.toLp _) (mψ.toLp _) =
        pairing (fun a b => Gs₁ a b - Gs₂ a b) χ.f (cj ψ.f) := by
      rw [pairing, pairing]
      refine integral_congr_ae ?_
      filter_upwards [mψ.coeFn_toLp] with ξ hξ
      rw [hξ]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [mχ.coeFn_toLp] with η hη
      rw [hη]
    rw [e, hnorm, hnorm, pairing_sub hμ hr h₁ h₂ hk (KN_KH k) (KN_KH k)
      (fun ξ η => near_form hμ hr h₁ hk g₁ ξ η) (fun ξ η => near_form hμ hr h₂ hk g₂ ξ η) mχ mψ,
      one_mul, cj_cj, nn_cj] at h
    exact h
  -- `∫ χ v = DB(S χ, w')`
  have hv : ∀ {D : E3 → ℂ}, Continuous D → (∀ x, r₀ ≤ ‖x‖ → D x = 0) → ∀ χ : FS,
      ∫ η : S2, χ.f η * conv k D η ∂sigma2 = ∫ x, wI (KN k) χ.f x * D x := fun {D} hD hD0 χ => by
    exact sph_pair1 k hr hD hD0 χ.f_cont
  -- first application
  have s1 : ∀ ψ : FS, ‖DB r₀ n₁ n₂ k (conv k F) (wI (KN k) ψ.f)‖ ≤ C * A * (δ * nn ψ.f) / k := by
    intro ψ
    obtain ⟨D, hD, hD0, hrep⟩ := DB_repr hμ hr h₁ h₂ hk (hS ψ)
    rw [hrep _ cF]
    refine H k hk A F hF r₀ D hr hD hD0 _ (mul_nonneg hδ0 (nn_nonneg _)) fun χ => ?_
    rw [hv hD hD0 χ, ← hrep _ (hS χ)]
    refine (h0 χ ψ).trans (le_of_eq (by ring))
  -- second application
  have hsym : DB r₀ n₁ n₂ k (conv k F) (conv k G) = DB r₀ n₁ n₂ k (conv k G) (conv k F) := by
    rw [DB, DB, BB_symm hμ hr h₁ hk cF cG, BB_symm hμ hr h₂ hk cF cG]
  rw [hsym]
  obtain ⟨D, hD, hD0, hrep⟩ := DB_repr hμ hr h₁ h₂ hk cF
  rw [hrep _ cG]
  refine (H k hk A' G hG r₀ D hr hD hD0 (C * A * δ / k) (by positivity) fun χ => ?_).trans (le_of_eq ?_)
  · rw [hv hD hD0 χ, ← hrep _ (hS χ)]
    have e : DB r₀ n₁ n₂ k (wI (KN k) χ.f) (conv k F) = DB r₀ n₁ n₂ k (conv k F) (wI (KN k) χ.f) := by
      rw [DB, DB, BB_symm hμ hr h₁ hk cF (hS χ), BB_symm hμ hr h₂ hk cF (hS χ)]
    rw [e]
    exact (s1 χ).trans (le_of_eq (by ring))
  · field_simp

end PaperVerify.IM3

#print axioms PaperVerify.IM3.sph_decay
#print axioms PaperVerify.IM3.polar_c
#print axioms PaperVerify.IM3.data_blob
