import PaperVerify.IM3Hank
import PaperVerify.IM3Homog
import PaperVerify.IM3Green

/-!
# The translation formula for single layer potentials (replaces Step 1 of lem:far)

For `Y = p|_{S²}`, `p ∈ SH l`, `k > 0` and `|z| < R`:
`∫_{S²} Φ_k(Rη − z) Y(η) dσ(η) = i^{l+1} k h_l(kR) · (4π)⁻¹ ∫_{S²} e^{−ikη·z} Y(η) dσ(η)` (`layer_formula`).
Proof: apply Green's second identity in a spherical shell to `Φ_k(·−z)` and `z_l(k|x|)|x|^{−l}p(x)`
(`z_l = h_l, j_l`). The Wronskian-type integral vanishes when both functions are outgoing, and the constant of
proportionality is determined by the limit `R → ∞`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open PaperVerify.PDE PaperVerify.IM8
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

lemma norm_S2 (η : S2) : ‖(η : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 η.2

lemma cont_S2 : Continuous fun η : S2 => (η : E3) := continuous_subtype_val

lemma integrable_S2 {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F] {f : S2 → F}
    (hf : Continuous f) : Integrable f sigma2 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun x => hC x (mem_univ x))

/-! ## Green's identity in a spherical shell -/

/-- `R² ∫ (u ∂_r w − w ∂_r u)(Rη) dσ` -/
noncomputable def bW (u w : E3 → ℝ) (R : ℝ) : ℝ :=
  R ^ 2 * ∫ η : S2, (u (R • (η : E3)) * fderiv ℝ w (R • (η : E3)) η -
    w (R • (η : E3)) * fderiv ℝ u (R • (η : E3)) η) ∂sigma2

lemma green_ext {k r₁ R R' : ℝ} (hr₁ : 0 ≤ r₁) (h1 : r₁ < R) (h2 : R ≤ R') {u w : E3 → ℝ}
    (hu : ∀ x, r₁ < ‖x‖ → ContDiffAt ℝ 2 u x) (hw : ∀ x, r₁ < ‖x‖ → ContDiffAt ℝ 2 w x)
    (eu : ∀ x, r₁ < ‖x‖ → Δ u x = -(k ^ 2) * u x) (ew : ∀ x, r₁ < ‖x‖ → Δ w x = -(k ^ 2) * w x) :
    bW u w R = bW u w R' := by
  set ra := (2 * r₁ + R) / 3 with hra
  set rb := (r₁ + 2 * R) / 3 with hrb
  have a1 : r₁ < ra := by rw [hra]; linarith
  have a2 : ra < rb := by rw [hra, hrb]; linarith
  have a3 : rb < R := by rw [hrb]; linarith
  have a0 : 0 < ra := by linarith
  let b : ContDiffBump (0 : E3) := ⟨ra, rb, a0, a2⟩
  set χ : E3 → ℝ := fun x => 1 - b x with hχ
  have hχc : ContDiff ℝ 2 χ := contDiff_const.sub b.contDiff
  have χ0 : ∀ x : E3, ‖x‖ < ra → χ x = 0 := fun x hx => by
    simp only [hχ]; rw [b.one_of_mem_closedBall (by simpa using hx.le)]; ring
  have χ1 : ∀ x : E3, rb < ‖x‖ → χ x = 1 := fun x hx => by
    simp only [hχ]; rw [b.zero_of_le_dist (by simpa using hx.le)]; ring
  have cut : ∀ {f : E3 → ℝ}, (∀ x, r₁ < ‖x‖ → ContDiffAt ℝ 2 f x) →
      ContDiff ℝ 2 fun x => χ x * f x := fun {f} hf => by
    rw [contDiff_iff_contDiffAt]
    intro x
    rcases lt_or_ge r₁ ‖x‖ with hx | hx
    · exact hχc.contDiffAt.mul (hf x hx)
    · have : (fun x => χ x * f x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖x‖ < ra by linarith)] with y hy
        rw [χ0 y hy, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have near : ∀ (f : E3 → ℝ) (x : E3), rb < ‖x‖ → (fun x => χ x * f x) =ᶠ[𝓝 x] f := fun f x hx => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    rw [χ1 y hy, one_mul]
  set U : E3 → ℝ := fun x => χ x * u x with hU
  set W : E3 → ℝ := fun x => χ x * w x with hW
  have cU : ContDiff ℝ 2 U := cut hu
  have cW : ContDiff ℝ 2 W := cut hw
  have hF : ContDiff ℝ 1 fun y => U y • gradv W y + (-W y) • gradv U y :=
    ((cU.of_le (by norm_num)).smul (gradv_contDiff cW)).add
      ((cW.of_le (by norm_num)).neg.smul (gradv_contDiff cU))
  have hR0 : 0 < R := by linarith
  have hdiv := divergence_annulus (volume : Measure E3) hF hR0 h2
  have hz : ∫ x in ball (0 : E3) R' \ ball (0 : E3) R,
      divg (fun y => U y • gradv W y + (-W y) • gradv U y) x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hx1 : R ≤ ‖x‖ := by simpa using hx.2
    have hxb : rb < ‖x‖ := by linarith
    have hx1' : r₁ < ‖x‖ := by linarith
    rw [divg_green cW cU]
    have e1 : Δ U x = Δ u x := (laplacian_congr_nhds (near u x hxb)).eq_of_nhds
    have e2 : Δ W x = Δ w x := (laplacian_congr_nhds (near w x hxb)).eq_of_nhds
    have e3 : U x = u x := (near u x hxb).eq_of_nhds
    have e4 : W x = w x := (near w x hxb).eq_of_nhds
    rw [e1, e2, e3, e4, eu x hx1', ew x hx1']; ring
  have hS : ∀ S : ℝ, R ≤ S → S ^ (finrank ℝ E3 - 1) * ∫ η : sphere (0 : E3) 1,
      ⟪(fun y => U y • gradv W y + (-W y) • gradv U y) (S • (η : E3)), η⟫_ℝ
        ∂(volume : Measure E3).toSphere = bW u w S := fun S hS => by
    rw [finE3, bW]
    show S ^ 2 * _ = S ^ 2 * _
    congr 1
    show ∫ η : S2, _ ∂sigma2 = _
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    have hS0 : 0 < S := by linarith
    have hn : ‖S • (η : E3)‖ = S := by
      rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hS0]
    have hxb : rb < ‖S • (η : E3)‖ := by rw [hn]; linarith
    have e3 : U (S • (η : E3)) = u (S • (η : E3)) := (near u _ hxb).eq_of_nhds
    have e4 : W (S • (η : E3)) = w (S • (η : E3)) := (near w _ hxb).eq_of_nhds
    have e5 : fderiv ℝ U (S • (η : E3)) = fderiv ℝ u (S • (η : E3)) := (near u _ hxb).fderiv_eq
    have e6 : fderiv ℝ W (S • (η : E3)) = fderiv ℝ w (S • (η : E3)) := (near w _ hxb).fderiv_eq
    simp only [inner_add_left, real_inner_smul_left, gradv_inner]
    rw [e3, e4, e5, e6]; ring
  rw [hz, hS R' h2, hS R le_rfl] at hdiv
  linarith

/-- The complex-valued version -/
noncomputable def bC (u w : E3 → ℂ) (R : ℝ) : ℂ :=
  (R : ℂ) ^ 2 * ∫ η : S2, (u (R • (η : E3)) * fderiv ℝ w (R • (η : E3)) η -
    w (R • (η : E3)) * fderiv ℝ u (R • (η : E3)) η) ∂sigma2

lemma fderiv_re_im {u : E3 → ℂ} {x : E3} (hu : DifferentiableAt ℝ u x) (v : E3) :
    fderiv ℝ (fun y => (u y).re) x v = (fderiv ℝ u x v).re ∧
      fderiv ℝ (fun y => (u y).im) x v = (fderiv ℝ u x v).im := by
  constructor
  · have := (reCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
    rw [show (fun y => (u y).re) = reCLM ∘ u from rfl, this]; rfl
  · have := (imCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
    rw [show (fun y => (u y).im) = imCLM ∘ u from rfl, this]; rfl

lemma laplacian_re_at {u : E3 → ℂ} {x : E3} (hu : ContDiffAt ℝ 2 u x) :
    Δ (fun y => (u y).re) x = (Δ u x).re ∧ Δ (fun y => (u y).im) x = (Δ u x).im := by
  have gen : ∀ L : ℂ →L[ℝ] ℝ, Δ (fun y => L (u y)) x = L (Δ u x) := fun L => by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (fun y => L (u y)) = L ∘ u from rfl, L.iteratedFDeriv_comp_left hu (by norm_num)]
    rfl
  exact ⟨gen reCLM, gen imCLM⟩

/-- `C²` with `Δu = −k²u` for `|x| > r₁` -/
def ExtSol (k r₁ : ℝ) (u : E3 → ℂ) : Prop :=
  ∀ x, r₁ < ‖x‖ → ContDiffAt ℝ 2 u x ∧ Δ u x = -(k : ℂ) ^ 2 * u x

lemma ExtSol.cont {k r₁ : ℝ} {u : E3 → ℂ} (h : ExtSol k r₁ u) {R : ℝ} (hR0 : 0 < R) (hR : r₁ < R) :
    Continuous (fun η : S2 => u (R • (η : E3))) ∧
      Continuous (fun η : S2 => fderiv ℝ u (R • (η : E3)) (η : E3)) := by
  have hn : ∀ η : S2, r₁ < ‖R • (η : E3)‖ := fun η => by
    rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hR0]; exact hR
  have hc : Continuous fun η : S2 => R • (η : E3) := cont_S2.const_smul R
  constructor
  · exact continuous_iff_continuousAt.2 fun η =>
      ContinuousAt.comp (f := fun η : S2 => R • (η : E3)) (h _ (hn η)).1.continuousAt hc.continuousAt
  · refine continuous_iff_continuousAt.2 fun η => ?_
    have h1 : ContinuousAt (fderiv ℝ u) (R • (η : E3)) :=
      ((h _ (hn η)).1.fderiv_right (m := 1) (by norm_num)).continuousAt
    exact (ContinuousAt.comp (f := fun η : S2 => R • (η : E3)) h1 hc.continuousAt).clm_apply
      cont_S2.continuousAt

lemma ExtSol.parts {k r₁ : ℝ} {u : E3 → ℂ} (h : ExtSol k r₁ u) :
    (∀ x, r₁ < ‖x‖ → ContDiffAt ℝ 2 (fun y => (u y).re) x) ∧
    (∀ x, r₁ < ‖x‖ → ContDiffAt ℝ 2 (fun y => (u y).im) x) ∧
    (∀ x, r₁ < ‖x‖ → Δ (fun y => (u y).re) x = -(k ^ 2) * (u x).re) ∧
    (∀ x, r₁ < ‖x‖ → Δ (fun y => (u y).im) x = -(k ^ 2) * (u x).im) := by
  have e : ∀ x, -(k : ℂ) ^ 2 * u x = ((-(k ^ 2) : ℝ) : ℂ) * u x := fun x => by push_cast; ring
  refine ⟨fun x hx => reCLM.contDiff.contDiffAt.comp x (h x hx).1,
    fun x hx => imCLM.contDiff.contDiffAt.comp x (h x hx).1, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(laplacian_re_at (h x hx).1).1, (h x hx).2, e, re_ofReal_mul]
  · rw [(laplacian_re_at (h x hx).1).2, (h x hx).2, e, im_ofReal_mul]

lemma bC_const {k r₁ R R' : ℝ} (hr₁ : 0 ≤ r₁) (h1 : r₁ < R) (h2 : R ≤ R') {u w : E3 → ℂ}
    (hu : ExtSol k r₁ u) (hw : ExtSol k r₁ w) : bC u w R = bC u w R' := by
  obtain ⟨u1, u2, u3, u4⟩ := hu.parts
  obtain ⟨w1, w2, w3, w4⟩ := hw.parts
  have key : ∀ S, r₁ < S → bC u w S =
      ((bW (fun y => (u y).re) (fun y => (w y).re) S -
        bW (fun y => (u y).im) (fun y => (w y).im) S : ℝ) : ℂ) +
      ((bW (fun y => (u y).re) (fun y => (w y).im) S +
        bW (fun y => (u y).im) (fun y => (w y).re) S : ℝ) : ℂ) * I := by
    intro S hS
    have hS0 : 0 < S := by linarith
    obtain ⟨c1, c2⟩ := hu.cont hS0 hS
    obtain ⟨c3, c4⟩ := hw.cont hS0 hS
    have hn : ∀ η : S2, r₁ < ‖S • (η : E3)‖ := fun η => by
      rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hS0]; exact hS
    have du : ∀ η : S2, DifferentiableAt ℝ u (S • (η : E3)) := fun η =>
      (hu _ (hn η)).1.differentiableAt (by norm_num)
    have dw : ∀ η : S2, DifferentiableAt ℝ w (S • (η : E3)) := fun η =>
      (hw _ (hn η)).1.differentiableAt (by norm_num)
    have hi : Integrable (fun η : S2 => u (S • (η : E3)) * fderiv ℝ w (S • (η : E3)) η -
        w (S • (η : E3)) * fderiv ℝ u (S • (η : E3)) η) sigma2 :=
      integrable_S2 ((c1.mul c4).sub (c3.mul c2))
    have r : ∀ {f : S2 → ℂ}, Continuous f → Continuous fun η => (f η).re := fun hf =>
      continuous_re.comp hf
    have i : ∀ {f : S2 → ℂ}, Continuous f → Continuous fun η => (f η).im := fun hf =>
      continuous_im.comp hf
    simp only [bC, bW]
    simp only [fun η : S2 => (fderiv_re_im (du η) (η : E3)).1,
      fun η : S2 => (fderiv_re_im (du η) (η : E3)).2,
      fun η : S2 => (fderiv_re_im (dw η) (η : E3)).1,
      fun η : S2 => (fderiv_re_im (dw η) (η : E3)).2]
    have I1 : Integrable (fun η : S2 => (u (S • (η : E3))).re * (fderiv ℝ w (S • (η : E3)) η).re -
        (w (S • (η : E3))).re * (fderiv ℝ u (S • (η : E3)) η).re) sigma2 :=
      integrable_S2 (((r c1).mul (r c4)).sub ((r c3).mul (r c2)))
    have I2 : Integrable (fun η : S2 => (u (S • (η : E3))).im * (fderiv ℝ w (S • (η : E3)) η).im -
        (w (S • (η : E3))).im * (fderiv ℝ u (S • (η : E3)) η).im) sigma2 :=
      integrable_S2 (((i c1).mul (i c4)).sub ((i c3).mul (i c2)))
    have I3 : Integrable (fun η : S2 => (u (S • (η : E3))).re * (fderiv ℝ w (S • (η : E3)) η).im -
        (w (S • (η : E3))).im * (fderiv ℝ u (S • (η : E3)) η).re) sigma2 :=
      integrable_S2 (((r c1).mul (i c4)).sub ((i c3).mul (r c2)))
    have I4 : Integrable (fun η : S2 => (u (S • (η : E3))).im * (fderiv ℝ w (S • (η : E3)) η).re -
        (w (S • (η : E3))).re * (fderiv ℝ u (S • (η : E3)) η).im) sigma2 :=
      integrable_S2 (((i c1).mul (r c4)).sub ((r c3).mul (i c2)))
    rw [← mul_sub, ← mul_add, ← integral_sub I1 I2, ← integral_add I3 I4]
    have hre := reCLM.integral_comp_comm hi
    have him := imCLM.integral_comp_comm hi
    simp only [reCLM_apply, imCLM_apply] at hre him
    have e2 : (S : ℂ) ^ 2 = ((S ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [e2]
    apply Complex.ext
    · rw [re_ofReal_mul, ← hre]
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
        add_zero, mul_one, sub_self]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      simp only [sub_re, mul_re]; ring
    · rw [im_ofReal_mul, ← him]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
        add_zero, zero_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      simp only [sub_im, mul_im]; ring
  rw [key R h1, key R' (by linarith), green_ext hr₁ h1 h2 u1 w1 u3 w3,
    green_ext hr₁ h1 h2 u2 w2 u4 w4, green_ext hr₁ h1 h2 u1 w2 u3 w4,
    green_ext hr₁ h1 h2 u2 w1 u4 w3]

/-! ## Separated solutions -/

/-- Sequences of spherical Bessel type: the derivative recurrence and the three-term recurrence -/
structure BSeq (z : ℕ → ℝ → ℂ) : Prop where
  der : ∀ l x, 0 < x → HasDerivAt (z l) (((l / x : ℝ) : ℂ) * z l x - z (l + 1) x) x
  rc : ∀ l x, 0 < x → z (l + 2) x = (((2 * l + 3) / x : ℝ) : ℂ) * z (l + 1) x - z l x

lemma bseq_j : BSeq fun l x => (sbj l x : ℂ) := by
  refine ⟨fun l x hx => ?_, fun l x hx => ?_⟩
  · have := (sbj_hasDerivAt l hx.ne').ofReal_comp
    convert this using 1; push_cast; ring
  · rw [sbj_rec' l hx.ne']; push_cast; ring

lemma bseq_h : BSeq hl := by
  refine ⟨fun l x hx => ?_, fun l x hx => ?_⟩
  · have h1 := (sbj_hasDerivAt l hx.ne').ofReal_comp
    have h2 := ((sby_hasDerivAt l hx.ne').ofReal_comp).const_mul I
    have h3 : HasDerivAt (hl l) _ x := h1.add h2
    refine h3.congr_deriv ?_
    show _ = ((l / x : ℝ) : ℂ) * ((sbj l x : ℂ) + I * (sby l x : ℂ)) -
      ((sbj (l + 1) x : ℂ) + I * (sby (l + 1) x : ℂ))
    push_cast; ring
  · simp only [hl]
    rw [sbj_rec' l hx.ne', sby_succ_succ]; push_cast; ring

lemma BSeq.der' {z : ℕ → ℝ → ℂ} (hz : BSeq z) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (z (l + 1)) (z l x - (((l + 2) / x : ℝ) : ℂ) * z (l + 1) x) x := by
  have h := hz.der (l + 1) x hx
  convert h using 1
  rw [show l + 1 + 1 = l + 2 from rfl, hz.rc l x hx]
  have : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  push_cast; field_simp; ring

lemma BSeq.smooth {z : ℕ → ℝ → ℂ} (hz : BSeq z) (n : ℕ) : ∀ l, ContDiffOn ℝ n (z l) (Ioi 0) := by
  induction n with
  | zero => exact fun l => contDiffOn_zero.2 fun x hx => (hz.der l x hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro l
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hz.der l x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have h1 : ContDiffOn ℝ n (fun x : ℝ => (((l : ℝ) / x : ℝ) : ℂ) * z l x - z (l + 1) x) (Ioi 0) := by
      refine ContDiffOn.sub (ContDiffOn.mul ?_ (ih l)) (ih (l + 1))
      exact ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_const.div contDiffOn_id fun x hx => (ne_of_gt hx))
    exact h1.congr fun x hx => (hz.der l x hx).deriv

/-- The radial factor `z_l(kr)/r^l` -/
noncomputable def rG (z : ℕ → ℝ → ℂ) (k : ℝ) (l : ℕ) (r : ℝ) : ℂ := ((r ^ l : ℝ) : ℂ)⁻¹ * z l (k * r)

/-- The separated solution `z_l(k|x|)|x|^{−l} p(x)` -/
noncomputable def wS (z : ℕ → ℝ → ℂ) (k : ℝ) (l : ℕ) (p : E3 → ℝ) (x : E3) : ℂ :=
  rG z k l ‖x‖ * (p x : ℂ)

section Sep

variable {z : ℕ → ℝ → ℂ} (hz : BSeq z) {k : ℝ} (hk : 0 < k) (l : ℕ)
include hz hk

lemma rG_der {r : ℝ} (hr : 0 < r) :
    HasDerivAt (rG z k l) (-(k : ℂ) * (((r ^ l : ℝ) : ℂ)⁻¹ * z (l + 1) (k * r))) r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 : HasDerivAt (fun r : ℝ => ((r ^ l : ℝ) : ℂ)⁻¹)
      (-((l * r ^ (l - 1) : ℝ) : ℂ) / ((r ^ l : ℝ) : ℂ) ^ 2) r :=
    ((hasDerivAt_pow l r).ofReal_comp).inv (by exact_mod_cast (pow_pos hr l).ne')
  have h2 : HasDerivAt (fun r : ℝ => z l (k * r))
      (k • ((((l / (k * r) : ℝ)) : ℂ) * z l (k * r) - z (l + 1) (k * r))) r := by
    have h3 : HasDerivAt (fun r : ℝ => k * r) k r := by simpa using (hasDerivAt_id r).const_mul k
    exact (hz.der l (k * r) (mul_pos hk hr)).scomp r h3
  have h := h1.mul h2
  refine h.congr_deriv ?_
  have e : ((l : ℝ) * r ^ (l - 1) : ℝ) = l / r * r ^ l := by
    cases l with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; field_simp
  rw [e, real_smul]
  push_cast
  field_simp
  ring

/-- The derivative of `r ↦ −k z_{l+1}(kr)/r^l` -/
lemma rG_der2 {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => -(k : ℂ) * (((r ^ l : ℝ) : ℂ)⁻¹ * z (l + 1) (k * r)))
      (-(k : ℂ) ^ 2 * rG z k l r - (((2 * l + 2) / r : ℝ) : ℂ) *
        (-(k : ℂ) * (((r ^ l : ℝ) : ℂ)⁻¹ * z (l + 1) (k * r)))) r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 : HasDerivAt (fun r : ℝ => ((r ^ l : ℝ) : ℂ)⁻¹)
      (-((l * r ^ (l - 1) : ℝ) : ℂ) / ((r ^ l : ℝ) : ℂ) ^ 2) r :=
    ((hasDerivAt_pow l r).ofReal_comp).inv (by exact_mod_cast (pow_pos hr l).ne')
  have h2 : HasDerivAt (fun r : ℝ => z (l + 1) (k * r))
      (k • (z l (k * r) - ((((l + 2) / (k * r) : ℝ)) : ℂ) * z (l + 1) (k * r))) r := by
    have h3 : HasDerivAt (fun r : ℝ => k * r) k r := by simpa using (hasDerivAt_id r).const_mul k
    exact (hz.der' l (mul_pos hk hr)).scomp r h3
  have h := (h1.mul h2).const_mul (-(k : ℂ))
  refine h.congr_deriv ?_
  have e : ((l : ℝ) * r ^ (l - 1) : ℝ) = l / r * r ^ l := by
    cases l with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; field_simp
  rw [e, real_smul, rG]
  push_cast
  field_simp
  ring

lemma rG_cd {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 2 (rG z k l) r := by
  have h1 : ContDiffAt ℝ 2 (fun r : ℝ => ((r ^ l : ℝ) : ℂ)⁻¹) r :=
    (ofRealCLM.contDiff.contDiffAt.comp r (contDiff_id.pow l).contDiffAt).inv
      (by
        show ((r ^ l : ℝ) : ℂ) ≠ 0
        exact_mod_cast (pow_pos hr l).ne')
  have h2 : ContDiffAt ℝ 2 (z l) (k * r) := by
    have := (hz.smooth 2 l).contDiffAt (Ioi_mem_nhds (mul_pos hk hr))
    exact_mod_cast this
  exact h1.mul (h2.comp r (contDiffAt_const.mul contDiffAt_id))

/-- **The separated solution satisfies the Helmholtz equation** -/
lemma wS_ext {p : E3 → ℝ} (hp : SH l p) : ExtSol k 0 (wS z k l p) := by
  intro x hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 hx
  have hpc : ContDiff ℝ 2 fun y => (p y : ℂ) := ofRealCLM.contDiff.comp hp.1.c2
  have reg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun y : E3 => rG z k l ‖y‖) y := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    exact (rG_cd hz hk l (norm_pos_iff.2 hy)).comp y (contDiffAt_norm ℝ hy)
  refine ⟨reg.self_of_nhds.mul hpc.contDiffAt, ?_⟩
  have hpos : ∀ᶠ t in 𝓝 ‖x‖, (0 : ℝ) < t := Ioi_mem_nhds hx
  have h1 : ∀ᶠ t in 𝓝 ‖x‖, HasDerivAt (rG z k l)
      ((fun r : ℝ => -(k : ℂ) * (((r ^ l : ℝ) : ℂ)⁻¹ * z (l + 1) (k * r))) t) t :=
    hpos.mono fun t ht => rG_der hz hk l ht
  have hL := laplacian_radial (E := E3) (ψ'' := fun r => -(k : ℂ) ^ 2 * rG z k l r -
      (((2 * l + 2) / r : ℝ) : ℂ) * (-(k : ℂ) * (((r ^ l : ℝ) : ℂ)⁻¹ * z (l + 1) (k * r)))) hx0
    (hpos.mono fun t ht => rG_cd hz hk l ht) h1 (rG_der2 hz hk l hx)
  have hΔp : Δ (fun y => (p y : ℂ)) x = 0 := by
    have : Δ (fun y => (p y : ℂ)) x = ((Δ p x : ℝ) : ℂ) := laplacian_clm_comp ofRealCLM hp.1.c2 x
    rw [this, hp.2]; simp
  have hd : ∀ v, fderiv ℝ (fun y => (p y : ℂ)) x v = ((fderiv ℝ p x v : ℝ) : ℂ) := fun v => by
    have := (ofRealCLM.hasFDerivAt.comp x (hp.1.c2.differentiable (by norm_num) x).hasFDerivAt).fderiv
    rw [show (fun y => (p y : ℂ)) = ofRealCLM ∘ p from rfl, this]; rfl
  have hs : ∑ i, ⟪x, bas E3 i⟫_ℝ * fderiv ℝ p x (bas E3 i) = l * p x := by
    rw [← hp.1.euler x]
    conv_rhs => rw [← (bas E3).sum_repr' x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, real_inner_comm]
    congr 2
    exact congrArg _ ((bas E3).sum_repr' x).symm
  show Δ (fun y => rG z k l ‖y‖ * (p y : ℂ)) x = _
  have hf3 : ((finrank ℝ E3 : ℕ) : ℝ) = 3 := by rw [finE3]; norm_num
  rw [laplacian_mul reg (Eventually.of_forall fun y => hpc.contDiffAt), hΔp, hL, hf3]
  set D : ℂ := -(k : ℂ) * (((‖x‖ ^ l : ℝ) : ℂ)⁻¹ * z (l + 1) (k * ‖x‖)) with hD
  have hx' : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hs2 : ∑ i, fderiv ℝ (fun y : E3 => rG z k l ‖y‖) x (bas E3 i) *
      fderiv ℝ (fun y => (p y : ℂ)) x (bas E3 i) = ((l * p x / ‖x‖ : ℝ) : ℂ) * D := by
    simp_rw [fderiv_radial hx0 h1.self_of_nhds, hd, real_smul]
    rw [← hs, Finset.sum_div]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hD]; push_cast; ring
  rw [hs2]
  simp only [wS, real_smul]
  push_cast
  field_simp
  ring

end Sep

end PaperVerify.IM3

#print axioms PaperVerify.IM3.wS_ext
#print axioms PaperVerify.IM3.bC_const
