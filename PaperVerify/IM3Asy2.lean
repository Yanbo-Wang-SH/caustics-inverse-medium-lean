import PaperVerify.IM3Asy

/-!
# Splitting of the time integral

* `mF_norm`, `tail_int`: the tail of the model outside the window;
* `asym_core`: `JJ = ∫₀^T I(σ)dσ` is split into two parts outside the window, the difference from
  the model inside the window, and the tail of the model.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

lemma mph_exp_le {c₂ E0 lam : ℝ} (hc₂' : c₂ ≤ 1) {M0 : Mt} (hM0 : ‖M0‖ ≤ E0)
    (hl : E0 + 1 ≤ lam) (h0 : ∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf M0 v).im) {k : ℝ} (hk : 0 < k)
    (e D u : E3) :
    ‖Complex.exp (Complex.I * k * mph lam M0 e D u)‖ ≤
      Real.exp (-(c₂ / 2 * k * (‖u‖ ^ 2 + ‖u + D‖ ^ 2))) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have hre : (Complex.I * k * mph lam M0 e D u).re = -(k * (mph lam M0 e D u).im) := by
    rw [mul_comm Complex.I, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
  rw [hre, mph_im]
  have a1 := h0 (u + D)
  have a2 : (qf M0 u).im ≤ E0 * ‖u‖ ^ 2 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans ((qf_norm M0 u).trans
      (mul_le_mul_of_nonneg_right hM0 (by positivity)))
  have a3 := mul_nonneg (sub_nonneg.2 hl) (sq_nonneg ‖u‖)
  have a4 := mul_nonneg (sub_nonneg.2 hc₂') (sq_nonneg ‖u‖)
  have a5 : c₂ / 2 * (‖u‖ ^ 2 + ‖u + D‖ ^ 2) ≤
      (qf M0 (u + D)).im / 2 - (qf M0 u).im / 2 + lam * ‖u‖ ^ 2 / 2 := by
    linarith
  have := mul_le_mul_of_nonneg_left a5 hk.le
  linarith

/-- `env_int` in the form centred at the origin and at `−D` -/
lemma env_int0 {c : ℝ} (hc : 0 < c) (D : E3) :
    Integrable (fun u : E3 => Real.exp (-(c * (‖u‖ ^ 2 + ‖u + D‖ ^ 2)))) ∧
    ∫ u : E3, Real.exp (-(c * (‖u‖ ^ 2 + ‖u + D‖ ^ 2))) ≤
      (Real.pi / (c / 2)) ^ ((3 : ℝ) / 2) * Real.exp (-(c / 4 * ‖D‖ ^ 2)) := by
  obtain ⟨ei, eb⟩ := env_int hc (0 : E3) (-D)
  have key : (fun x : E3 => Real.exp (-(c * (‖x - 0‖ ^ 2 + ‖x - -D‖ ^ 2)))) =
      fun u : E3 => Real.exp (-(c * (‖u‖ ^ 2 + ‖u + D‖ ^ 2))) := by
    funext u; rw [sub_zero, sub_neg_eq_add]
  have k2 : ‖(0 : E3) - -D‖ = ‖D‖ := by rw [zero_sub, neg_neg]
  rw [key] at ei eb
  rw [k2] at eb
  exact ⟨ei, eb⟩

lemma mF_norm {c₂ E0 lam : ℝ} (hc₂ : 0 < c₂) (hc₂' : c₂ ≤ 1) {M0 : Mt} (hM0 : ‖M0‖ ≤ E0)
    (hl : E0 + 1 ≤ lam) (h0 : ∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf M0 v).im) {k : ℝ} (hk : 0 < k)
    (e D0 ps : E3) (s : ℝ) :
    ‖mF k lam M0 e D0 ps s‖ ≤ (Real.pi / (c₂ / 4)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) *
      Real.exp (-(c₂ / 8 * k * ‖D0 - s • ps‖ ^ 2)) := by
  obtain ⟨ei, eb⟩ := env_int0 (by positivity : 0 < c₂ / 2 * k) (D0 - s • ps)
  have h1 : ‖∫ u : E3, Complex.exp (Complex.I * k * mph lam M0 e (D0 - s • ps) u)‖ ≤
      ∫ u : E3, Real.exp (-(c₂ / 2 * k * (‖u‖ ^ 2 + ‖u + (D0 - s • ps)‖ ^ 2))) :=
    norm_integral_le_of_norm_le ei (Eventually.of_forall fun u =>
      mph_exp_le hc₂' hM0 hl h0 hk e (D0 - s • ps) u)
  have e1 : c₂ / 2 * k / 2 = c₂ / 4 * k := by ring
  have e2 : c₂ / 2 * k / 4 = c₂ / 8 * k := by ring
  rw [e1, rpow32 (by positivity) hk, e2] at eb
  exact h1.trans eb

lemma tail_int {c₂ E0 lam τ : ℝ} (hc₂ : 0 < c₂) (hc₂' : c₂ ≤ 1) {M0 : Mt} (hM0 : ‖M0‖ ≤ E0)
    (hl : E0 + 1 ≤ lam) (h0 : ∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf M0 v).im) (hτ : 0 < τ) {k : ℝ}
    (hk : 0 < k) (e D0 ps : E3) (hp : ‖ps‖ = 1) (hD : ‖D0‖ ≤ τ / 2) :
    ‖∫ s in (Ioc (-τ) τ)ᶜ, mF k lam M0 e D0 ps s‖ ≤
      (Real.pi / (c₂ / 4)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) *
        Real.exp (-(c₂ * τ ^ 2 / 64 * k)) * (Real.sqrt (Real.pi / (c₂ / 64)) * (Real.sqrt k)⁻¹) := by
  have hb : 0 < c₂ / 64 * k := by positivity
  have ig : Integrable fun s : ℝ => Real.exp (-(c₂ / 64 * k) * s ^ 2) := integrable_exp_neg_mul_sq hb
  have hpt : ∀ s ∈ (Ioc (-τ) τ)ᶜ, ‖mF k lam M0 e D0 ps s‖ ≤
      (Real.pi / (c₂ / 4)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) *
        Real.exp (-(c₂ * τ ^ 2 / 64 * k)) * Real.exp (-(c₂ / 64 * k) * s ^ 2) := by
    intro s hs
    have hs' : τ ≤ |s| := by
      by_contra hc
      push Not at hc
      exact hs ⟨(abs_lt.1 hc).1, (abs_lt.1 hc).2.le⟩
    have h1 := mF_norm hc₂ hc₂' hM0 hl h0 hk e D0 ps s
    have h2 : |s| / 2 ≤ ‖D0 - s • ps‖ := by
      have h3 := norm_sub_norm_le (s • ps) D0
      rw [norm_smul, hp, mul_one, Real.norm_eq_abs, norm_sub_rev] at h3
      linarith
    have h4 : s ^ 2 / 4 ≤ ‖D0 - s • ps‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h2 2
      rw [div_pow, sq_abs] at this; linarith
    have h5 : τ ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ hτ.le hs' 2
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ c₂ / 8 * k)
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ c₂ / 64 * k)
    have hexp : Real.exp (-(c₂ / 8 * k * ‖D0 - s • ps‖ ^ 2)) ≤
        Real.exp (-(c₂ * τ ^ 2 / 64 * k)) * Real.exp (-(c₂ / 64 * k) * s ^ 2) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith
    calc _ ≤ (Real.pi / (c₂ / 4)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) *
          Real.exp (-(c₂ / 8 * k * ‖D0 - s • ps‖ ^ 2)) := h1
      _ ≤ (Real.pi / (c₂ / 4)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) *
          (Real.exp (-(c₂ * τ ^ 2 / 64 * k)) * Real.exp (-(c₂ / 64 * k) * s ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  have h1 := norm_integral_le_of_norm_le (μ := volume.restrict (Ioc (-τ) τ)ᶜ)
    ((ig.const_mul ((Real.pi / (c₂ / 4)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) *
      Real.exp (-(c₂ * τ ^ 2 / 64 * k)))).restrict)
    ((ae_restrict_iff' measurableSet_Ioc.compl).2 (Eventually.of_forall hpt))
  refine h1.trans ?_
  have h2 : ∫ s in (Ioc (-τ) τ)ᶜ, (Real.pi / (c₂ / 4)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) *
      Real.exp (-(c₂ * τ ^ 2 / 64 * k)) * Real.exp (-(c₂ / 64 * k) * s ^ 2) ≤
      ∫ s, (Real.pi / (c₂ / 4)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) *
        Real.exp (-(c₂ * τ ^ 2 / 64 * k)) * Real.exp (-(c₂ / 64 * k) * s ^ 2) :=
    setIntegral_le_integral (ig.const_mul _) (Eventually.of_forall fun s => by positivity)
  refine h2.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_gaussian, sqrt_div_k (by positivity) hk]

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a b : E3} {w : ℝ} {X Y : ℝ → Mt}

set_option maxHeartbeats 1600000 in
/-- **The splitting** -/
theorem asym_core (hn : 𝒩.mem n) (h : St a b) (hL : LinSys (Wr n a b) w X Y) (k : ℝ) {G : E3 → ℂ}
    (hG : Continuous G) {Ts τ : ℝ} (hτ : 0 < τ) (hlo : τ ≤ Ts) (hhi : Ts + τ ≤ Tb 𝒩) (Ae : ℂ)
    {F : ℝ → ℂ} (hF : Integrable F) {bo gw : ℝ → ℝ} {Bo Bw Bt : ℝ} (hboc : Continuous bo)
    (hbo0 : ∀ σ, 0 ≤ bo σ) (hboI : ∫ σ in (0:ℝ)..Tb 𝒩, bo σ ≤ Bo)
    (Hout : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → τ ≤ |σ - Ts| →
      ‖∫ x, G x * bm k (traj n (a, b)) X Y σ x‖ ≤ bo σ)
    (hgwi : Integrable gw) (hgw0 : ∀ s, 0 ≤ gw s) (hgwI : ∫ s, gw s ≤ Bw)
    (Hwin : ∀ s, |s| ≤ τ → ‖(∫ x, G x * bm k (traj n (a, b)) X Y (Ts + s) x) - Ae * F s‖ ≤ gw s)
    (Htail : ‖Ae‖ * ‖∫ s in (Ioc (-τ) τ)ᶜ, F s‖ ≤ Bt) :
    ‖JJ 𝒩 k G (traj n (a, b)) X Y - Ae * ∫ s, F s‖ ≤ 2 * Bo + Bw + Bt := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have cI := B1_cont (a := a) (b := b) hn hL k hG
  have heq : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x =
      ∫ x, G x * bm k (traj n (a, b)) X Y σ x := fun σ h0 hσ =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [bm_zero (far_K h hn h0 hσ hx).le, mul_zero]
  have eJ : JJ 𝒩 k G (traj n (a, b)) X Y =
      ∫ σ in (0:ℝ)..Tb 𝒩, ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x := by
    rw [JJ]
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    rw [uIcc_of_le hT] at hσ
    exact (heq σ hσ.1 hσ.2).symm
  have s1 := intervalIntegral.integral_add_adjacent_intervals (cI.intervalIntegrable (μ := volume) 0 (Ts - τ))
    (cI.intervalIntegrable (Ts - τ) (Ts + τ))
  have s2 := intervalIntegral.integral_add_adjacent_intervals (cI.intervalIntegrable (μ := volume) 0 (Ts + τ))
    (cI.intervalIntegrable (Ts + τ) (Tb 𝒩))
  have sw : ∫ σ in (Ts - τ)..(Ts + τ), ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x =
      ∫ s in (-τ)..τ, ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y (Ts + s) x := by
    rw [show Ts - τ = Ts + -τ by ring]
    exact (intervalIntegral.integral_comp_add_left
      (fun σ => ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x) Ts).symm
  have sF := integral_add_compl (measurableSet_Ioc (a := -τ) (b := τ)) hF
  have sF2 : ∫ s in Ioc (-τ) τ, F s = ∫ s in (-τ)..τ, F s :=
    (intervalIntegral.integral_of_le (by linarith)).symm
  have cIs : Continuous fun s => ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y (Ts + s) x :=
    cI.comp (continuous_const.add continuous_id)
  have sub : (∫ s in (-τ)..τ, ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y (Ts + s) x) -
      Ae * ∫ s in (-τ)..τ, F s =
      ∫ s in (-τ)..τ, ((∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y (Ts + s) x) - Ae * F s) := by
    rw [intervalIntegral.integral_sub (cIs.intervalIntegrable _ _)
      ((hF.const_mul Ae).intervalIntegrable), intervalIntegral.integral_const_mul]
  have e : JJ 𝒩 k G (traj n (a, b)) X Y - Ae * ∫ s, F s =
      (∫ σ in (0:ℝ)..(Ts - τ), ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x) +
      (∫ σ in (Ts + τ)..Tb 𝒩, ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x) +
      (∫ s in (-τ)..τ, ((∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y (Ts + s) x) - Ae * F s)) -
      Ae * ∫ s in (Ioc (-τ) τ)ᶜ, F s := by
    rw [eJ, ← s2, ← s1, sw, ← sF, sF2, ← sub]
    ring
  rw [e]
  have hboi : ∀ u v : ℝ, IntervalIntegrable bo volume u v := fun u v => hboc.intervalIntegrable u v
  have hbo0' : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) (Tb 𝒩))] bo := Eventually.of_forall hbo0
  have b1 : ‖∫ σ in (0:ℝ)..(Ts - τ), ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x‖ ≤ Bo := by
    have p1 : ∀ σ ∈ Ioc (0:ℝ) (Ts - τ),
        ‖∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x‖ ≤ bo σ := fun σ hσ => by
      rw [heq σ hσ.1.le (by linarith [hσ.2])]
      exact Hout σ hσ.1.le (by linarith [hσ.2]) (le_abs.2 (Or.inr (by linarith [hσ.2])))
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : (0:ℝ) ≤ Ts - τ)
      (Eventually.of_forall p1) (hboi _ _)
    exact h1.trans ((intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      hbo0' (hboi _ _)).trans hboI)
  have b2 : ‖∫ σ in (Ts + τ)..Tb 𝒩, ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x‖ ≤ Bo := by
    have p1 : ∀ σ ∈ Ioc (Ts + τ) (Tb 𝒩),
        ‖∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x‖ ≤ bo σ := fun σ hσ => by
      rw [heq σ (by linarith [hσ.1]) hσ.2]
      exact Hout σ (by linarith [hσ.1]) hσ.2 (le_abs.2 (Or.inl (by linarith [hσ.1])))
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hhi
      (Eventually.of_forall p1) (hboi _ _)
    exact h1.trans ((intervalIntegral.integral_mono_interval (by linarith) hhi le_rfl
      hbo0' (hboi _ _)).trans hboI)
  have b3 : ‖∫ s in (-τ)..τ, ((∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y (Ts + s) x) -
      Ae * F s)‖ ≤ Bw := by
    have p1 : ∀ s ∈ Ioc (-τ) τ, ‖(∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y (Ts + s) x) -
        Ae * F s‖ ≤ gw s := fun s hs => by
      rw [heq (Ts + s) (by linarith [hs.1]) (by linarith [hs.2])]
      exact Hwin s (abs_le.2 ⟨hs.1.le, hs.2⟩)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (by linarith : -τ ≤ τ)
      (Eventually.of_forall p1) hgwi.intervalIntegrable
    refine h1.trans (le_trans ?_ hgwI)
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hgwi (Eventually.of_forall hgw0)
  have b4 : ‖Ae * ∫ s in (Ioc (-τ) τ)ᶜ, F s‖ ≤ Bt := by rw [norm_mul]; exact Htail
  have t1 := norm_sub_le
    ((∫ σ in (0:ℝ)..(Ts - τ), ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x) +
      (∫ σ in (Ts + τ)..Tb 𝒩, ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x) +
      (∫ s in (-τ)..τ, ((∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y (Ts + s) x) - Ae * F s)))
    (Ae * ∫ s in (Ioc (-τ) τ)ᶜ, F s)
  have t2 := norm_add_le
    ((∫ σ in (0:ℝ)..(Ts - τ), ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x) +
      (∫ σ in (Ts + τ)..Tb 𝒩, ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x))
    (∫ s in (-τ)..τ, ((∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y (Ts + s) x) - Ae * F s))
  have t3 := norm_add_le
    (∫ σ in (0:ℝ)..(Ts - τ), ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x)
    (∫ σ in (Ts + τ)..Tb 𝒩, ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x)
  linarith

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.tail_int
#print axioms PaperVerify.IM3.asym_core
