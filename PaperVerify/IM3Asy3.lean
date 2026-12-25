import PaperVerify.IM3Asy2

/-!
# Asymptotics when the ray crosses a wave packet

* `q0_re`: the coefficient of `s²` in the model integral has negative real part (this follows from
  the Gaussian decay of the model; no extra condition on `lam` is needed);
* `Cross`: near time `Ts` the ray passes through a neighbourhood of `y` along a free straight line,
  and otherwise it stays away from `(y,−q)`;
* `asym`: a bound for the difference between `JJ` and the Gaussian model integral.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

lemma re_quad (A B C : ℂ) (s : ℝ) :
    (A * (s : ℂ) ^ 2 + B * s + C).re = A.re * s ^ 2 + B.re * s + C.re := by
  have e : ((s : ℂ)) ^ 2 = ((s ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.add_re, Complex.add_re, e, Complex.re_mul_ofReal, Complex.re_mul_ofReal]

lemma ph_one (k Ss : ℝ) (p d : E3) :
    ‖Complex.exp (Complex.I * k * ((Ss : ℂ) + ∑ i, ((p i : ℝ) : ℂ) * ((d i : ℝ) : ℂ)))‖ = 1 := by
  have e : (Ss : ℂ) + ∑ i, ((p i : ℝ) : ℂ) * ((d i : ℝ) : ℂ) = ((Ss + ∑ i, p i * d i : ℝ) : ℂ) := by
    simp only [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [e, mul_assoc, ← Complex.ofReal_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

/-- The coefficient of `s²` has negative real part -/
lemma q0_re {c₂ E0 lam : ℝ} (hc₂ : 0 < c₂) (hc₂' : c₂ ≤ 1) {M0 : Mt}
    (hs : ∀ i j, M0 i j = M0 j i) (hM0 : ‖M0‖ ≤ E0) (hE0 : 0 ≤ E0) (hl : E0 + 1 ≤ lam)
    (h0 : ∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf M0 v).im) {ps : E3} (hp : ‖ps‖ = 1) :
    (q0 lam M0 ps).re < 0 := by
  have hlam : 0 < lam := by linarith
  by_contra hc
  push Not at hc
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = ((1 : ℝ) : ℂ) * q0 lam M0 ps := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = ((1 : ℝ) : ℂ) * q1 lam M0 0 0 ps := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℂ, Cc = ((1 : ℝ) : ℂ) * q2 lam M0 0 0 := ⟨_, rfl⟩
  have hAre : 0 ≤ A.re := by rw [hA, Complex.re_ofReal_mul, one_mul]; exact hc
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℂ,
      Kc = ((Real.pi : ℂ) / ((1 * lam / 2 : ℝ) : ℂ)) ^ ((3 : ℂ) / 2) := ⟨_, rfl⟩
  have hK : 0 < ‖Kc‖ := by
    rw [hKc, norm_pos_iff, Complex.cpow_def_of_ne_zero (div_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) (Complex.ofReal_ne_zero.2 (by positivity)))]
    exact Complex.exp_ne_zero _
  obtain ⟨R, hR⟩ : ∃ R : ℝ,
      R = (Real.pi / (c₂ / 4)) ^ ((3 : ℝ) / 2) * ((1 : ℝ)⁻¹ * (Real.sqrt 1)⁻¹) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have key : ∀ s : ℝ, ‖Kc‖ * Real.exp (A.re * s ^ 2 + B.re * s + Cc.re) ≤
      R * Real.exp (-(c₂ / 8 * s ^ 2)) := by
    intro s
    have h1 := mF_norm hc₂ hc₂' hM0 hl h0 one_pos (0 : E3) 0 ps s
    rw [mF_eq hs one_pos hlam, ← hKc, ← hA, ← hB, ← hCc, norm_mul, Complex.norm_exp, re_quad,
      ← hR] at h1
    have h2 : ‖(0 : E3) - s • ps‖ ^ 2 = s ^ 2 := by
      rw [zero_sub, norm_neg, norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs]
    have h3 : c₂ / 8 * 1 * s ^ 2 = c₂ / 8 * s ^ 2 := by ring
    rw [h2, h3] at h1
    exact h1
  have key2 : ∀ s : ℝ, ‖Kc‖ * Real.exp Cc.re ≤ R * Real.exp (-(c₂ / 8 * s ^ 2)) := by
    intro s
    have hA2 := mul_nonneg hAre (sq_nonneg s)
    rcases le_total 0 (B.re * s) with hb | hb
    · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le) (key s)
      linarith
    · have h1 := key (-s)
      rw [neg_sq] at h1
      have e : B.re * (-s) = -(B.re * s) := by ring
      refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le) h1
      linarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ‖Kc‖ * Real.exp Cc.re := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  obtain ⟨s, hs1⟩ : ∃ s : ℝ, s = max 1 (8 * R / (c₂ * P)) := ⟨_, rfl⟩
  have hs1' : 1 ≤ s := by rw [hs1]; exact le_max_left _ _
  have hs2 : 8 * R / (c₂ * P) ≤ s := by rw [hs1]; exact le_max_right _ _
  have hss : s ≤ s ^ 2 := by nlinarith
  have ht : R / P ≤ c₂ / 8 * s ^ 2 := by
    have e : R / P = c₂ / 8 * (8 * R / (c₂ * P)) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left (hs2.trans hss) (by positivity)
  have h3 := key2 s
  rw [← hP] at h3
  have h4 : Real.exp (-(c₂ / 8 * s ^ 2)) ≤ (c₂ / 8 * s ^ 2 + 1)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)
  have h5 : P * (c₂ / 8 * s ^ 2 + 1) ≤ R := by
    have h6 := h3.trans (mul_le_mul_of_nonneg_left h4 hR0)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at h6
    exact h6
  have h7 : R ≤ P * (c₂ / 8 * s ^ 2) := by
    rw [div_le_iff₀ hP0] at ht; linarith
  nlinarith

/-- Crossing data: for `|σ−Ts|≤τ` the ray is outside the scatterer (a straight line with unit speed)
and `y` is within `τ/2` of `x(Ts)`; outside the window either the position is at distance at least `ρ`
from `y`, or the momentum is at distance at least `ρ` from `−q`. -/
def Cross (𝒩 : CausticClass) (n : E3 → ℝ) (a b y q : E3) (Ts τ ρ : ℝ) : Prop :=
  τ ≤ Ts ∧ Ts + τ ≤ Tb 𝒩 ∧ (∀ σ, |σ - Ts| ≤ τ → 𝒩.r₀ < ‖(traj n (a, b) σ).1‖) ∧
  ‖y - (traj n (a, b) Ts).1‖ ≤ τ / 2 ∧
  ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → τ ≤ |σ - Ts| →
    ρ ≤ ‖y - (traj n (a, b) σ).1‖ ∨ ρ ≤ ‖(traj n (a, b) σ).2 + q‖

set_option maxHeartbeats 1600000 in
/-- **Crossing asymptotics** -/
theorem asym (𝒩 : CausticClass) (w₀ : ℝ) {c₂ E0 lam τ ρ : ℝ} (hc₂ : 0 < c₂) (hc₂' : c₂ ≤ 1)
    (hcT : c₂ ≤ 1 / eT w₀ (Tb 𝒩) ^ 2) (hE0 : 0 ≤ E0) (hl : E0 + 1 ≤ lam) (hτ : 0 < τ)
    (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 𝒩.mem n → ∀ a b, St a b → ∀ X Y, LinSys (Wr n a b) w₀ X Y →
    ∀ k : ℝ, 1 ≤ k → ∀ (y q : E3) (M0 : Mt), (∀ i j, M0 i j = M0 j i) → ‖M0‖ ≤ E0 →
    (∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf M0 v).im) → ∀ Ts : ℝ, Cross 𝒩 n a b y q Ts τ ρ →
    ‖JJ 𝒩 k (pk k y q (Nl lam M0)) (traj n (a, b)) X Y -
      AA X Y Ts * Complex.exp (Complex.I * k * ((SS (traj n (a, b)) Ts : ℂ) +
        ∑ i, (((traj n (a, b) Ts).2 i : ℝ) : ℂ) * (((y - (traj n (a, b) Ts).1) i : ℝ) : ℂ))) *
        ∫ s, mF k lam M0 ((traj n (a, b) Ts).2 + q) (y - (traj n (a, b) Ts).1)
          (traj n (a, b) Ts).2 s‖ ≤
      C * k⁻¹ ^ 2 * ((Real.sqrt k)⁻¹ + ‖y - (traj n (a, b) Ts).1‖ + ‖Mm X Y Ts - M0‖) := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have hlam : 0 < lam := by linarith
  obtain ⟨ca, Ca, hca, hCa, Habs⟩ := ovl_abs 𝒩 w₀
  obtain ⟨co, Co, hco, hCo, Hosc⟩ := ovl_osc 𝒩 w₀ (9 * lam + E0)
  obtain ⟨Cg1, hCg1, Hg1⟩ := gauss_time 𝒩 (by positivity : 0 < ca / 2)
  obtain ⟨Cg2, hCg2, Hg2⟩ := gauss_time 𝒩 hco
  obtain ⟨D1, hD1, HD1⟩ := pow_exp 1 (by positivity : 0 < ca * ρ ^ 2 / 2)
  obtain ⟨D2, hD2, HD2⟩ := pow_exp 1 (by positivity : 0 < c₂ * τ ^ 2 / 64)
  obtain ⟨CA, hCAdef⟩ : ∃ CA : ℝ, CA = Real.exp (3 / 2 * eT w₀ (Tb 𝒩) ^ 2 * Tb 𝒩) := ⟨_, rfl⟩
  have hCA : 0 < CA := by rw [hCAdef]; positivity
  obtain ⟨LA, hLAdef⟩ : ∃ LA : ℝ, LA = CA * (3 / 2 * eT w₀ (Tb 𝒩) ^ 2) := ⟨_, rfl⟩
  have hLA : 0 ≤ LA := by rw [hLAdef]; positivity
  obtain ⟨LM, hLMdef⟩ : ∃ LM : ℝ, LM = |w₀| + eT w₀ (Tb 𝒩) ^ 2 * eT w₀ (Tb 𝒩) ^ 2 := ⟨_, rfl⟩
  have hLM : 0 ≤ LM := by rw [hLMdef]; positivity
  obtain ⟨Cw, hCw, Hw⟩ := win_int hc₂ hc₂' hCA.le hLA hLM
  obtain ⟨C1, hC1def⟩ : ∃ C1 : ℝ, C1 = Ca * D1 + Co / ρ := ⟨_, rfl⟩
  have hC1 : 0 < C1 := by rw [hC1def]; positivity
  obtain ⟨Cp, hCpdef⟩ : ∃ Cp : ℝ, Cp = (Real.pi / (c₂ / 4)) ^ ((3 : ℝ) / 2) := ⟨_, rfl⟩
  have hCp : 0 < Cp := by rw [hCpdef]; positivity
  obtain ⟨S32, hS32def⟩ : ∃ S : ℝ, S = Real.sqrt (Real.pi / (c₂ / 32)) := ⟨_, rfl⟩
  have hS32 : 0 < S32 := by rw [hS32def]; exact Real.sqrt_pos.2 (by positivity)
  obtain ⟨S64, hS64def⟩ : ∃ S : ℝ, S = Real.sqrt (Real.pi / (c₂ / 64)) := ⟨_, rfl⟩
  have hS64 : 0 < S64 := by rw [hS64def]; exact Real.sqrt_pos.2 (by positivity)
  refine ⟨2 * (C1 * (Cg1 + Cg2)) + Cw * S32 + CA * Cp * S64 * D2, by positivity, ?_⟩
  intro n hn a b h X Y hL k hk y q M0 hsym hM0 h0 Ts hX
  obtain ⟨hlo, hhi, hfree, hD0, hout⟩ := hX
  have hk0 : 0 < k := by linarith
  obtain ⟨hp, hwin⟩ := win_free hn h hτ.le hfree
  obtain ⟨xs, hxs⟩ : ∃ xs : E3, xs = (traj n (a, b) Ts).1 := ⟨_, rfl⟩
  obtain ⟨ps, hps⟩ : ∃ ps : E3, ps = (traj n (a, b) Ts).2 := ⟨_, rfl⟩
  rw [← hxs, ← hps] at hwin ⊢
  rw [← hxs] at hD0
  rw [← hps] at hp
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hr1 : (Real.sqrt k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hk)
  have hkr : k⁻¹ ≤ (Real.sqrt k)⁻¹ := by
    refine inv_anti₀ hsk ?_
    calc Real.sqrt k ≤ Real.sqrt k * Real.sqrt k := by nlinarith [Real.one_le_sqrt.2 hk]
      _ = k := Real.mul_self_sqrt hk0.le
  have hrr : (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ = k⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hk0.le]
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = ‖Mm X Y Ts - M0‖ := ⟨_, rfl⟩
  have hm₀0 : 0 ≤ m₀ := by rw [hm₀]; positivity
  rw [← hm₀]
  have hNp := Nl_pos hM0 hl
  have hNn : ‖Nl lam M0‖ ≤ 9 * lam + E0 := Nl_norm hM0 hlam.le
  have hGc : Continuous (pk k y q (Nl lam M0)) := by
    have := ((chc_smooth y).mul (gp_smooth k 1 0 y q (Nl lam M0))).continuous
    exact this
  obtain ⟨Ae, hAe⟩ : ∃ Ae : ℂ, Ae = AA X Y Ts * Complex.exp (Complex.I * k *
      ((SS (traj n (a, b)) Ts : ℂ) + ∑ i, ((ps i : ℝ) : ℂ) * (((y - xs) i : ℝ) : ℂ))) := ⟨_, rfl⟩
  rw [← hAe]
  have hAA : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ‖AA X Y σ‖ ≤ CA := fun σ h0' hσ => by
    rw [hCAdef]; exact (AA_bound hL h0' hσ).2
  have hTs0 : 0 ≤ Ts := by linarith
  have hTsT : Ts ≤ Tb 𝒩 := by linarith
  have hAen : ‖Ae‖ ≤ CA := by
    rw [hAe, norm_mul, ph_one, mul_one]; exact hAA Ts hTs0 hTsT
  have hq0 := q0_re hc₂ hc₂' hsym hM0 hE0 hl h0 hp
  have hF := mF_int hsym hk0 hlam (ps + q) (y - xs) ps hq0
  -- outside the window
  obtain ⟨bo, hbo⟩ : ∃ bo : ℝ → ℝ, bo = fun σ =>
      C1 * k⁻¹ ^ 2 * (gt n a b (ca / 2 * k) σ y + gt n a b (co * k) σ y) := ⟨_, rfl⟩
  have hboσ : ∀ σ, bo σ = C1 * k⁻¹ ^ 2 * (gt n a b (ca / 2 * k) σ y + gt n a b (co * k) σ y) :=
    fun σ => by rw [hbo]
  have hu : (0 : ℝ) ≤ k⁻¹ ^ 2 := by positivity
  have hboc : Continuous bo := by
    rw [hbo]; exact continuous_const.mul ((gt_cσ hn a b _ y).add (gt_cσ hn a b _ y))
  have hbo0 : ∀ σ, 0 ≤ bo σ := fun σ => by
    rw [hboσ]
    exact mul_nonneg (mul_nonneg hC1.le hu) (add_nonneg (gt_pos _ _ _).le (gt_pos _ _ _).le)
  have hboI : ∫ σ in (0:ℝ)..Tb 𝒩, bo σ ≤ C1 * k⁻¹ ^ 2 * ((Cg1 + Cg2) * (Real.sqrt k)⁻¹) := by
    have e : ∫ σ in (0:ℝ)..Tb 𝒩, bo σ = C1 * k⁻¹ ^ 2 *
        ((∫ σ in (0:ℝ)..Tb 𝒩, gt n a b (ca / 2 * k) σ y) +
          ∫ σ in (0:ℝ)..Tb 𝒩, gt n a b (co * k) σ y) := by
      simp only [hbo]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((gt_cσ hn a b _ y).intervalIntegrable _ _) ((gt_cσ hn a b _ y).intervalIntegrable _ _)]
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC1.le hu)
    have i1 := Hg1 n hn a b h k hk0 y
    have i2 := Hg2 n hn a b h k hk0 y
    linarith
  have Hout : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → τ ≤ |σ - Ts| →
      ‖∫ x, pk k y q (Nl lam M0) x * bm k (traj n (a, b)) X Y σ x‖ ≤ bo σ := by
    intro σ h0' hσ hσt
    rw [hboσ]
    have g1 := (gt_pos (n := n) (a := a) (b := b) (ca / 2 * k) σ y).le
    have g2 := (gt_pos (n := n) (a := a) (b := b) (co * k) σ y).le
    obtain ⟨I, hI⟩ : ∃ I : ℝ,
        I = ‖∫ x, pk k y q (Nl lam M0) x * bm k (traj n (a, b)) X Y σ x‖ := ⟨_, rfl⟩
    have hI0 : 0 ≤ I := by rw [hI]; exact norm_nonneg _
    rw [← hI]
    rcases hout σ h0' hσ hσt with hr | hr
    · have h1 := Habs n hn a b h X Y hL k hk y q (Nl lam M0) hNp σ h0' hσ
      rw [← hI] at h1
      have h2 : gt n a b (ca * k) σ y ≤ D1 * k⁻¹ * gt n a b (ca / 2 * k) σ y := by
        rw [gt_eq, gt_eq]
        have h3 := HD1 k hk
        rw [pow_one] at h3
        have h4 : ρ ^ 2 ≤ ‖y - (traj n (a, b) σ).1‖ ^ 2 := pow_le_pow_left₀ hρ.le hr 2
        have h4' := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ca / 2 * k)
        have h5 : Real.exp (-(ca * k * ‖y - (traj n (a, b) σ).1‖ ^ 2)) ≤
            Real.exp (-(ca * ρ ^ 2 / 2 * k)) *
              Real.exp (-(ca / 2 * k * ‖y - (traj n (a, b) σ).1‖ ^ 2)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          linarith
        have h6 : Real.exp (-(ca * ρ ^ 2 / 2 * k)) ≤ D1 * k⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hk0, mul_comm]; exact h3
        exact h5.trans (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le)
      have h7 : I ≤ Ca * (k⁻¹ * 1) * (D1 * k⁻¹ * gt n a b (ca / 2 * k) σ y) :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr1 (inv_nonneg.2 hk0.le)) hCa.le) h2 (gt_pos _ _ _).le
          (by positivity))
      have e : C1 * k⁻¹ ^ 2 * (gt n a b (ca / 2 * k) σ y + gt n a b (co * k) σ y) =
          Ca * (k⁻¹ * 1) * (D1 * k⁻¹ * gt n a b (ca / 2 * k) σ y) +
            (Co / ρ * k⁻¹ ^ 2 * gt n a b (ca / 2 * k) σ y +
              C1 * k⁻¹ ^ 2 * gt n a b (co * k) σ y) := by rw [hC1def]; ring
      have p : 0 ≤ Co / ρ * k⁻¹ ^ 2 * gt n a b (ca / 2 * k) σ y +
          C1 * k⁻¹ ^ 2 * gt n a b (co * k) σ y :=
        add_nonneg (mul_nonneg (mul_nonneg (by positivity) hu) g1)
          (mul_nonneg (mul_nonneg hC1.le hu) g2)
      rw [e]; linarith
    · have h1 := Hosc n hn a b h X Y hL k hk y q (Nl lam M0) hNp hNn σ h0' hσ
      rw [← hI] at h1
      have h2 : ρ * I ≤ Co * k⁻¹ ^ 2 * gt n a b (co * k) σ y :=
        (mul_le_mul_of_nonneg_right hr hI0).trans h1
      have h3 : I ≤ Co / ρ * k⁻¹ ^ 2 * gt n a b (co * k) σ y := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]; exact h2
      have e : C1 * k⁻¹ ^ 2 * (gt n a b (ca / 2 * k) σ y + gt n a b (co * k) σ y) =
          Co / ρ * k⁻¹ ^ 2 * gt n a b (co * k) σ y +
            (Ca * D1 * k⁻¹ ^ 2 * gt n a b (co * k) σ y +
              C1 * k⁻¹ ^ 2 * gt n a b (ca / 2 * k) σ y) := by rw [hC1def]; ring
      have p : 0 ≤ Ca * D1 * k⁻¹ ^ 2 * gt n a b (co * k) σ y +
          C1 * k⁻¹ ^ 2 * gt n a b (ca / 2 * k) σ y :=
        add_nonneg (mul_nonneg (mul_nonneg (by positivity) hu) g2)
          (mul_nonneg (mul_nonneg hC1.le hu) g1)
      rw [e]; linarith
  -- inside the window
  obtain ⟨Kw, hKw⟩ : ∃ Kw : ℝ, Kw =
      Cw * ((Real.sqrt k)⁻¹ + ‖y - xs‖ + m₀) * (k⁻¹ * (Real.sqrt k)⁻¹) := ⟨_, rfl⟩
  have hKw0 : 0 ≤ Kw := by rw [hKw]; positivity
  have hb : 0 < c₂ / 32 * k := by positivity
  obtain ⟨gw, hgw⟩ : ∃ gw : ℝ → ℝ, gw = fun s =>
      Kw * Real.exp (-(c₂ / 32 * k) * (s - ⟪y - xs, ps⟫) ^ 2) := ⟨_, rfl⟩
  have hgwσ : ∀ s, gw s = Kw * Real.exp (-(c₂ / 32 * k) * (s - ⟪y - xs, ps⟫) ^ 2) :=
    fun s => by rw [hgw]
  have hgwi : Integrable gw := by
    rw [hgw]
    exact ((integrable_exp_neg_mul_sq hb).comp_sub_right ⟪y - xs, ps⟫).const_mul Kw
  have hgw0 : ∀ s, 0 ≤ gw s := fun s => by
    rw [hgwσ]; exact mul_nonneg hKw0 (Real.exp_pos _).le
  have hgwI : ∫ s, gw s ≤ Kw * (S32 * (Real.sqrt k)⁻¹) := by
    have e : ∫ s, gw s = Kw * ∫ s : ℝ, Real.exp (-(c₂ / 32 * k) * (s - ⟪y - xs, ps⟫) ^ 2) := by
      rw [hgw]; exact integral_const_mul _ _
    refine le_of_eq ?_
    rw [e, integral_sub_right_eq_self (fun s : ℝ => Real.exp (-(c₂ / 32 * k) * s ^ 2))
      ⟪y - xs, ps⟫, integral_gaussian, sqrt_div_k (by positivity) hk0, hS32def]
  have Hwin : ∀ s, |s| ≤ τ →
      ‖(∫ x, pk k y q (Nl lam M0) x * bm k (traj n (a, b)) X Y (Ts + s) x) -
        Ae * mF k lam M0 (ps + q) (y - xs) ps s‖ ≤ gw s := by
    intro s hs
    obtain ⟨htr, hSS⟩ := hwin s hs
    have hs1 : 0 ≤ Ts + s := by linarith [(abs_le.1 hs).1]
    have hs2 : Ts + s ≤ Tb 𝒩 := by linarith [(abs_le.1 hs).2]
    have e : (fun x => pk k y q (Nl lam M0) x * bm k (traj n (a, b)) X Y (Ts + s) x) =
        fun x => pk k y q (Nl lam M0) x * (chc (xs + s • ps) x *
          gp k (AA X Y (Ts + s)) (SS (traj n (a, b)) Ts + s) (xs + s • ps) ps
            (Mm X Y (Ts + s)) x) := by
      funext x
      simp only [bm, wps, htr, hSS]
    rw [e, hgwσ, hAe]
    have hMs : ∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf (Mm X Y (Ts + s)) v).im := fun v =>
      (mul_le_mul_of_nonneg_right hcT (by positivity)).trans (Mm_im hL hT hs1 hs2 v)
    have hAl : ‖AA X Y (Ts + s) - AA X Y Ts‖ ≤ LA * |s| := by
      have := AA_lip hL hT (σ := Ts + s) (σ' := Ts) ⟨hs1, hs2⟩ ⟨hTs0, hTsT⟩
      rw [add_sub_cancel_left, ← hCAdef, ← hLAdef] at this
      exact this
    have hMl : ‖Mm X Y (Ts + s) - M0‖ ≤ LM * |s| + m₀ := by
      have h1 := Mm_lip hL hT (σ := Ts + s) (σ' := Ts) ⟨hs1, hs2⟩ ⟨hTs0, hTsT⟩
      rw [add_sub_cancel_left] at h1
      have h2 : ‖Mm X Y (Ts + s) - M0‖ ≤ ‖Mm X Y (Ts + s) - Mm X Y Ts‖ + ‖Mm X Y Ts - M0‖ := by
        have := norm_add_le (Mm X Y (Ts + s) - Mm X Y Ts) (Mm X Y Ts - M0)
        rwa [sub_add_sub_cancel] at this
      have h3 : (w₀ + eT w₀ (Tb 𝒩) ^ 2 * eT w₀ (Tb 𝒩) ^ 2) * |s| ≤ LM * |s| := by
        rw [hLMdef]
        exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self w₀]) (abs_nonneg s)
      rw [hm₀]; linarith
    have h1 := Hw k hk lam E0 M0 (Mm X Y (Ts + s)) hsym hM0 hl hE0 h0 hMs q y xs ps hp
      (SS (traj n (a, b)) Ts) s (AA X Y (Ts + s)) (AA X Y Ts) (hAA Ts hTs0 hTsT)
      (hAA _ hs1 hs2) hAl m₀ hm₀0 hMl
    refine h1.trans (le_of_eq ?_)
    rw [hKw, neg_mul]
  -- the tail of the model
  have Htail : ‖Ae‖ * ‖∫ s in (Ioc (-τ) τ)ᶜ, mF k lam M0 (ps + q) (y - xs) ps s‖ ≤
      CA * (Cp * (k⁻¹ * (Real.sqrt k)⁻¹) * Real.exp (-(c₂ * τ ^ 2 / 64 * k)) *
        (S64 * (Real.sqrt k)⁻¹)) := by
    have h1 := tail_int hc₂ hc₂' hM0 hl h0 hτ hk0 (ps + q) (y - xs) ps hp hD0
    rw [← hCpdef, ← hS64def] at h1
    exact mul_le_mul hAen h1 (norm_nonneg _) hCA.le
  have main := asym_core hn h hL k hGc hτ hlo hhi Ae hF hboc hbo0 hboI Hout hgwi hgw0 hgwI
    Hwin Htail
  refine main.trans ?_
  have hex : Real.exp (-(c₂ * τ ^ 2 / 64 * k)) ≤ D2 * (Real.sqrt k)⁻¹ := by
    have h3 := HD2 k hk
    rw [pow_one] at h3
    have h4 : Real.exp (-(c₂ * τ ^ 2 / 64 * k)) ≤ D2 * k⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hk0, mul_comm]; exact h3
    exact h4.trans (mul_le_mul_of_nonneg_left hkr hD2.le)
  rw [hKw]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Real.sqrt k)⁻¹ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = ‖y - xs‖ := ⟨_, rfl⟩
  obtain ⟨ex, hexd⟩ : ∃ ex : ℝ, ex = Real.exp (-(c₂ * τ ^ 2 / 64 * k)) := ⟨_, rfl⟩
  obtain ⟨u, hud⟩ : ∃ u : ℝ, u = k⁻¹ := ⟨_, rfl⟩
  rw [← hr] at hrr hex ⊢
  rw [← hud] at hrr ⊢
  rw [← hexd] at hex ⊢
  rw [← hd]
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hu0 : 0 ≤ u := by rw [hud]; positivity
  have e2 : Cw * (r + d + m₀) * (u * r) * (S32 * r) = Cw * S32 * u ^ 2 * (r + d + m₀) := by
    have : Cw * (r + d + m₀) * (u * r) * (S32 * r) = Cw * S32 * u * (r * r) * (r + d + m₀) := by
      ring
    rw [this, hrr]; ring
  have e3 : CA * (Cp * (u * r) * ex * (S64 * r)) = CA * Cp * S64 * u ^ 2 * ex := by
    have : CA * (Cp * (u * r) * ex * (S64 * r)) = CA * Cp * S64 * u * (r * r) * ex := by ring
    rw [this, hrr]; ring
  have i1 : 2 * (C1 * u ^ 2 * ((Cg1 + Cg2) * r)) ≤
      2 * (C1 * (Cg1 + Cg2)) * u ^ 2 * (r + d + m₀) := by
    have : 2 * (C1 * u ^ 2 * ((Cg1 + Cg2) * r)) = 2 * (C1 * (Cg1 + Cg2)) * u ^ 2 * r := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have i3 : CA * Cp * S64 * u ^ 2 * ex ≤ CA * Cp * S64 * D2 * u ^ 2 * (r + d + m₀) := by
    have h1 : CA * Cp * S64 * u ^ 2 * ex ≤ CA * Cp * S64 * u ^ 2 * (D2 * r) :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    have h2 : CA * Cp * S64 * u ^ 2 * (D2 * r) ≤ CA * Cp * S64 * u ^ 2 * (D2 * (r + d + m₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hD2.le) (by positivity)
    calc _ ≤ CA * Cp * S64 * u ^ 2 * (D2 * (r + d + m₀)) := h1.trans h2
      _ = _ := by ring
  rw [e2, e3]
  have e4 : (2 * (C1 * (Cg1 + Cg2)) + Cw * S32 + CA * Cp * S64 * D2) * u ^ 2 * (r + d + m₀) =
      2 * (C1 * (Cg1 + Cg2)) * u ^ 2 * (r + d + m₀) + Cw * S32 * u ^ 2 * (r + d + m₀) +
        CA * Cp * S64 * D2 * u ^ 2 * (r + d + m₀) := by ring
  rw [e4]; linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.q0_re
#print axioms PaperVerify.IM3.asym
