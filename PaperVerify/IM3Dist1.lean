import PaperVerify.IM3Simp3
import PaperVerify.IM3Pert

/-!
# From the distance kernel of [SU04] to an integral over directions, part 1: the travel time and the
Gauss lemma

The starting point `x` is fixed. `expS n x v` (`IM3Simp1`) is the position, at parameter `σ = |v|`, of the
ray starting from `x` in the direction `v/|v|`.

* `tauS n x v = ∫₀^{|v|} n(X(σ))² dσ`: the travel time along this segment (`dt = n² dσ`), that is, its length
  in the metric `n²dx²`;
* `pS n x v = P(|v|)`: the momentum on arrival, `|pS| = n(expS n x v)`;
* `var2`: the difference of the actions of two rays in the same medium,
  `[S' − S − P'·(X' − X)]₀^L = O(L·sup|z' − z|²)` (this uses only the Taylor remainder of `n²/2`, not the
  variational equation);
* `tau_quad`: `|τ(v') − τ(v) − p(v)·(exp(v') − exp(v))| ≤ C|v' − v|²`;
* **`tau_fderiv` (Gauss lemma)**: if `expS n x` is differentiable at `v ≠ 0` with derivative `G'`, then `τ` is
  differentiable at `v` and `Dτ(v) w = ⟨p(v), G' w⟩`;
* `rev_exp`: the reversed ray: for `y = expS n x v` there is `w` with `|w| = |v|`, `expS n y w = x`,
  `τ(y,w) = τ(x,v)` and `p(y,w) = −n(x) v/|v|`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Asymptotics
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The travel time `∫₀^{|v|} n(X(σ))² dσ` -/
noncomputable def tauS (n : E3 → ℝ) (x v : E3) : ℝ :=
  ∫ σ in (0:ℝ)..‖v‖, n (traj n (x, n x • (‖v‖⁻¹ • v)) σ).1 ^ 2

/-- The momentum on arrival -/
noncomputable def pS (n : E3 → ℝ) (x v : E3) : E3 := (traj n (x, n x • (‖v‖⁻¹ • v)) ‖v‖).2

section

variable {𝒩 : CausticClass} {n : E3 → ℝ}

lemma SS_deriv {z : ℝ → E3 × E3} (hz : IsTraj n z) (s : ℝ) :
    HasDerivAt (SS z) (‖(z s).2‖ ^ 2) s := by
  have hc : Continuous fun s => ‖(z s).2‖ ^ 2 := (hz.cont.snd.norm).pow 2
  exact (hc.integral_hasStrictDerivAt 0 s).hasDerivAt

/-- The difference of the actions of two rays in the same medium -/
lemma var2 (hn : 𝒩.mem n) {z z' : ℝ → E3 × E3} (hz : IsTraj n z) (hz' : IsTraj n z')
    (he : ∀ σ, ‖(z σ).2‖ = n (z σ).1) (he' : ∀ σ, ‖(z' σ).2‖ = n (z' σ).1) {L B : ℝ} (hL : 0 ≤ L)
    (hB : ∀ s ∈ Icc (0:ℝ) L, ‖z' s - z s‖ ≤ B) :
    |(SS z' L - SS z L - ⟪(z' L).2, (z' L).1 - (z L).1⟫) -
      (SS z' 0 - SS z 0 - ⟪(z' 0).2, (z' 0).1 - (z 0).1⟫)| ≤ (1 / 2 + cG 𝒩 1) * B ^ 2 * L := by
  have hd : ∀ s, HasDerivAt (fun s => SS z' s - SS z s - ⟪(z' s).2, (z' s).1 - (z s).1⟫)
      (‖(z' s).2‖ ^ 2 - ‖(z s).2‖ ^ 2 - (⟪(z' s).2, (z' s).2 - (z s).2⟫ +
        ⟪GF n (z' s).1, (z' s).1 - (z s).1⟫)) s := fun s =>
    ((SS_deriv hz' s).sub (SS_deriv hz s)).sub ((hz'.d2 s).inner ℝ ((hz'.d1 s).sub (hz.d1 s)))
  have hc1 := cG_nonneg 𝒩 1
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s => SS z' s - SS z s - ⟪(z' s).2, (z' s).1 - (z s).1⟫) (a := 0) (b := L)
    (C := (1 / 2 + cG 𝒩 1) * B ^ 2) (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => ?_) L
    ⟨hL, le_rfl⟩
  · rw [Real.norm_eq_abs, sub_zero] at h
    exact h
  · have hBs := hB s ⟨hs.1, hs.2.le⟩
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hBs
    have ha : ‖(z' s).2 - (z s).2‖ ≤ B := (norm_snd_le (z' s - z s)).trans hBs
    have hc : ‖(z s).1 - (z' s).1‖ ≤ B := by
      rw [norm_sub_rev]; exact (norm_fst_le (z' s - z s)).trans hBs
    have ha2 : ‖(z' s).2 - (z s).2‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have hc2 : ‖(z s).1 - (z' s).1‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
    have h1 := norm_sub_sq_real (z' s).2 (z s).2
    have h2 := taylor1 hn (z' s).1 ((z s).1 - (z' s).1)
    rw [add_sub_cancel] at h2
    have h3 := mul_le_mul_of_nonneg_left hc2 hc1
    rw [abs_le] at h2
    rw [inner_sub_right] at h2
    rw [Real.norm_eq_abs, abs_le, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [he, he'] at h1 ⊢
    constructor <;> nlinarith [h2.1, h2.2, h1, h3, ha2]

/-- Lipschitz continuity of normalization -/
lemma dir_lip {v v' : E3} (hv : v ≠ 0) (hv' : v' ≠ 0) :
    ‖‖v'‖⁻¹ • v' - ‖v‖⁻¹ • v‖ ≤ 2 * ‖v' - v‖ / ‖v‖ := by
  have h0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h0' : 0 < ‖v'‖ := norm_pos_iff.2 hv'
  have e : ‖v'‖⁻¹ • v' - ‖v‖⁻¹ • v = ‖v‖⁻¹ • (v' - v) + (‖v'‖⁻¹ - ‖v‖⁻¹) • v' := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_inv, norm_norm, Real.norm_eq_abs]
  have h1 : |‖v'‖⁻¹ - ‖v‖⁻¹| * ‖v'‖ = |‖v‖ - ‖v'‖| / ‖v‖ := by
    have e2 : ‖v'‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖v'‖) / (‖v‖ * ‖v'‖) := by field_simp
    rw [e2, abs_div, abs_of_pos (mul_pos h0 h0')]
    field_simp
  rw [h1]
  have h2 : |‖v‖ - ‖v'‖| ≤ ‖v' - v‖ := by
    rw [norm_sub_rev]; exact abs_norm_sub_norm_le v v'
  have h3 : |‖v‖ - ‖v'‖| / ‖v‖ ≤ ‖v' - v‖ / ‖v‖ := div_le_div_of_nonneg_right h2 h0.le
  have e3 : 2 * ‖v' - v‖ / ‖v‖ = ‖v‖⁻¹ * ‖v' - v‖ + ‖v' - v‖ / ‖v‖ := by ring
  rw [e3]
  linarith

lemma tauS_eq (hn : 𝒩.mem n) (x : E3) {v : E3} (hv : v ≠ 0) :
    tauS n x v = SS (traj n (x, n x • (‖v‖⁻¹ • v))) ‖v‖ := by
  obtain ⟨hz, hz0⟩ := traj_spec hn.nic (x, n x • (‖v‖⁻¹ • v))
  have he := hz.energy hn.nic (s := 0) (by rw [hz0]; exact dir_norm hn x hv)
  rw [tauS, SS]
  exact intervalIntegral.integral_congr fun s _ => by simp only [he]

lemma pS_norm (hn : 𝒩.mem n) (x : E3) {v : E3} (hv : v ≠ 0) :
    ‖pS n x v‖ = n (expS n x v) := by
  obtain ⟨hz, hz0⟩ := traj_spec hn.nic (x, n x • (‖v‖⁻¹ • v))
  exact hz.energy hn.nic (s := 0) (by rw [hz0]; exact dir_norm hn x hv) ‖v‖

lemma tauS_pos (hn : 𝒩.mem n) (x : E3) {v : E3} (hv : v ≠ 0) : 0 < tauS n x v := by
  obtain ⟨hz, hz0⟩ := traj_spec hn.nic (x, n x • (‖v‖⁻¹ • v))
  have hc : Continuous fun σ => n (traj n (x, n x • (‖v‖⁻¹ • v)) σ).1 ^ 2 :=
    (hn.nic.cont.comp hz.cont.fst).pow 2
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    (fun σ _ => pow_pos (hn.nic.pos _) 2) (norm_pos_iff.2 hv)

set_option maxHeartbeats 800000 in
/-- Quadratic remainder estimate for the travel time -/
lemma tau_quad (hn : 𝒩.mem n) (x : E3) {v : E3} (hv : v ≠ 0) : ∃ C : ℝ, ∀ v' : E3,
    ‖v' - v‖ ≤ ‖v‖ / 2 →
    |tauS n x v' - tauS n x v - ⟪pS n x v, expS n x v' - expS n x v⟫| ≤ C * ‖v' - v‖ ^ 2 := by
  have hL0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = ‖v‖ := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [hLd]; exact hL0
  obtain ⟨b, hb⟩ : ∃ b, b = n x • (‖v‖⁻¹ • v) := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z, z = traj n (x, b) := ⟨_, rfl⟩
  have hz : IsTraj n z := by rw [hzd]; exact (traj_spec hn.nic (x, b)).1
  have hz0 : z 0 = (x, b) := by rw [hzd]; exact (traj_spec hn.nic (x, b)).2
  have hbn : ‖b‖ = n x := by rw [hb]; exact dir_norm hn x hv
  have he : ∀ σ, ‖(z σ).2‖ = n (z σ).1 := hz.energy hn.nic (s := 0) (by rw [hz0]; exact hbn)
  have hm := abs_nonneg (𝒩.M 0)
  have hc0 := cG_nonneg 𝒩 0
  have hc1 := cG_nonneg 𝒩 1
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = |𝒩.M 0| * (2 / L) * Real.exp (max 1 (cG 𝒩 1) * L) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hEd]; positivity
  refine ⟨(1 / 2 + cG 𝒩 1) * E ^ 2 * L + E ^ 2 + (cG 𝒩 0 + E) * |𝒩.M 0|, fun v' hv' => ?_⟩
  obtain ⟨Δ, hΔd⟩ : ∃ Δ : ℝ, Δ = ‖v' - v‖ := ⟨_, rfl⟩
  have hΔ0 : 0 ≤ Δ := by rw [hΔd]; exact norm_nonneg _
  have hv'0 : v' ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg] at hv'
    linarith
  obtain ⟨L', hL'd⟩ : ∃ L' : ℝ, L' = ‖v'‖ := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b', b' = n x • (‖v'‖⁻¹ • v') := ⟨_, rfl⟩
  obtain ⟨z', hzd'⟩ : ∃ z', z' = traj n (x, b') := ⟨_, rfl⟩
  have hz' : IsTraj n z' := by rw [hzd']; exact (traj_spec hn.nic (x, b')).1
  have hz0' : z' 0 = (x, b') := by rw [hzd']; exact (traj_spec hn.nic (x, b')).2
  have hbn' : ‖b'‖ = n x := by rw [hb']; exact dir_norm hn x hv'0
  have he' : ∀ σ, ‖(z' σ).2‖ = n (z' σ).1 :=
    hz'.energy hn.nic (s := 0) (by rw [hz0']; exact hbn')
  have hLL : |L' - L| ≤ Δ := by rw [hL'd, hLd, hΔd]; exact abs_norm_sub_norm_le v' v
  have hnx : n x ≤ |𝒩.M 0| := (hn.nic.le x).trans (le_abs_self _)
  have hbb : ‖b' - b‖ ≤ |𝒩.M 0| * (2 / L) * Δ := by
    rw [hb, hb', ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hn.nic.pos x)]
    have h1 : ‖‖v'‖⁻¹ • v' - ‖v‖⁻¹ • v‖ ≤ 2 * Δ / L := by
      rw [hLd, hΔd]; exact dir_lip hv hv'0
    have h2 : 0 ≤ 2 * Δ / L := by positivity
    calc n x * ‖‖v'‖⁻¹ • v' - ‖v‖⁻¹ • v‖ ≤ |𝒩.M 0| * (2 * Δ / L) :=
          mul_le_mul hnx h1 (norm_nonneg _) hm
      _ = _ := by ring
  have hzz : ∀ s ∈ Icc (0:ℝ) L, ‖z' s - z s‖ ≤ E * Δ := fun s hs => by
    have h1 := traj_diff hn hn (T := L) (ε := 0) (fun y => by simp) hz hz' hs.1 hs.2
    have h2 : ‖z' 0 - z 0‖ = ‖b' - b‖ := by
      rw [hz0, hz0', Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero]
      exact max_eq_right (norm_nonneg _)
    rw [h2, add_zero] at h1
    refine h1.trans ?_
    rw [hEd]
    calc ‖b' - b‖ * Real.exp (max 1 (cG 𝒩 1) * L)
        ≤ (|𝒩.M 0| * (2 / L) * Δ) * Real.exp (max 1 (cG 𝒩 1) * L) :=
          mul_le_mul_of_nonneg_right hbb (Real.exp_pos _).le
      _ = _ := by ring
  have hEΔ : 0 ≤ E * Δ := mul_nonneg hE0 hΔ0
  -- three terms
  have hD := var2 hn hz hz' he he' hLp.le hzz
  have hS0 : ∀ w : ℝ → E3 × E3, SS w 0 = 0 := fun w => by simp [SS]
  rw [hS0, hS0, hz0, hz0'] at hD
  simp only [sub_self, inner_zero_right, sub_zero] at hD
  have hI : |⟪(z' L).2 - (z L).2, (z' L).1 - (z L).1⟫| ≤ (E * Δ) * (E * Δ) := by
    have hLm : L ∈ Icc (0:ℝ) L := ⟨hLp.le, le_rfl⟩
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((norm_snd_le (z' L - z L)).trans (hzz L hLm)) ((norm_fst_le (z' L - z L)).trans (hzz L hLm))
      (norm_nonneg _) hEΔ)
  have hH : |(SS z' L' - ⟪(z L).2, (z' L').1⟫) - (SS z' L - ⟪(z L).2, (z' L).1⟫)| ≤
      ((cG 𝒩 0 + E) * Δ * |𝒩.M 0|) * Δ := by
    have hd : ∀ σ, HasDerivAt (fun σ => SS z' σ - ⟪(z L).2, (z' σ).1⟫)
        (‖(z' σ).2‖ ^ 2 - ⟪(z L).2, (z' σ).2⟫) σ := fun σ => by
      have h1 := (hasDerivAt_const σ (z L).2).inner ℝ (hz'.d1 σ)
      simp only [inner_zero_left, add_zero] at h1
      exact (SS_deriv hz' σ).sub h1
    have h1 := (convex_uIcc L L').norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ => SS z' σ - ⟪(z L).2, (z' σ).1⟫)
      (C := (cG 𝒩 0 + E) * Δ * |𝒩.M 0|) (fun σ _ => (hd σ).hasDerivWithinAt) (fun σ hσ => ?_)
      left_mem_uIcc right_mem_uIcc
    · rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hLL (by positivity))
    · have h2 : |σ - L| ≤ Δ := (abs_sub_left_of_mem_uIcc hσ).trans hLL
      have e : ‖(z' σ).2‖ ^ 2 - ⟪(z L).2, (z' σ).2⟫ = ⟪(z' σ).2 - (z L).2, (z' σ).2⟫ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
      rw [e, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h3 : ‖(z' σ).2‖ ≤ |𝒩.M 0| := by
        rw [he']; exact (hn.nic.le _).trans (le_abs_self _)
      have h4 : ‖(z' σ).2 - (z' L).2‖ ≤ cG 𝒩 0 * |σ - L| := by
        have := St.p_lip (a := x) (b := b') hn σ L
        rwa [← hzd'] at this
      have h5 : ‖(z' L).2 - (z L).2‖ ≤ E * Δ :=
        (norm_snd_le (z' L - z L)).trans (hzz L ⟨hLp.le, le_rfl⟩)
      have h6 : ‖(z' σ).2 - (z L).2‖ ≤ (cG 𝒩 0 + E) * Δ := by
        have h7 := norm_sub_le_norm_sub_add_norm_sub (z' σ).2 (z' L).2 (z L).2
        have h8 := mul_le_mul_of_nonneg_left h2 hc0
        linarith
      exact mul_le_mul h6 h3 (norm_nonneg _) (by positivity)
  -- assembly
  have e1 : tauS n x v = SS z L := by rw [tauS_eq hn x hv, ← hb, ← hzd, ← hLd]
  have e2 : tauS n x v' = SS z' L' := by rw [tauS_eq hn x hv'0, ← hb', ← hzd', ← hL'd]
  have e3 : pS n x v = (z L).2 := by rw [pS, ← hb, ← hzd, ← hLd]
  have e4 : expS n x v = (z L).1 := by rw [expS, ← hb, ← hzd, ← hLd]
  have e5 : expS n x v' = (z' L').1 := by rw [expS, ← hb', ← hzd', ← hL'd]
  have key : tauS n x v' - tauS n x v - ⟪pS n x v, expS n x v' - expS n x v⟫ =
      (SS z' L - SS z L - ⟪(z' L).2, (z' L).1 - (z L).1⟫) +
        ⟪(z' L).2 - (z L).2, (z' L).1 - (z L).1⟫ +
        ((SS z' L' - ⟪(z L).2, (z' L').1⟫) - (SS z' L - ⟪(z L).2, (z' L).1⟫)) := by
    rw [e1, e2, e3, e4, e5]
    simp only [inner_sub_left, inner_sub_right]
    ring
  rw [key, ← hΔd]
  refine (abs_add_three _ _ _).trans ?_
  calc _ ≤ (1 / 2 + cG 𝒩 1) * (E * Δ) ^ 2 * L + (E * Δ) * (E * Δ) +
        ((cG 𝒩 0 + E) * Δ * |𝒩.M 0|) * Δ := add_le_add (add_le_add hD hI) hH
    _ = _ := by ring

/-- **The Gauss lemma**: `Dτ(v) w = ⟨p(v), D exp(v) w⟩` -/
theorem tau_fderiv (hn : 𝒩.mem n) (x : E3) {v : E3} (hv : v ≠ 0) {G' : E3 →L[ℝ] E3}
    (hG : HasFDerivAt (expS n x) G' v) :
    HasFDerivAt (tauS n x) ((innerSL ℝ (pS n x v)).comp G') v := by
  obtain ⟨C, hC⟩ := tau_quad hn x hv
  rw [hasFDerivAt_iff_isLittleO] at hG ⊢
  have h1 : (fun v' => tauS n x v' - tauS n x v - ⟪pS n x v, expS n x v' - expS n x v⟫)
      =o[𝓝 v] fun v' => v' - v := by
    have hO : (fun v' => tauS n x v' - tauS n x v - ⟪pS n x v, expS n x v' - expS n x v⟫)
        =O[𝓝 v] fun v' => ‖v' - v‖ ^ 2 := by
      refine IsBigO.of_bound C ?_
      have hnb : ∀ᶠ v' in 𝓝 v, ‖v' - v‖ ≤ ‖v‖ / 2 := by
        filter_upwards [closedBall_mem_nhds v (half_pos (norm_pos_iff.2 hv))] with v' hv'
        rwa [mem_closedBall, dist_eq_norm] at hv'
      filter_upwards [hnb] with v' hv'
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 2)]
      exact hC v' hv'
    exact hO.trans_isLittleO (isLittleO_pow_sub_sub v one_lt_two)
  have h2 := ((innerSL ℝ (pS n x v)).isBigO_comp
    (fun v' => expS n x v' - expS n x v - G' (v' - v)) (𝓝 v)).trans_isLittleO hG
  refine (h1.add h2).congr_left fun v' => ?_
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_sub_right]
  ring

/-- The reversed ray -/
lemma rev_exp (hn : 𝒩.mem n) (x : E3) {v : E3} (hv : v ≠ 0) :
    ∃ w : E3, w ≠ 0 ∧ ‖w‖ = ‖v‖ ∧ expS n (expS n x v) w = x ∧
      tauS n (expS n x v) w = tauS n x v ∧ pS n (expS n x v) w = -(n x • (‖v‖⁻¹ • v)) := by
  have hL0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨b, hb⟩ : ∃ b, b = n x • (‖v‖⁻¹ • v) := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z, z = traj n (x, b) := ⟨_, rfl⟩
  have hz : IsTraj n z := by rw [hzd]; exact (traj_spec hn.nic (x, b)).1
  have hz0 : z 0 = (x, b) := by rw [hzd]; exact (traj_spec hn.nic (x, b)).2
  have he : ∀ σ, ‖(z σ).2‖ = n (z σ).1 :=
    hz.energy hn.nic (s := 0) (by rw [hz0, hb]; exact dir_norm hn x hv)
  have hy : expS n x v = (z ‖v‖).1 := by rw [expS, ← hb, ← hzd]
  have ht : tauS n x v = ∫ σ in (0:ℝ)..‖v‖, n (z σ).1 ^ 2 := by rw [tauS, ← hb, ← hzd]
  have hny : 0 < n (z ‖v‖).1 := hn.nic.pos _
  have hr : IsTraj n fun σ => ((z (-σ + ‖v‖)).1, -(z (-σ + ‖v‖)).2) := (hz.shift ‖v‖).rev
  have hr0 : traj n ((z ‖v‖).1, -(z ‖v‖).2) =
      fun σ => ((z (-σ + ‖v‖)).1, -(z (-σ + ‖v‖)).2) := by
    have h := traj_eq hn.nic hr
    simp only [neg_zero, zero_add] at h
    exact h
  obtain ⟨w, hwd⟩ : ∃ w : E3, w = ‖v‖ • ((n (z ‖v‖).1)⁻¹ • (-(z ‖v‖).2)) := ⟨_, rfl⟩
  have hwn : ‖w‖ = ‖v‖ := by
    rw [hwd, norm_smul, norm_smul, norm_neg, he, norm_norm, norm_inv, Real.norm_eq_abs,
      abs_of_pos hny, inv_mul_cancel₀ hny.ne', mul_one]
  have hw0 : w ≠ 0 := by
    rw [← norm_pos_iff, hwn]; exact hL0
  have hdir : n (z ‖v‖).1 • (‖w‖⁻¹ • w) = -(z ‖v‖).2 := by
    rw [hwn, hwd, smul_smul, smul_smul, smul_smul]
    have e : n (z ‖v‖).1 * ‖v‖⁻¹ * ‖v‖ * (n (z ‖v‖).1)⁻¹ = 1 := by
      field_simp
    rw [e, one_smul]
  rw [hy]
  refine ⟨w, hw0, hwn, ?_, ?_, ?_⟩
  · show (traj n ((z ‖v‖).1, n (z ‖v‖).1 • (‖w‖⁻¹ • w)) ‖w‖).1 = x
    rw [hdir, hr0, hwn]
    simp only [neg_add_cancel, hz0]
  · show ∫ σ in (0:ℝ)..‖w‖, n (traj n ((z ‖v‖).1, n (z ‖v‖).1 • (‖w‖⁻¹ • w)) σ).1 ^ 2 =
      tauS n x v
    rw [hdir, hr0, hwn, ht]
    calc ∫ σ in (0:ℝ)..‖v‖, n (z (-σ + ‖v‖)).1 ^ 2
        = ∫ σ in (0:ℝ)..‖v‖, (fun s => n (z s).1 ^ 2) (‖v‖ - σ) := by
          refine intervalIntegral.integral_congr fun σ _ => ?_
          simp only [neg_add_eq_sub]
      _ = ∫ s in (‖v‖ - ‖v‖)..(‖v‖ - 0), n (z s).1 ^ 2 :=
          intervalIntegral.integral_comp_sub_left (fun s => n (z s).1 ^ 2) ‖v‖
      _ = _ := by rw [sub_self, sub_zero]
  · show (traj n ((z ‖v‖).1, n (z ‖v‖).1 • (‖w‖⁻¹ • w)) ‖w‖).2 = -(n x • (‖v‖⁻¹ • v))
    rw [hdir, hr0, hwn, ← hb]
    simp only [neg_add_cancel, hz0]

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.tau_fderiv
#print axioms PaperVerify.IM3.rev_exp
