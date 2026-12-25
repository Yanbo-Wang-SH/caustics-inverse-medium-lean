import PaperVerify.IM3Beam

/-!
# Pointwise bounds for the terms of the identity for truncated wave packets

* `rem_part`: `|χ·k²·rem·ψ| ≤ C√k e^{−ck|x−x(σ)|²}`, and it vanishes for `|x| ≥ 3/2`;
* `cmm_part`: the commutator is `≤ C k e^{−ck}`, and it vanishes for `|x−x(σ)| > 1/2`;
* `sol_sup`: `|u_G| ≤ C k ‖G‖₂`, and an `L²` bound for the density `g = G + pot·u`;
* `tail_B2`: the potential of the final wave packet is `O(k^{−N})` on `B̄₂`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## Elementary inequalities -/

lemma cube_exp {c : ℝ} (hc : 0 < c) : ∃ D : ℝ, 0 < D ∧ ∀ t : ℝ, 0 ≤ t →
    t ^ 3 * Real.exp (-(c * t ^ 2)) ≤ D * Real.exp (-(c / 2 * t ^ 2)) := by
  refine ⟨1 + 8 / c ^ 2, by positivity, fun t ht => ?_⟩
  have hs0 : 0 ≤ c / 2 * t ^ 2 := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hs0
  have h6 : 1 ≤ Real.exp (c / 2 * t ^ 2) := Real.one_le_exp hs0
  have h2 : t ^ 3 ≤ 1 + t ^ 4 := by
    nlinarith [sq_nonneg (t ^ 2 - t), sq_nonneg (t ^ 2 - 1), sq_nonneg (t ^ 2)]
  have e : t ^ 4 = 8 / c ^ 2 * ((c / 2 * t ^ 2) ^ 2 / 2) := by field_simp; ring
  have h5 : 8 / c ^ 2 * ((c / 2 * t ^ 2) ^ 2 / 2) ≤ 8 / c ^ 2 * Real.exp (c / 2 * t ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : t ^ 3 ≤ (1 + 8 / c ^ 2) * Real.exp (c / 2 * t ^ 2) := by
    calc t ^ 3 ≤ 1 + t ^ 4 := h2
      _ = 1 + 8 / c ^ 2 * ((c / 2 * t ^ 2) ^ 2 / 2) := by rw [← e]
      _ ≤ Real.exp (c / 2 * t ^ 2) + 8 / c ^ 2 * Real.exp (c / 2 * t ^ 2) := by linarith
      _ = _ := by ring
  have e2 : Real.exp (-(c * t ^ 2)) = Real.exp (-(c / 2 * t ^ 2)) * Real.exp (-(c / 2 * t ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h7 : Real.exp (c / 2 * t ^ 2) * Real.exp (-(c / 2 * t ^ 2)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [e2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc t ^ 3 * Real.exp (-(c / 2 * t ^ 2)) ≤
        (1 + 8 / c ^ 2) * Real.exp (c / 2 * t ^ 2) * Real.exp (-(c / 2 * t ^ 2)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 1 + 8 / c ^ 2 := by rw [mul_assoc, h7, mul_one]

lemma pow_exp (m : ℕ) {c : ℝ} (hc : 0 < c) : ∃ D : ℝ, 0 < D ∧ ∀ k : ℝ, 1 ≤ k →
    k ^ m * Real.exp (-(c * k)) ≤ D := by
  refine ⟨m.factorial / c ^ m, by positivity, fun k hk => ?_⟩
  have hk0 : 0 < k := by linarith
  have h1 := Real.pow_div_factorial_le_exp (x := c * k) (by positivity) m
  rw [div_le_iff₀ (by positivity)] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  calc k ^ m * c ^ m = (c * k) ^ m := by rw [mul_pow]; ring
    _ ≤ Real.exp (c * k) * m.factorial := h1
    _ = m.factorial * Real.exp (c * k) := by ring

lemma rem_real {c₀ C₀ D g : ℝ} (hC₀ : 0 ≤ C₀) (hg : 0 ≤ g) (hD : 0 ≤ D)
    (HD : ∀ t : ℝ, 0 ≤ t → t ^ 3 * Real.exp (-(c₀ * t ^ 2)) ≤ D * Real.exp (-(c₀ / 2 * t ^ 2)))
    {k r Q R P : ℝ} (hk : 0 < k) (hr0 : 0 ≤ r) (hQ : Q ≤ 1) (hR0 : 0 ≤ R)
    (hR : R ≤ g * r ^ 3) (hP0 : 0 ≤ P) (hP : P ≤ C₀ * Real.exp (-(c₀ * k * r ^ 2))) :
    Q * (k ^ 2 * R * P) ≤ (g * C₀ * D + 1) * Real.sqrt k * Real.exp (-(c₀ / 2 * k * r ^ 2)) := by
  have hs0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hss : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have e1 : c₀ * k * r ^ 2 = c₀ * (Real.sqrt k * r) ^ 2 := by rw [mul_pow, hss]; ring
  have e2 : c₀ / 2 * k * r ^ 2 = c₀ / 2 * (Real.sqrt k * r) ^ 2 := by rw [mul_pow, hss]; ring
  rw [e1] at hP; rw [e2]
  have hD' := HD (Real.sqrt k * r) (by positivity)
  have hE : 0 ≤ Real.exp (-(c₀ / 2 * (Real.sqrt k * r) ^ 2)) := (Real.exp_pos _).le
  have h1 : k ^ 2 * R * P ≤ k ^ 2 * (g * r ^ 3) * (C₀ * Real.exp (-(c₀ * (Real.sqrt k * r) ^ 2))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity)) hP hP0 (by positivity)
  have e3 : k ^ 2 * (g * r ^ 3) * (C₀ * Real.exp (-(c₀ * (Real.sqrt k * r) ^ 2))) =
      g * C₀ * Real.sqrt k * ((Real.sqrt k * r) ^ 3 * Real.exp (-(c₀ * (Real.sqrt k * r) ^ 2))) := by
    have : k ^ 2 = Real.sqrt k ^ 4 := by
      calc k ^ 2 = (Real.sqrt k ^ 2) ^ 2 := by rw [hss]
        _ = Real.sqrt k ^ 4 := by ring
    rw [this]; ring
  have h2 : g * C₀ * Real.sqrt k * ((Real.sqrt k * r) ^ 3 * Real.exp (-(c₀ * (Real.sqrt k * r) ^ 2))) ≤
      g * C₀ * Real.sqrt k * (D * Real.exp (-(c₀ / 2 * (Real.sqrt k * r) ^ 2))) :=
    mul_le_mul_of_nonneg_left hD' (by positivity)
  have h3 : 0 ≤ k ^ 2 * R * P := by positivity
  have h4 := mul_nonneg hs0 hE
  calc Q * (k ^ 2 * R * P) ≤ 1 * (k ^ 2 * R * P) := mul_le_mul_of_nonneg_right hQ h3
    _ ≤ g * C₀ * Real.sqrt k * (D * Real.exp (-(c₀ / 2 * (Real.sqrt k * r) ^ 2))) := by
        rw [one_mul]; exact (h1.trans_eq e3).trans h2
    _ ≤ _ := by linarith

/-! ## The remainder part -/

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a b : E3} {w : ℝ} {X Y : ℝ → Mt}

lemma Hs_zero (hn : 𝒩.mem n) {x : E3} (hx : 𝒩.r₀ < ‖x‖) : Hs n x = 0 := by
  have h : GF n =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : E3 => 𝒩.r₀)
      continuous_norm).mem_nhds hx] with y hy
    have hy' : 𝒩.r₀ < ‖y‖ := hy
    exact GF_zero hn.nic hy'
  ext i j
  simp [Hs, h.fderiv_eq]

lemma rem_zero (hn : 𝒩.mem n) {σ : ℝ} {x : E3} (h1 : 𝒩.r₀ < ‖(traj n (a, b) σ).1‖)
    (h2 : 𝒩.r₀ ≤ ‖x‖) : rem n (traj n (a, b)) (Wr n a b) σ x = 0 := by
  rw [rem, Wr, Hs_zero hn h1, GF_zero hn.nic h1, hn.nic.one x h2, hn.nic.one _ h1.le]
  simp [qf]

theorem rem_part (𝒩 : CausticClass) (w : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 𝒩.mem n → ∀ a b,
    St a b → ∀ X Y, LinSys (Wr n a b) w X Y → ∀ k : ℝ, 1 ≤ k → ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ∀ x,
      ‖chc (traj n (a, b) σ).1 x * ((k : ℂ) ^ 2 * rem n (traj n (a, b)) (Wr n a b) σ x *
        wps k (traj n (a, b)) X Y σ x)‖ ≤ C * Real.sqrt k * gt n a b (c * k) σ x ∧
      (3 / 2 ≤ ‖x‖ → chc (traj n (a, b) σ).1 x * ((k : ℂ) ^ 2 *
        rem n (traj n (a, b)) (Wr n a b) σ x * wps k (traj n (a, b)) X Y σ x) = 0) := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨c₀, C₀, hc₀, hC₀, H⟩ := wps_bound 𝒩 w hT
  obtain ⟨D, hD, HD⟩ := cube_exp hc₀
  have hcg := cG_nonneg 𝒩 2
  refine ⟨c₀ / 2, 2 * cG 𝒩 2 * C₀ * D + 1, by positivity, by positivity, ?_⟩
  intro n hn a b h X Y hL k hk σ h0 hσ x
  have hk0 : 0 < k := by linarith
  have hch := ch_range (x - (traj n (a, b) σ).1)
  have hchn : ‖chc (traj n (a, b) σ).1 x‖ ≤ 1 := by
    rw [chc, Complex.norm_real, Real.norm_of_nonneg hch.1]; exact hch.2
  constructor
  · have hψ := H n hn a b X Y hL k hk0.le σ h0 hσ x
    have hr := rem_bound hn a b σ x
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk0.le, gt_eq]
    exact rem_real hC₀.le (by positivity) hD.le HD hk0 (norm_nonneg _) hchn (norm_nonneg _) hr
      (norm_nonneg _) hψ
  · intro hx
    rcases le_or_gt (1 / 2) ‖x - (traj n (a, b) σ).1‖ with h1 | h1
    · rw [chc, ch_zero h1]; simp
    · have h2 : 𝒩.r₀ < ‖(traj n (a, b) σ).1‖ := by
        have := norm_sub_norm_le x (traj n (a, b) σ).1
        linarith [𝒩.r₀_lt]
      rw [rem_zero hn h2 (by linarith [𝒩.r₀_lt])]; simp

/-! ## The commutator -/

lemma ch_fd_in {y : E3} (hy : ‖y‖ < 1 / 4) : fderiv ℝ ch y = 0 := by
  have : ch =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_norm
      (continuous_const : Continuous fun _ : E3 => (1 / 4 : ℝ))).mem_nhds hy] with v hv
    have hv' : ‖v‖ < 1 / 4 := hv
    exact ch_one hv'.le
  rw [this.fderiv_eq]; simp

lemma cmm_flat {z : ℝ → E3 × E3} {k σ : ℝ} {x : E3}
    (h : ‖x - (z σ).1‖ < 1 / 4 ∨ 1 / 2 < ‖x - (z σ).1‖) : cmm k z X Y σ x = 0 := by
  obtain ⟨h1, h2⟩ := chc_flat h
  have h3 : fderiv ℝ ch (x - (z σ).1) = 0 := by
    rcases h with h | h
    · exact ch_fd_in h
    · exact ch_fd_zero h
  simp [cmm, h1, h2, h3]

lemma sum_bas_le (L1 L2 : E3 →L[ℝ] ℂ) : ‖∑ i, L1 (bas E3 i) * L2 (bas E3 i)‖ ≤ 3 * (‖L1‖ * ‖L2‖) := by
  have h1 : ∀ i, ‖L1 (bas E3 i) * L2 (bas E3 i)‖ ≤ ‖L1‖ * ‖L2‖ := fun i => by
    have hb : ‖bas E3 i‖ = 1 := (bas E3).orthonormal.1 i
    have a1 := L1.le_opNorm (bas E3 i)
    have a2 := L2.le_opNorm (bas E3 i)
    rw [hb, mul_one] at a1 a2
    rw [norm_mul]
    exact mul_le_mul a1 a2 (norm_nonneg _) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_))
  simp [finrank_euclideanSpace]

lemma cmm_ann {z : ℝ → E3 × E3} {k σ : ℝ} {x : E3} {B m E P₀ : ℝ} (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hBd : ∀ x0 x : E3, ‖fderiv ℝ (chc x0) x‖ ≤ B ∧ ‖Δ (chc x0) x‖ ≤ B ∧ ‖fderiv ℝ ch x‖ ≤ B)
    (hm : ‖(z σ).2‖ ≤ m) (hE : ‖Mm X Y σ‖ ≤ E) (hr : ‖x - (z σ).1‖ ≤ 1)
    (hP : ‖wps k z X Y σ x‖ ≤ P₀) :
    ‖cmm k z X Y σ x‖ ≤ k * B * (6 * (m + E) + 1 + 2 * m) * P₀ := by
  have hk0 : 0 ≤ k := by linarith
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  obtain ⟨b1, b2, -⟩ := hBd (z σ).1 x
  have b3' := (hBd (z σ).1 (x - (z σ).1)).2.2
  have hP0 : 0 ≤ ‖wps k z X Y σ x‖ := norm_nonneg _
  have hg : ‖fderiv ℝ (wps k z X Y σ) x‖ ≤
      k * (‖(z σ).2‖ + ‖Mm X Y σ‖ * ‖x - (z σ).1‖) * ‖wps k z X Y σ x‖ :=
    gp_grad_norm hk0 _ _ _ _ _ x
  have hG' : ‖fderiv ℝ (wps k z X Y σ) x‖ ≤ k * (m + E) * ‖wps k z X Y σ x‖ := by
    refine hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hk0) hP0)
    have := mul_le_mul hE hr (norm_nonneg _) hE0
    linarith
  have a5 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have n1 : ‖(2 : ℂ) * ∑ i, fderiv ℝ (chc (z σ).1) x (bas E3 i) *
      fderiv ℝ (wps k z X Y σ) x (bas E3 i)‖ ≤ 2 * (3 * (B * (k * (m + E) * ‖wps k z X Y σ x‖))) := by
    rw [norm_mul, a5]
    exact mul_le_mul_of_nonneg_left ((sum_bas_le _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul b1 hG' (norm_nonneg _) hB) (by norm_num))) (by norm_num)
  have n2 : ‖Δ (chc (z σ).1) x * wps k z X Y σ x‖ ≤ B * ‖wps k z X Y σ x‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right b2 hP0
  have n3 : ‖2 * Complex.I * (k : ℂ) * (((fderiv ℝ ch (x - (z σ).1) (-(z σ).2) : ℝ) : ℂ) *
      wps k z X Y σ x)‖ ≤ 2 * k * (B * m * ‖wps k z X Y σ x‖) := by
    have h1 : ‖fderiv ℝ ch (x - (z σ).1) (-(z σ).2)‖ ≤ B * m := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_neg]
      exact mul_le_mul b3' hm (norm_nonneg _) hB
    have e : ‖2 * Complex.I * (k : ℂ) * (((fderiv ℝ ch (x - (z σ).1) (-(z σ).2) : ℝ) : ℂ) *
        wps k z X Y σ x)‖ = 2 * k * (‖fderiv ℝ ch (x - (z σ).1) (-(z σ).2)‖ * ‖wps k z X Y σ x‖) := by
      simp only [norm_mul, a5, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hk0]
    rw [e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hP0) (by positivity)
  have e : cmm k z X Y σ x = (2 : ℂ) * ∑ i, fderiv ℝ (chc (z σ).1) x (bas E3 i) *
      fderiv ℝ (wps k z X Y σ) x (bas E3 i) + Δ (chc (z σ).1) x * wps k z X Y σ x +
      2 * Complex.I * (k : ℂ) * (((fderiv ℝ ch (x - (z σ).1) (-(z σ).2) : ℝ) : ℂ) *
        wps k z X Y σ x) := rfl
  rw [e]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n2)) n3)).trans ?_
  have h9 := mul_nonneg (sub_nonneg.2 hk) (mul_nonneg hB hP0)
  have h10 : k * B * (6 * (m + E) + 1 + 2 * m) * ‖wps k z X Y σ x‖ ≤
      k * B * (6 * (m + E) + 1 + 2 * m) * P₀ := mul_le_mul_of_nonneg_left hP (by positivity)
  linarith

theorem cmm_part (𝒩 : CausticClass) (w : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 𝒩.mem n → ∀ a b,
    St a b → ∀ X Y, LinSys (Wr n a b) w X Y → ∀ k : ℝ, 1 ≤ k → ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ∀ x,
      ‖cmm k (traj n (a, b)) X Y σ x‖ ≤ C * k * Real.exp (-(c * k)) ∧
      (1 / 2 < ‖x - (traj n (a, b) σ).1‖ → cmm k (traj n (a, b)) X Y σ x = 0) := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨c₀, C₀, hc₀, hC₀, H⟩ := wps_bound 𝒩 w hT
  obtain ⟨B, hB, hBd⟩ := ch_bd
  have he := eT_ge w hT
  refine ⟨c₀ / 16, B * (6 * (|𝒩.M 0| + eT w (Tb 𝒩) ^ 2) + 1 + 2 * |𝒩.M 0|) * C₀ + 1, by positivity,
    by positivity, ?_⟩
  intro n hn a b h X Y hL k hk σ h0 hσ x
  have hk0 : 0 < k := by linarith
  have hpm : ‖(traj n (a, b) σ).2‖ ≤ |𝒩.M 0| := (h.p_bd hn σ).2.trans (le_abs_self _)
  refine ⟨?_, fun hx => cmm_flat (Or.inr hx)⟩
  by_cases hf : ‖x - (traj n (a, b) σ).1‖ < 1 / 4 ∨ 1 / 2 < ‖x - (traj n (a, b) σ).1‖
  · rw [cmm_flat hf, norm_zero]
    have := Real.exp_pos (-(c₀ / 16 * k))
    positivity
  · obtain ⟨hf1', hf2'⟩ := not_or.1 hf
    have hf1 := not_lt.1 hf1'
    have hf2 := not_lt.1 hf2'
    have hψ := H n hn a b X Y hL k hk0.le σ h0 hσ x
    have hP : ‖wps k (traj n (a, b)) X Y σ x‖ ≤ C₀ * Real.exp (-(c₀ / 16 * k)) := by
      refine hψ.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀.le)
      have h1 : (1 / 16 : ℝ) ≤ ‖x - (traj n (a, b) σ).1‖ ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hc₀ hk0).le
      linarith
    have h3 := cmm_ann hk hB hBd hpm (XY_le hL h0 hσ).2.2 (by linarith) hP
    refine h3.trans ?_
    have hE := Real.exp_pos (-(c₀ / 16 * k))
    have h4 := mul_pos hk0 hE
    nlinarith

end

/-! ## Global bounds for `u` -/

lemma int_sq {f : E3 → ℂ} (hf : Continuous f) {ρ : ℝ} (h0 : ∀ x, ρ < ‖x‖ → f x = 0) :
    Integrable fun x => ‖f x‖ ^ 2 :=
  (hf.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : E3) ρ) fun x hx => by
      have : ρ < ‖x‖ := by simpa using hx
      simp [h0 x this])

theorem sol_sup (𝒩 : CausticClass) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → ∀ k : ℝ, 1 ≤ k → ∀ G, Sr G →
    (∀ x, 2 < ‖x‖ → G x = 0) → ∃ g, IsDen n k G g ∧ sol n k G = conv k g ∧ (∀ x, 2 < ‖x‖ → g x = 0) ∧
      (∫ x, ‖g x‖ ^ 2) ≤ C * k ^ 2 * ∫ x, ‖G x‖ ^ 2 ∧
      ∀ x, ‖sol n k G x‖ ^ 2 ≤ C * k ^ 2 * ∫ x, ‖G x‖ ^ 2 := by
  have hP0 : 0 < 𝒩.M 0 ^ 2 + 1 := by positivity
  obtain ⟨Cu, hCu, HU⟩ := u_L2 𝒩.μ_pos hP0
  have hJ := Jc_nonneg 3
  refine ⟨(Jc 3 + 1) * (2 + 2 * (𝒩.M 0 ^ 2 + 1) ^ 2 * Cu), by positivity, ?_⟩
  intro n hn k hk G hG hG0
  have hk0 : 0 < k := by linarith
  obtain ⟨g, hg, e⟩ := sol_den 𝒩.μ_pos hn.med hk hG
  have hn2 : ∀ x, n x ^ 2 ≤ 𝒩.M 0 ^ 2 + 1 := fun x => by
    have h1 := hn.nic.le x
    have h2 := hn.nic.pos x
    nlinarith
  have hU := HU 𝒩.r₀ n 𝒩.r₀_lt hn.med hn2 k hk G hG hG0
  have hpot : ∀ x, ‖pot n k x‖ ≤ k ^ 2 * (𝒩.M 0 ^ 2 + 1) := fun x => by
    rw [pot, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg k)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
    rw [abs_le]; constructor <;> nlinarith [hn2 x, sq_nonneg (n x)]
  have hg0 : ∀ x, 2 < ‖x‖ → g x = 0 := fun x hx => by
    rw [hg.2 x, hG0 x hx, hn.med.pot_zero k (by linarith [𝒩.r₀_lt]), zero_mul, add_zero]
  have hgc := hg.1.c1.continuous
  have hu : Continuous (sol n k G) := sol_cont 𝒩.μ_pos hn.med hk hG
  have ig : Integrable fun x => ‖g x‖ ^ 2 := int_sq hgc hg0
  have iG : Integrable fun x => ‖G x‖ ^ 2 := int_sq hG.c1.continuous hG0
  have hpt : ∀ x, ‖g x‖ ^ 2 ≤ 2 * ‖G x‖ ^ 2 + (ball (0 : E3) 2).indicator
      (fun x => 2 * (k ^ 2 * (𝒩.M 0 ^ 2 + 1)) ^ 2 * ‖sol n k G x‖ ^ 2) x := fun x => by
    by_cases hx : x ∈ ball (0 : E3) 2
    · rw [indicator_of_mem hx]
      have h1 : ‖g x‖ ≤ ‖G x‖ + ‖pot n k x‖ * ‖sol n k G x‖ := by
        rw [hg.2 x, e, ← norm_mul]; exact norm_add_le _ _
      have h2 := mul_le_mul_of_nonneg_right (hpot x) (norm_nonneg (sol n k G x))
      have h3 : ‖g x‖ ≤ ‖G x‖ + k ^ 2 * (𝒩.M 0 ^ 2 + 1) * ‖sol n k G x‖ := by linarith
      calc ‖g x‖ ^ 2 ≤ (‖G x‖ + k ^ 2 * (𝒩.M 0 ^ 2 + 1) * ‖sol n k G x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h3 2
        _ ≤ _ := by nlinarith [sq_nonneg (‖G x‖ - k ^ 2 * (𝒩.M 0 ^ 2 + 1) * ‖sol n k G x‖)]
    · rw [indicator_of_notMem hx, add_zero]
      have hx2 : 2 ≤ ‖x‖ := by simpa using hx
      have : g x = G x := by
        rw [hg.2 x, hn.med.pot_zero k (by linarith [𝒩.r₀_lt]), zero_mul, add_zero]
      rw [this]; nlinarith [sq_nonneg ‖G x‖]
  have iu : IntegrableOn (fun x => 2 * (k ^ 2 * (𝒩.M 0 ^ 2 + 1)) ^ 2 * ‖sol n k G x‖ ^ 2)
      (ball (0 : E3) 2) :=
    ((continuous_const.mul (hu.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) 2)).mono_set ball_subset_closedBall
  have i2G : Integrable fun x => 2 * ‖G x‖ ^ 2 := iG.const_mul 2
  have iind : Integrable ((ball (0 : E3) 2).indicator
      fun x => 2 * (k ^ 2 * (𝒩.M 0 ^ 2 + 1)) ^ 2 * ‖sol n k G x‖ ^ 2) :=
    iu.integrable_indicator measurableSet_ball
  have isum : Integrable fun x => 2 * ‖G x‖ ^ 2 + (ball (0 : E3) 2).indicator
      (fun x => 2 * (k ^ 2 * (𝒩.M 0 ^ 2 + 1)) ^ 2 * ‖sol n k G x‖ ^ 2) x := i2G.add iind
  have hI0 : 0 ≤ ∫ x, ‖G x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h5 : ∫ x, ‖g x‖ ^ 2 ≤ 2 * (∫ x, ‖G x‖ ^ 2) + 2 * (k ^ 2 * (𝒩.M 0 ^ 2 + 1)) ^ 2 *
      ∫ x in ball (0 : E3) 2, ‖sol n k G x‖ ^ 2 := by
    have := integral_mono ig isum hpt
    rwa [integral_add i2G iind, integral_const_mul, integral_indicator measurableSet_ball,
      integral_const_mul] at this
  have hk2 : 1 ≤ k ^ 2 := by nlinarith
  have h6 : ∫ x, ‖g x‖ ^ 2 ≤ (2 + 2 * (𝒩.M 0 ^ 2 + 1) ^ 2 * Cu) * k ^ 2 * ∫ x, ‖G x‖ ^ 2 := by
    have h7 : 2 * (k ^ 2 * (𝒩.M 0 ^ 2 + 1)) ^ 2 * ∫ x in ball (0 : E3) 2, ‖sol n k G x‖ ^ 2 ≤
        2 * (𝒩.M 0 ^ 2 + 1) ^ 2 * Cu * k ^ 2 * ∫ x, ‖G x‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 2 * (𝒩.M 0 ^ 2 + 1) ^ 2 * k ^ 2)
      calc _ = 2 * (𝒩.M 0 ^ 2 + 1) ^ 2 * k ^ 2 * (k ^ 2 * ∫ x in ball (0 : E3) 2, ‖sol n k G x‖ ^ 2) := by
            ring
        _ ≤ 2 * (𝒩.M 0 ^ 2 + 1) ^ 2 * k ^ 2 * (Cu * ∫ x, ‖G x‖ ^ 2) := this
        _ = _ := by ring
    have h8 : 2 * (∫ x, ‖G x‖ ^ 2) ≤ 2 * k ^ 2 * ∫ x, ‖G x‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hk2) hI0]
    linarith
  have hX : 0 ≤ (2 + 2 * (𝒩.M 0 ^ 2 + 1) ^ 2 * Cu) * k ^ 2 * ∫ x, ‖G x‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg k)) hI0
  have hJX := mul_nonneg hJ hX
  refine ⟨g, hg, e, hg0, ?_, fun x => ?_⟩
  · linarith
  · have hm : MemLp g 2 := hgc.memLp_of_hasCompactSupport hg.1.cs
    have h9 := norm_conv_sq_le k (ρ := 3) hm (fun y hy => hg0 y (by linarith)) x
    rw [e]
    have h10 := mul_le_mul_of_nonneg_left h6 hJ
    linarith

/-! ## The final term: `tail_small` on `B̄₂` -/

unseal ch in
lemma ch_eq (y : E3) : ch y = eta ((1 / 2 : ℝ) • y) := rfl

lemma Phi_two (k : ℝ) (v : E3) : Phi k ((2 : ℝ) • v) = (1 / 2 : ℂ) * Phi (2 * k) v := by
  unfold Phi
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have e1 : k * (2 * ‖v‖) = 2 * k * ‖v‖ := by ring
  have e2 : (4 * Real.pi * (2 * ‖v‖))⁻¹ = 1 / 2 * (4 * Real.pi * ‖v‖)⁻¹ := by
    have : 4 * Real.pi * (2 * ‖v‖) = 2 * (4 * Real.pi * ‖v‖) := by ring
    rw [this, mul_inv]; norm_num
  rw [e1, e2]
  push_cast
  ring

lemma conv_two (k : ℝ) (f : E3 → ℂ) (x : E3) :
    conv k f ((2 : ℝ) • x) = 4 * conv (2 * k) (fun y => f ((2 : ℝ) • y)) x := by
  unfold conv
  have h : ∫ y, Phi k ((2 : ℝ) • y - (2 : ℝ) • x) * f ((2 : ℝ) • y) =
      |((2 : ℝ) ^ Module.finrank ℝ E3)⁻¹| • ∫ y, Phi k (y - (2 : ℝ) • x) * f y :=
    Measure.integral_comp_smul (μ := (volume : Measure E3))
      (fun y => Phi k (y - (2 : ℝ) • x) * f y) 2
  have e : ∀ y : E3, Phi k ((2 : ℝ) • y - (2 : ℝ) • x) * f ((2 : ℝ) • y) =
      (1 / 2 : ℂ) * (Phi (2 * k) (y - x) * f ((2 : ℝ) • y)) := fun y => by
    rw [← smul_sub, Phi_two]; ring
  simp_rw [e] at h
  rw [integral_const_mul] at h
  have h8 : |((2 : ℝ) ^ Module.finrank ℝ E3)⁻¹| = 1 / 8 := by
    rw [show Module.finrank ℝ E3 = 3 from by simp [finrank_euclideanSpace]]
    rw [abs_of_pos (by positivity)]; norm_num
  rw [h8, Complex.real_smul] at h
  push_cast at h
  linear_combination (-8 : ℂ) * h

lemma gp_two (k : ℝ) (A : ℂ) (S : ℝ) (x0 p : E3) (M : Mt) (y : E3) :
    gp k A S x0 p M ((2 : ℝ) • y) = gp (2 * k) A (S / 2) ((1 / 2 : ℝ) • x0) p ((2 : ℂ) • M) y := by
  have e : (2 : ℝ) • y - x0 = (2 : ℝ) • (y - (1 / 2 : ℝ) • x0) := by
    rw [smul_sub, smul_smul]; norm_num
  rw [gp, gp, e]
  congr 2
  simp only [ph, qf, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
  push_cast
  ring

lemma qf_two (M : Mt) (y : E3) : qf ((2 : ℂ) • M) y = 2 * qf M y := by
  simp only [qf, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
  ring

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a b : E3} {w : ℝ} {X Y : ℝ → Mt}

lemma Mm_im (h : LinSys (Wr n a b) w X Y) {T σ : ℝ} (hT : 0 ≤ T) (h0 : 0 ≤ σ) (hσ : σ ≤ T) (y : E3) :
    1 / eT w T ^ 2 * ‖y‖ ^ 2 ≤ (qf (Mm X Y σ) y).im := by
  have he := eT_ge w hT
  have h1 := h.M_im σ (cv y)
  rw [← qf_eq, cv_norm] at h1
  have h2 := (XY_le h h0 hσ).1
  have h1' : ‖y‖ ^ 2 ≤ ‖X σ‖ ^ 2 * (qf (Mm X Y σ) y).im := h1
  have h3 : 0 ≤ (qf (Mm X Y σ) y).im := by
    by_contra hc'
    push Not at hc'
    have h4 : ‖X σ‖ ^ 2 * (qf (Mm X Y σ) y).im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc'.le
    have h5 : ‖y‖ = 0 := by nlinarith [norm_nonneg y, sq_nonneg ‖y‖]
    have h6 : y = 0 := norm_eq_zero.1 h5
    rw [h6] at hc'
    simp [qf] at hc'
  have h7 : ‖y‖ ^ 2 ≤ eT w T ^ 2 * (qf (Mm X Y σ) y).im :=
    h1'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) h3)
  rw [one_div, inv_mul_le_iff₀ (pow_pos (by linarith) 2)]
  exact h7

theorem tail_B2 (𝒩 : CausticClass) (w : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → ∀ a b,
    St a b → ∀ X Y, LinSys (Wr n a b) w X Y → ∀ k : ℝ, 1 ≤ k → ∀ x : E3, ‖x‖ ≤ 2 →
      ‖conv k (bm k (traj n (a, b)) X Y (Tb 𝒩)) x‖ ≤ C * k⁻¹ ^ N := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have he := eT_ge w hT
  have he0 : 0 < eT w (Tb 𝒩) := by linarith
  obtain ⟨C, hC, H⟩ := tail_small N (c0 := 2 * (1 / eT w (Tb 𝒩) ^ 2)) (C0 := 2 * eT w (Tb 𝒩) ^ 2)
    (R := 3 / 2 + 𝒩.M 0 * Tb 𝒩) (by positivity) (by positivity)
  refine ⟨4 * (C * Real.exp (3 / 2 * eT w (Tb 𝒩) ^ 2 * Tb 𝒩)), by positivity, ?_⟩
  intro n hn a b h X Y hL k hk x hx
  have hk0 : 0 < k := by linarith
  obtain ⟨s, hs, hs1, -, hline, hp1⟩ := exit_line h hn (le_refl (Tb 𝒩))
  have hc : (1 / 2 : ℝ) • (traj n (a, b) (Tb 𝒩)).1 =
      (1 / 2 : ℝ) • (traj n (a, b) s).1 + (1 / 2 * (Tb 𝒩 - s)) • (traj n (a, b) (Tb 𝒩)).2 := by
    conv_lhs => rw [hline]
    rw [smul_add, smul_smul]
  have hfun : (fun y : E3 => bm k (traj n (a, b)) X Y (Tb 𝒩) ((2 : ℝ) • y)) = fun y =>
      (eta (y - ((1 / 2 : ℝ) • (traj n (a, b) s).1 +
        (1 / 2 * (Tb 𝒩 - s)) • (traj n (a, b) (Tb 𝒩)).2)) : ℂ) *
      gp (2 * k) (AA X Y (Tb 𝒩)) (SS (traj n (a, b)) (Tb 𝒩) / 2)
        ((1 / 2 : ℝ) • (traj n (a, b) s).1 + (1 / 2 * (Tb 𝒩 - s)) • (traj n (a, b) (Tb 𝒩)).2)
        (traj n (a, b) (Tb 𝒩)).2 ((2 : ℂ) • Mm X Y (Tb 𝒩)) y := by
    funext y
    have e1 : (1 / 2 : ℝ) • ((2 : ℝ) • y - (traj n (a, b) (Tb 𝒩)).1) =
        y - ((1 / 2 : ℝ) • (traj n (a, b) s).1 +
          (1 / 2 * (Tb 𝒩 - s)) • (traj n (a, b) (Tb 𝒩)).2) := by
      rw [smul_sub, smul_smul, hc]; norm_num
    rw [bm, wps, gp_two, chc, ch_eq, e1, hc]
  have hx2 : x = (2 : ℝ) • ((1 / 2 : ℝ) • x) := by rw [smul_smul]; norm_num
  have hx' : ‖(1 / 2 : ℝ) • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have hfar := h.far hn (le_refl (Tb 𝒩))
  have hbd := h.x_bd hn hT (le_refl (Tb 𝒩))
  have hzs : ‖(1 / 2 : ℝ) • (traj n (a, b) s).1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have hnT : ‖(1 / 2 : ℝ) • (traj n (a, b) (Tb 𝒩)).1‖ = 1 / 2 * ‖(traj n (a, b) (Tb 𝒩)).1‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h4 : 4 ≤ ‖(1 / 2 : ℝ) • (traj n (a, b) s).1 +
      (1 / 2 * (Tb 𝒩 - s)) • (traj n (a, b) (Tb 𝒩)).2‖ := by rw [← hc, hnT]; linarith
  have hR : ‖(1 / 2 : ℝ) • (traj n (a, b) s).1 +
      (1 / 2 * (Tb 𝒩 - s)) • (traj n (a, b) (Tb 𝒩)).2‖ ≤ 3 / 2 + 𝒩.M 0 * Tb 𝒩 := by
    rw [← hc, hnT]; linarith [norm_nonneg (traj n (a, b) (Tb 𝒩)).1]
  have hL0 : 0 ≤ 1 / 2 * (Tb 𝒩 - s) := by linarith [hs.2]
  have a5 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hMn : ‖(2 : ℂ) • Mm X Y (Tb 𝒩)‖ ≤ 2 * eT w (Tb 𝒩) ^ 2 := by
    rw [norm_smul, a5]
    exact mul_le_mul_of_nonneg_left (XY_le hL hT (le_refl _)).2.2 (by norm_num)
  have hIm : ∀ y : E3, 2 * (1 / eT w (Tb 𝒩) ^ 2) * ‖y‖ ^ 2 ≤ (qf ((2 : ℂ) • Mm X Y (Tb 𝒩)) y).im := by
    intro y
    have h1 := Mm_im hL hT hT (le_refl _) y
    have h2 : (qf ((2 : ℂ) • Mm X Y (Tb 𝒩)) y).im = 2 * (qf (Mm X Y (Tb 𝒩)) y).im := by
      rw [qf_two]; simp
    rw [h2]; linarith
  have hH := H (2 * k) (by linarith) _ _ _ _ hzs hp1 h4 hL0 hR hMn hIm (AA X Y (Tb 𝒩))
    (SS (traj n (a, b)) (Tb 𝒩) / 2) ((1 / 2 : ℝ) • x) hx'
  have hA := (AA_bound hL hT (le_refl (Tb 𝒩))).2
  have hinv : (2 * k)⁻¹ ^ N ≤ k⁻¹ ^ N :=
    pow_le_pow_left₀ (by positivity) (inv_anti₀ hk0 (by linarith)) N
  have hkN : 0 ≤ k⁻¹ ^ N := by positivity
  rw [hx2, conv_two, hfun, norm_mul]
  have a4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [a4]
  have h5 : C * ‖AA X Y (Tb 𝒩)‖ * (2 * k)⁻¹ ^ N ≤
      C * Real.exp (3 / 2 * eT w (Tb 𝒩) ^ 2 * Tb 𝒩) * k⁻¹ ^ N :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA hC) hinv (by positivity) (by positivity)
  linarith

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.rem_part
#print axioms PaperVerify.IM3.cmm_part
#print axioms PaperVerify.IM3.sol_sup
#print axioms PaperVerify.IM3.tail_B2
