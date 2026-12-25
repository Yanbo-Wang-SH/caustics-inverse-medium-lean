import PaperVerify.IM3Lin3

/-!
# (X2)

`X2_St`: let `n₁, n₂` and `n_s = n₁ + s(n₂ − n₁)` (`s > 0`) be in the class, let `B₁ ≤ B₂` be `C¹` and `C²` bounds of
`n_s − n₁` with `B₂ + k^{−1/2} + kB₁ ≤ ε_s`, and let `A₀` be an upper bound of `|n₂ − n₁|`. Then
`s·|X_{n₁}(n₂−n₁)| ≤ C(sδ + skA₀² + |s²−s|A₀² + kB₁² + k⁻¹(k^{−1/2} + B₂))`.

Use (see `IM3XrayN`): for `s = 1` the class condition holds automatically; for `s = c/(kA₁)` we have `kB₁ ≈ c`, and
after division by `s` the error is `k^{−1/2}A₁`; in this case `n_s` has to be in the enlarged class.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

set_option maxHeartbeats 3000000 in
theorem X2_St (𝒩 : CausticClass) : ∃ C εs : ℝ, 0 < C ∧ 0 < εs ∧ ∀ n₁ n₂ ns, 𝒩.mem n₁ →
    𝒩.mem n₂ → 𝒩.mem ns → ∀ s : ℝ, 0 < s → (∀ x, ns x = n₁ x + s * (n₂ x - n₁ x)) →
    ∀ k : ℝ, 1 ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n₁ k Gs₁ →
    IsScatGreen 𝒩.r₀ n₂ k Gs₂ → ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ →
    ∀ A₀ : ℝ, (∀ x, |n₂ x - n₁ x| ≤ A₀) → ∀ B₁ B₂ : ℝ, CjBound 1 (ns - n₁) B₁ →
    CjBound 2 (ns - n₁) B₂ → B₁ ≤ B₂ → B₂ + (Real.sqrt k)⁻¹ + k * B₁ ≤ εs →
    ∀ a b, St a b → ⟪a, b⟫ ≤ -1 →
    s * |Xr n₁ (n₂ - n₁) a b| ≤ C * (s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2 + k * B₁ ^ 2 +
      k⁻¹ * ((Real.sqrt k)⁻¹ + B₂)) := by
  obtain ⟨Cl, cc, εs, hCl, hcc, hεs, HLa⟩ := lin_asym 𝒩
  obtain ⟨CQ, hCQ, HQ⟩ := born_quad 𝒩 (w1L_ge1 𝒩)
  obtain ⟨CS, hCS, HS⟩ := sharp_L2 𝒩 (w1L 𝒩)
  obtain ⟨CD, hCD, HD⟩ := data_blob (μ := 𝒩.μ) (M := 𝒩.M 0) (c := 1 / 2) 𝒩.μ_pos (by norm_num)
  refine ⟨Cl + 2 * (CD + CQ + CS) / cc + 1, εs, by positivity, hεs, ?_⟩
  intro n₁ n₂ ns h₁ h₂ hs s hs0 hns k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₀ hA B₁ B₂ c1 c2 hB hsm a b
    hSt hab
  have hk0 : 0 < k := by linarith
  have hA0 : 0 ≤ A₀ := (abs_nonneg _).trans (hA 0)
  have hB1 : 0 ≤ B₁ := (norm_nonneg _).trans (c1 0 (Nat.zero_le _) 0)
  have hB2 : 0 ≤ B₂ := hB1.trans hB
  have hu : (0 : ℝ) < k⁻¹ ^ 2 := by positivity
  have hr0 : 0 < (Real.sqrt k)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hk0)
  obtain ⟨X₁, Y₁, hL₁, hY₁⟩ := exists_lin h₁ a b
  obtain ⟨X₂, Y₂, hL₂, hY₂⟩ := exists_lin hs a b
  obtain ⟨Ts, hE⟩ := exit_exists hSt h₁ hab
  obtain ⟨T₁, cT, hlin⟩ := HLa n₁ ns h₁ hs k hk B₁ B₂ c1 c2 hB hsm a b hSt hab X₁ Y₁ X₂ Y₂ hL₁ hL₂
    hY₁ hY₂ Ts hE
  have hE' := hE
  obtain ⟨hlo, hup, hnT, hqT⟩ := hE'
  have hTs0 : 0 ≤ Ts := (tauE_pos h₁).le.trans hlo
  have h6 : 0 < 6 / 𝒩.μ := by have := 𝒩.μ_pos; positivity
  have hTsT : Ts ≤ Tb 𝒩 := by
    have h86 : 6 / 𝒩.μ ≤ 8 / 𝒩.μ := by
      rw [div_le_div_iff_of_pos_right 𝒩.μ_pos]; norm_num
    have hTb : Tb 𝒩 = 8 / 𝒩.μ + 64 := rfl
    linarith
  obtain ⟨-, -, -, hNT, hNp, hNn⟩ := M0_props hL₁ hTs0 hTsT
  have hp1 : ‖(traj n₁ (a, b) Ts).2‖ = 1 := by
    rw [hSt.energy h₁, h₁.nic.one _ (by rw [hnT]; linarith [𝒩.r₀_lt])]
  have hyq : St (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2) := ⟨hnT, by rw [norm_neg, hp1]⟩
  have hN0 : ‖N0‖ ≤ w1L 𝒩 := by
    have := w1L_ge2 𝒩
    have h2 := lamL_ge 𝒩
    have h3 := sq_nonneg (eL 𝒩)
    linarith [N0_norm]
  -- notation
  obtain ⟨F, hF⟩ : ∃ F : E3 → ℂ, F = pk k a b N0 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : E3 → ℂ, G = pk k (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2)
      (Nl (lamL 𝒩) (Mm X₁ Y₁ Ts)) := ⟨_, rfl⟩
  have hFs : Sr F := by rw [hF]; exact pk_Sr _ _ _ _
  have hGs : Sr G := by rw [hG]; exact pk_Sr _ _ _ _
  have cF := sol_cont 𝒩.μ_pos h₁.med hk hFs
  have cG := sol_cont 𝒩.μ_pos h₁.med hk hGs
  have bq := HQ n₁ n₂ h₁ h₂ A₀ hA k hk _ _ hyq _ hNT hNp hNn a b hSt N0 N0_T N0_pos hN0
  have hd := HD 𝒩.r₀ n₁ n₂ 𝒩.r₀_pos.le 𝒩.r₀_lt h₁.cls h₂.cls k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ 1 1
    (pk k (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2) (Nl (lamL 𝒩) (Mm X₁ Y₁ Ts)))
    (pk k a b N0) (pk_blob hk0.le hnT _ hNp) (pk_blob hk0.le hSt.a1 b N0_pos)
  rw [← hF, ← hG] at bq hd hlin
  -- the sharp bounds for `u_F, u_G`
  obtain ⟨X₃, Y₃, hL₃, hY₃⟩ := exists_wp h₁ a b (w1L_ge1 𝒩) N0_T N0_pos hN0
  obtain ⟨X₄, Y₄, hL₄, hY₄⟩ := exists_wp h₁ _ _ (w1L_ge1 𝒩) hNT hNp hNn
  have sF := HS n₁ h₁ a b hSt X₃ Y₃ hL₃ k hk
  have sG := HS n₁ h₁ _ _ hyq X₄ Y₄ hL₄ k hk
  rw [bm_zero_time hL₃ (traj_spec h₁.nic (a, b)).2 k, hY₃, ← hF] at sF
  rw [bm_zero_time hL₄ (traj_spec h₁.nic _).2 k, hY₄, ← hG] at sG
  -- three integrals
  obtain ⟨L₂, hL₂d⟩ : ∃ L₂ : ℂ, L₂ = ∫ x, (pot n₂ k x - pot n₁ k x) *
      (sol n₁ k F x * sol n₁ k G x) := ⟨_, rfl⟩
  obtain ⟨Ls, hLsd⟩ : ∃ Ls : ℂ, Ls = ∫ x, (pot ns k x - pot n₁ k x) *
      (sol n₁ k F x * sol n₁ k G x) := ⟨_, rfl⟩
  obtain ⟨Kf, hKfd⟩ : ∃ Kf : ℂ, Kf = ∫ x, ((k ^ 2 * (n₂ x - n₁ x) ^ 2 : ℝ) : ℂ) *
      (sol n₁ k F x * sol n₁ k G x) := ⟨_, rfl⟩
  rw [← hL₂d] at bq
  rw [← hLsd] at hlin
  have hc := isCompact_closedBall (0 : E3) (3 / 2)
  have hf0 : ∀ x, x ∉ closedBall (0 : E3) (3 / 2) → n₂ x - n₁ x = 0 := fun x hx => by
    have hx' : 𝒩.r₀ ≤ ‖x‖ := by
      rw [mem_closedBall, dist_zero_right, not_le] at hx; linarith [𝒩.r₀_lt]
    rw [h₁.nic.one x hx', h₂.nic.one x hx', sub_self]
  have cn₁ := h₁.nic.cont
  have cn₂ := h₂.nic.cont
  have cf2 : Continuous fun x => ((k ^ 2 * (n₂ x - n₁ x) ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul ((cn₂.sub cn₁).pow 2))
  have hcs : HasCompactSupport fun x => ((k ^ 2 * (n₂ x - n₁ x) ^ 2 : ℝ) : ℂ) :=
    HasCompactSupport.intro hc fun x hx => by rw [hf0 x hx]; simp
  have cV : Continuous fun x => pot n₂ k x - pot n₁ k x :=
    ((h₂.med.pot_contDiff k).sub (h₁.med.pot_contDiff k)).continuous
  have hVs : HasCompactSupport fun x => pot n₂ k x - pot n₁ k x :=
    hcs_of_zero (ρ := 𝒩.r₀) fun x hx => by
      show pot n₂ k x - pot n₁ k x = 0
      rw [h₂.med.pot_zero k hx, h₁.med.pot_zero k hx, sub_self]
  have i1 : Integrable fun x => (pot n₂ k x - pot n₁ k x) * (sol n₁ k F x * sol n₁ k G x) :=
    (cV.mul (cF.mul cG)).integrable_of_hasCompactSupport hVs.mul_right
  have i2 : Integrable fun x => ((k ^ 2 * (n₂ x - n₁ x) ^ 2 : ℝ) : ℂ) *
      (sol n₁ k F x * sol n₁ k G x) :=
    (cf2.mul (cF.mul cG)).integrable_of_hasCompactSupport hcs.mul_right
  have eLs : Ls = (s : ℂ) * L₂ + ((s ^ 2 - s : ℝ) : ℂ) * Kf := by
    rw [hLsd, hL₂d, hKfd, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pot]
    rw [hns x]
    push_cast
    ring
  -- bound for `Kf`
  have hKf : ‖Kf‖ ≤ CS * A₀ ^ 2 / k ^ 2 := by
    obtain ⟨bb, hbb⟩ : ∃ bb : ℝ, bb = k ^ 2 * A₀ ^ 2 := ⟨_, rfl⟩
    have hbb0 : 0 ≤ bb := by rw [hbb]; positivity
    have cfb : Continuous fun x => (bb * ‖sol n₁ k F x‖) ^ 2 :=
      (continuous_const.mul cF.norm).pow 2
    have cgb : Continuous fun x => ‖sol n₁ k G x‖ ^ 2 := cG.norm.pow 2
    have q1 := norm_integral_sq_le (μ := volume.restrict (closedBall (0 : E3) (3 / 2)))
      (F := fun x => ((k ^ 2 * (n₂ x - n₁ x) ^ 2 : ℝ) : ℂ) * (sol n₁ k F x * sol n₁ k G x))
      (f := fun x => bb * ‖sol n₁ k F x‖) (g := fun x => ‖sol n₁ k G x‖) (fun x => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), hbb]
        have h1 : (n₂ x - n₁ x) ^ 2 ≤ A₀ ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA x) 2
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ k ^ 2)
        have h3 := mul_le_mul_of_nonneg_right h2
          (mul_nonneg (norm_nonneg (sol n₁ k F x)) (norm_nonneg (sol n₁ k G x)))
        linarith)
      (cfb.continuousOn.integrableOn_compact hc) (cgb.continuousOn.integrableOn_compact hc)
    have eK : ∫ x in closedBall (0 : E3) (3 / 2), ((k ^ 2 * (n₂ x - n₁ x) ^ 2 : ℝ) : ℂ) *
        (sol n₁ k F x * sol n₁ k G x) = Kf := by
      rw [hKfd]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
      rw [hf0 x hx, zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero, zero_mul]
    rw [eK] at q1
    have e1 : ∫ x in closedBall (0 : E3) (3 / 2), (bb * ‖sol n₁ k F x‖) ^ 2 =
        bb ^ 2 * ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n₁ k F x‖ ^ 2 := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [e1] at q1
    have h0 : 0 ≤ ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n₁ k G x‖ ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    have q2 := q1.trans (mul_le_mul (mul_le_mul_of_nonneg_left sF (by positivity)) sG h0
      (by positivity))
    have e2 : bb ^ 2 * (CS / k ^ 4) * (CS / k ^ 4) = (CS * A₀ ^ 2 / k ^ 2) ^ 2 := by
      rw [hbb]; field_simp
    rw [e2] at q2
    exact le_of_sq_le_sq q2 (by positivity)
  -- bound for `L₂`
  have hd' : ‖PP n₂ k G F - PP n₁ k G F‖ ≤ CD * δ / k ^ 2 := by
    rw [norm_sub_rev]
    refine hd.trans (le_of_eq ?_)
    ring
  have hL2 : ‖L₂‖ ≤ CD * δ / k ^ 2 + CQ * A₀ ^ 2 / k := by
    have e : L₂ = (PP n₂ k G F - PP n₁ k G F) - (PP n₂ k G F - PP n₁ k G F - L₂) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add hd' bq)
  have hLs : ‖Ls‖ ≤ s * (CD * δ / k ^ 2 + CQ * A₀ ^ 2 / k) + |s ^ 2 - s| * (CS * A₀ ^ 2 / k ^ 2) := by
    rw [eLs]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
      exact mul_le_mul_of_nonneg_left hL2 hs0.le
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hKf (abs_nonneg _)
  -- combine
  have hT0 : T₁ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) cT)
  have eX : Xr n₁ (ns - n₁) a b = s * Xr n₁ (n₂ - n₁) a b := by
    have e : (ns - n₁) = fun x => s * (n₂ - n₁) x := funext fun x => by
      show ns x - n₁ x = s * (n₂ x - n₁ x)
      rw [hns x]; ring
    rw [e, Xr_smul]
  rw [eX] at hlin
  obtain ⟨Xv, hXv⟩ : ∃ Xv : ℝ, Xv = Xr n₁ (n₂ - n₁) a b := ⟨_, rfl⟩
  rw [← hXv] at hlin ⊢
  have h2L : ‖2 * Ls / T₁‖ ≤ 2 * ‖Ls‖ / (cc * k⁻¹ ^ 2) := by
    rw [norm_div, norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) cT
  have h3 : s * |Xv| ≤ ‖2 * Ls / T₁ + ((s * Xv : ℝ) : ℂ)‖ + ‖2 * Ls / T₁‖ := by
    have e : ((s * Xv : ℝ) : ℂ) = (2 * Ls / T₁ + ((s * Xv : ℝ) : ℂ)) - 2 * Ls / T₁ := by ring
    have h4 := norm_sub_le (2 * Ls / T₁ + ((s * Xv : ℝ) : ℂ)) (2 * Ls / T₁)
    rw [← e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hs0] at h4
    exact h4
  have h5 : 2 * ‖Ls‖ / (cc * k⁻¹ ^ 2) ≤ 2 * (CD + CQ + CS) / cc *
      (s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2) := by
    have h6 : 2 * ‖Ls‖ / (cc * k⁻¹ ^ 2) ≤ 2 * (s * (CD * δ / k ^ 2 + CQ * A₀ ^ 2 / k) +
        |s ^ 2 - s| * (CS * A₀ ^ 2 / k ^ 2)) / (cc * k⁻¹ ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have e7 : 2 * (s * (CD * δ / k ^ 2 + CQ * A₀ ^ 2 / k) +
        |s ^ 2 - s| * (CS * A₀ ^ 2 / k ^ 2)) / (cc * k⁻¹ ^ 2) =
        2 / cc * (CD * (s * δ) + CQ * (s * k * A₀ ^ 2) + CS * (|s ^ 2 - s| * A₀ ^ 2)) := by
      field_simp
    rw [e7] at h6
    refine h6.trans ?_
    have p1 : 0 ≤ s * δ := mul_nonneg hs0.le hδ0
    have p2 : 0 ≤ s * k * A₀ ^ 2 := by positivity
    have p3 : 0 ≤ |s ^ 2 - s| * A₀ ^ 2 := by positivity
    have e8 : 2 * (CD + CQ + CS) / cc * (s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2) =
        2 / cc * ((CD + CQ + CS) * (s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2)) := by ring
    rw [e8]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have m1 := mul_nonneg hCD.le p2
    have m2 := mul_nonneg hCD.le p3
    have m3 := mul_nonneg hCQ p1
    have m4 := mul_nonneg hCQ p3
    have m5 := mul_nonneg hCS p1
    have m6 := mul_nonneg hCS p2
    have e10 : (CD + CQ + CS) * (s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2) =
        CD * (s * δ) + CQ * (s * k * A₀ ^ 2) + CS * (|s ^ 2 - s| * A₀ ^ 2) +
        (CD * (s * k * A₀ ^ 2) + CD * (|s ^ 2 - s| * A₀ ^ 2) + CQ * (s * δ) +
          CQ * (|s ^ 2 - s| * A₀ ^ 2) + CS * (s * δ) + CS * (s * k * A₀ ^ 2)) := by ring
    rw [e10]
    linarith
  have p4 : 0 ≤ s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2 := by
    have := mul_nonneg hs0.le hδ0; positivity
  have p5 : 0 ≤ k * B₁ ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + B₂) := by positivity
  have hlin' : ‖2 * Ls / T₁ + ((s * Xv : ℝ) : ℂ)‖ ≤
      Cl * (k * B₁ ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + B₂)) := hlin
  have e9 : (Cl + 2 * (CD + CQ + CS) / cc + 1) * (s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2 +
      k * B₁ ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + B₂)) =
      Cl * (k * B₁ ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + B₂)) +
      2 * (CD + CQ + CS) / cc * (s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2) +
      (Cl * (s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2) +
        2 * (CD + CQ + CS) / cc * (k * B₁ ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + B₂)) +
        (s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2 + (k * B₁ ^ 2 +
          k⁻¹ * ((Real.sqrt k)⁻¹ + B₂)))) := by ring
  rw [e9]
  have p6 : 0 ≤ Cl * (s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2) := mul_nonneg hCl.le p4
  have p7 : 0 ≤ 2 * (CD + CQ + CS) / cc * (k * B₁ ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + B₂)) :=
    mul_nonneg (by positivity) p5
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.X2_St
