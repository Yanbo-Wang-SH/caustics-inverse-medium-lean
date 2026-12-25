import PaperVerify.IM3X2

/-!
# The fixed-direction version of (X2) (used in (a) when `kφ → 0`)

`X2h_St`: let `n₁, n₂, n_s = n₁ + s·v ∈ 𝒩` (`s > 0`), `t > 0`, `A₀ ≥ |n₂ − n₁|`, `H₀ ≥ |v|`,
`η ≥ |v − (n₂ − n₁)/t|`, and let `B₁ ≤ B₂` be `C¹` and `C²` bounds of `n_s − n₁` with `B₂ + k^{−1/2} + kB₁ ≤ ε_s`. Then
`s·|X_{n₁} v| ≤ C((s/t)(δ + kA₀² + A₀²) + sη + s²H₀² + kB₁² + k⁻¹(k^{−1/2} + B₂))`.

The proof is that of `X2_St` (`lin_asym`, `born_quad`, `data_blob`, `sharp_L2`), except that
`pot n_s − pot n₁ = (s/t)(pot n₂ − pot n₁) + k²·g`,
`g = 2n₁s(v − (n₂−n₁)/t) + s²v² − (s/t)(n₂−n₁)²`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

set_option maxHeartbeats 3000000 in
theorem X2h_St (𝒩 : CausticClass) : ∃ C εs : ℝ, 0 < C ∧ 0 < εs ∧ ∀ n₁ n₂ ns, 𝒩.mem n₁ →
    𝒩.mem n₂ → 𝒩.mem ns → ∀ (v : E3 → ℝ) (s : ℝ), 0 < s → (∀ x, ns x = n₁ x + s * v x) →
    ∀ t : ℝ, 0 < t → ∀ k : ℝ, 1 ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n₁ k Gs₁ →
    IsScatGreen 𝒩.r₀ n₂ k Gs₂ → ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ →
    ∀ A₀ : ℝ, (∀ x, |n₂ x - n₁ x| ≤ A₀) → ∀ H₀ : ℝ, (∀ x, |v x| ≤ H₀) →
    ∀ η : ℝ, (∀ x, |v x - (n₂ x - n₁ x) / t| ≤ η) → ∀ B₁ B₂ : ℝ, CjBound 1 (ns - n₁) B₁ →
    CjBound 2 (ns - n₁) B₂ → B₁ ≤ B₂ → B₂ + (Real.sqrt k)⁻¹ + k * B₁ ≤ εs →
    ∀ a b, St a b → ⟪a, b⟫ ≤ -1 →
    s * |Xr n₁ v a b| ≤ C * (s / t * (δ + k * A₀ ^ 2 + A₀ ^ 2) + s * η + s ^ 2 * H₀ ^ 2 +
      k * B₁ ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + B₂)) := by
  obtain ⟨Cl, cc, εs, hCl, hcc, hεs, HLa⟩ := lin_asym 𝒩
  obtain ⟨CQ, hCQ, HQ⟩ := born_quad 𝒩 (w1L_ge1 𝒩)
  obtain ⟨CS, hCS, HS⟩ := sharp_L2 𝒩 (w1L 𝒩)
  obtain ⟨CD, hCD, HD⟩ := data_blob (μ := 𝒩.μ) (M := 𝒩.M 0) (c := 1 / 2) 𝒩.μ_pos (by norm_num)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = |𝒩.M 0| := ⟨_, rfl⟩
  have hM₀0 : 0 ≤ M₀ := by rw [hM₀]; exact abs_nonneg _
  have hCD' : 0 ≤ CD := hCD.le
  have hCQ' : 0 ≤ CQ := by first | exact hCQ | exact le_of_lt hCQ
  have hCS' : 0 ≤ CS := by first | exact hCS | exact le_of_lt hCS
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = CD + CQ + CS := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = T * (2 * M₀ + 1) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  refine ⟨Cl + 2 / cc * W, εs, by positivity, hεs, ?_⟩
  intro n₁ n₂ ns h₁ h₂ hs v s hs0 hns t ht0 k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₀ hA H₀ hH η hη B₁ B₂
    c1 c2 hB hsm a b hSt hab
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
  -- the integrals
  obtain ⟨L₂, hL₂d⟩ : ∃ L₂ : ℂ, L₂ = ∫ x, (pot n₂ k x - pot n₁ k x) *
      (sol n₁ k F x * sol n₁ k G x) := ⟨_, rfl⟩
  obtain ⟨Ls, hLsd⟩ : ∃ Ls : ℂ, Ls = ∫ x, (pot ns k x - pot n₁ k x) *
      (sol n₁ k F x * sol n₁ k G x) := ⟨_, rfl⟩
  rw [← hL₂d] at bq
  rw [← hLsd] at hlin
  have hc := isCompact_closedBall (0 : E3) (3 / 2)
  have hout : ∀ x, x ∉ closedBall (0 : E3) (3 / 2) → 𝒩.r₀ ≤ ‖x‖ := fun x hx => by
    rw [mem_closedBall, dist_zero_right, not_le] at hx; linarith [𝒩.r₀_lt]
  have hf0 : ∀ x, x ∉ closedBall (0 : E3) (3 / 2) → n₂ x - n₁ x = 0 := fun x hx => by
    rw [h₁.nic.one x (hout x hx), h₂.nic.one x (hout x hx), sub_self]
  have hsne : s ≠ 0 := hs0.ne'
  have hvx : ∀ x, v x = (ns x - n₁ x) / s := fun x => by
    rw [hns x, add_sub_cancel_left, mul_div_cancel_left₀ _ hsne]
  have hv0 : ∀ x, x ∉ closedBall (0 : E3) (3 / 2) → v x = 0 := fun x hx => by
    rw [hvx, hs.nic.one x (hout x hx), h₁.nic.one x (hout x hx), sub_self, zero_div]
  have cn₁ := h₁.nic.cont
  have cn₂ := h₂.nic.cont
  have cns := hs.nic.cont
  have cv : Continuous v := by
    have e : v = fun x => (ns x - n₁ x) / s := funext hvx
    rw [e]
    exact (cns.sub cn₁).div_const _
  obtain ⟨gg, hgg⟩ : ∃ gg : E3 → ℝ, gg = fun x => 2 * n₁ x * s * (v x - (n₂ x - n₁ x) / t) +
      s ^ 2 * v x ^ 2 - s / t * (n₂ x - n₁ x) ^ 2 := ⟨_, rfl⟩
  have hggx : ∀ x, gg x = 2 * n₁ x * s * (v x - (n₂ x - n₁ x) / t) +
      s ^ 2 * v x ^ 2 - s / t * (n₂ x - n₁ x) ^ 2 := fun x => by rw [hgg]
  have cgg : Continuous gg := by
    rw [hgg]
    fun_prop
  have hgg0 : ∀ x, x ∉ closedBall (0 : E3) (3 / 2) → gg x = 0 := fun x hx => by
    rw [hggx, hv0 x hx, hf0 x hx]; simp
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  have hH0 : 0 ≤ H₀ := (abs_nonneg _).trans (hH 0)
  have hst : 0 < s / t := div_pos hs0 ht0
  obtain ⟨a1, ha1⟩ : ∃ a1 : ℝ, a1 = s / t * δ := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2 : ℝ, a2 = s / t * (k * A₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3 : ℝ, a3 = s / t * A₀ ^ 2 := ⟨_, rfl⟩
  obtain ⟨a4, ha4⟩ : ∃ a4 : ℝ, a4 = s * η := ⟨_, rfl⟩
  obtain ⟨a5, ha5⟩ : ∃ a5 : ℝ, a5 = s ^ 2 * H₀ ^ 2 := ⟨_, rfl⟩
  have ha10 : 0 ≤ a1 := by rw [ha1]; positivity
  have ha20 : 0 ≤ a2 := by rw [ha2]; positivity
  have ha30 : 0 ≤ a3 := by rw [ha3]; positivity
  have ha40 : 0 ≤ a4 := by rw [ha4]; positivity
  have ha50 : 0 ≤ a5 := by rw [ha5]; positivity
  obtain ⟨Gb, hGb⟩ : ∃ Gb : ℝ, Gb = 2 * M₀ * a4 + a5 + a3 := ⟨_, rfl⟩
  have hGb0 : 0 ≤ Gb := by rw [hGb]; positivity
  have hggb : ∀ x, |gg x| ≤ Gb := fun x => by
    have b1 : |2 * n₁ x * s * (v x - (n₂ x - n₁ x) / t)| ≤ 2 * M₀ * a4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hs0, abs_of_pos (h₁.nic.pos x), ha4]
      have h1 : n₁ x ≤ M₀ := by rw [hM₀]; exact (h₁.nic.le x).trans (le_abs_self _)
      have h2 := mul_le_mul h1 (hη x) (abs_nonneg _) hM₀0
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * s)
      linarith
    have b2 : |s ^ 2 * v x ^ 2| ≤ a5 := by
      rw [abs_of_nonneg (by positivity), ha5]
      have : v x ^ 2 ≤ H₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hH x) 2
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have b3 : |s / t * (n₂ x - n₁ x) ^ 2| ≤ a3 := by
      rw [abs_of_nonneg (by positivity), ha3]
      have : (n₂ x - n₁ x) ^ 2 ≤ A₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA x) 2
      exact mul_le_mul_of_nonneg_left this hst.le
    obtain ⟨l1, u1⟩ := abs_le.1 b1
    obtain ⟨l2, u2⟩ := abs_le.1 b2
    obtain ⟨l3, u3⟩ := abs_le.1 b3
    rw [hggx, hGb, abs_le]
    constructor <;> linarith
  obtain ⟨Kg, hKgd⟩ : ∃ Kg : ℂ, Kg = ∫ x, ((k ^ 2 * gg x : ℝ) : ℂ) *
      (sol n₁ k F x * sol n₁ k G x) := ⟨_, rfl⟩
  have cgf : Continuous fun x => ((k ^ 2 * gg x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul cgg)
  have hcs : HasCompactSupport fun x => ((k ^ 2 * gg x : ℝ) : ℂ) :=
    HasCompactSupport.intro hc fun x hx => by rw [hgg0 x hx]; simp
  have cV : Continuous fun x => pot n₂ k x - pot n₁ k x :=
    ((h₂.med.pot_contDiff k).sub (h₁.med.pot_contDiff k)).continuous
  have hVs : HasCompactSupport fun x => pot n₂ k x - pot n₁ k x :=
    hcs_of_zero (ρ := 𝒩.r₀) fun x hx => by
      show pot n₂ k x - pot n₁ k x = 0
      rw [h₂.med.pot_zero k hx, h₁.med.pot_zero k hx, sub_self]
  have i1 : Integrable fun x => (pot n₂ k x - pot n₁ k x) * (sol n₁ k F x * sol n₁ k G x) :=
    (cV.mul (cF.mul cG)).integrable_of_hasCompactSupport hVs.mul_right
  have i2 : Integrable fun x => ((k ^ 2 * gg x : ℝ) : ℂ) * (sol n₁ k F x * sol n₁ k G x) :=
    (cgf.mul (cF.mul cG)).integrable_of_hasCompactSupport hcs.mul_right
  have eLs : Ls = ((s / t : ℝ) : ℂ) * L₂ + Kg := by
    rw [hLsd, hL₂d, hKgd, ← integral_const_mul, ← integral_add (i1.const_mul _) i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [pot]
    rw [hns x, hggx x]
    push_cast
    ring
  -- bound for `Kg`
  have hKg : ‖Kg‖ ≤ CS * Gb / k ^ 2 := by
    obtain ⟨bb, hbb⟩ : ∃ bb : ℝ, bb = k ^ 2 * Gb := ⟨_, rfl⟩
    have hbb0 : 0 ≤ bb := by rw [hbb]; positivity
    have cfb : Continuous fun x => (bb * ‖sol n₁ k F x‖) ^ 2 :=
      (continuous_const.mul cF.norm).pow 2
    have cgb : Continuous fun x => ‖sol n₁ k G x‖ ^ 2 := cG.norm.pow 2
    have q1 := norm_integral_sq_le (μ := volume.restrict (closedBall (0 : E3) (3 / 2)))
      (F := fun x => ((k ^ 2 * gg x : ℝ) : ℂ) * (sol n₁ k F x * sol n₁ k G x))
      (f := fun x => bb * ‖sol n₁ k F x‖) (g := fun x => ‖sol n₁ k G x‖) (fun x => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ k ^ 2), hbb]
        have h2 := mul_le_mul_of_nonneg_left (hggb x) (by positivity : (0:ℝ) ≤ k ^ 2)
        have h3 := mul_le_mul_of_nonneg_right h2
          (mul_nonneg (norm_nonneg (sol n₁ k F x)) (norm_nonneg (sol n₁ k G x)))
        linarith)
      (cfb.continuousOn.integrableOn_compact hc) (cgb.continuousOn.integrableOn_compact hc)
    have eK : ∫ x in closedBall (0 : E3) (3 / 2), ((k ^ 2 * gg x : ℝ) : ℂ) *
        (sol n₁ k F x * sol n₁ k G x) = Kg := by
      rw [hKgd]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)
      rw [hgg0 x hx, mul_zero, Complex.ofReal_zero, zero_mul]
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
    have e2 : bb ^ 2 * (CS / k ^ 4) * (CS / k ^ 4) = (CS * Gb / k ^ 2) ^ 2 := by
      rw [hbb]; field_simp
    rw [e2] at q2
    exact le_of_sq_le_sq q2 (by positivity)
  have hd' : ‖PP n₂ k G F - PP n₁ k G F‖ ≤ CD * δ / k ^ 2 := by
    rw [norm_sub_rev]
    refine hd.trans (le_of_eq ?_)
    ring
  have hL2 : ‖L₂‖ ≤ CD * δ / k ^ 2 + CQ * A₀ ^ 2 / k := by
    have e : L₂ = (PP n₂ k G F - PP n₁ k G F) - (PP n₂ k G F - PP n₁ k G F - L₂) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add hd' bq)
  have hLs : ‖Ls‖ ≤ s / t * (CD * δ / k ^ 2 + CQ * A₀ ^ 2 / k) + CS * Gb / k ^ 2 := by
    rw [eLs]
    refine (norm_add_le _ _).trans (add_le_add ?_ hKg)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hst]
    exact mul_le_mul_of_nonneg_left hL2 hst.le
  -- combine
  have hT0' : T₁ ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) cT)
  have eX : Xr n₁ (ns - n₁) a b = s * Xr n₁ v a b := by
    have e : (ns - n₁) = fun x => s * v x := funext fun x => by
      show ns x - n₁ x = s * v x
      rw [hns x]; ring
    rw [e, Xr_smul]
  rw [eX] at hlin
  obtain ⟨Xv, hXv⟩ : ∃ Xv : ℝ, Xv = Xr n₁ v a b := ⟨_, rfl⟩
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
  have h5 : 2 * ‖Ls‖ / (cc * k⁻¹ ^ 2) ≤ 2 / cc * (CD * a1 + CQ * a2 + CS * Gb) := by
    have h6 : 2 * ‖Ls‖ / (cc * k⁻¹ ^ 2) ≤ 2 * (s / t * (CD * δ / k ^ 2 + CQ * A₀ ^ 2 / k) +
        CS * Gb / k ^ 2) / (cc * k⁻¹ ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have e7 : 2 * (s / t * (CD * δ / k ^ 2 + CQ * A₀ ^ 2 / k) +
        CS * Gb / k ^ 2) / (cc * k⁻¹ ^ 2) =
        2 / cc * (CD * (s / t * δ) + CQ * (s / t * (k * A₀ ^ 2)) + CS * Gb) := by
      field_simp
    rw [e7, ← ha1, ← ha2] at h6
    exact h6
  obtain ⟨Sa, hSa⟩ : ∃ Sa : ℝ, Sa = a1 + a2 + a3 + a4 + a5 := ⟨_, rfl⟩
  have hSa0 : 0 ≤ Sa := by rw [hSa]; linarith
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℝ, R₂ = k * B₁ ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + B₂) := ⟨_, rfl⟩
  have hR₂0 : 0 ≤ R₂ := by rw [hR₂]; positivity
  have hin : CD * a1 + CQ * a2 + CS * Gb ≤ W * Sa := by
    have eW : W = T + 2 * M₀ * T := by rw [hW]; ring
    have p := mul_nonneg (by positivity : 0 ≤ 2 * M₀) hT0
    have hW1 : CD ≤ W := by rw [eW, hT] at *; linarith
    have hW2 : CQ ≤ W := by rw [eW, hT] at *; linarith
    have hW4 : CS ≤ W := by rw [eW, hT] at *; linarith
    have hW3 : CS * (2 * M₀) ≤ W := by
      have h1 : CS ≤ T := by rw [hT]; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * M₀)
      rw [eW]; linarith
    have q1 := mul_le_mul_of_nonneg_right hW1 ha10
    have q2 := mul_le_mul_of_nonneg_right hW2 ha20
    have q3 := mul_le_mul_of_nonneg_right hW4 ha30
    have q4 := mul_le_mul_of_nonneg_right hW3 ha40
    have q5 := mul_le_mul_of_nonneg_right hW4 ha50
    rw [hGb, hSa]
    linarith
  have hlin' : ‖2 * Ls / T₁ + ((s * Xv : ℝ) : ℂ)‖ ≤ Cl * R₂ := by rw [hR₂]; exact hlin
  have eg : s / t * (δ + k * A₀ ^ 2 + A₀ ^ 2) + s * η + s ^ 2 * H₀ ^ 2 + k * B₁ ^ 2 +
      k⁻¹ * ((Real.sqrt k)⁻¹ + B₂) = Sa + R₂ := by
    rw [hSa, hR₂, ha1, ha2, ha3, ha4, ha5]; ring
  rw [eg]
  have h7 := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 2 / cc)
  have p6 : 0 ≤ Cl * Sa := mul_nonneg hCl.le hSa0
  have p7 : 0 ≤ 2 / cc * W * R₂ := by positivity
  have e9 : (Cl + 2 / cc * W) * (Sa + R₂) = Cl * R₂ + 2 / cc * (W * Sa) + Cl * Sa +
      2 / cc * W * R₂ := by ring
  rw [e9]
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.X2h_St
