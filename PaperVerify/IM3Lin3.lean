import PaperVerify.IM3Lin2

/-!
# The core of (X2)

`lin_asym`: if `A₂ + k^{−1/2} + kA₁ ≤ ε_s`, the linear Born term
`L = ∫(pot n₂ − pot n₁)·u_F[n₁]·u_G[n₁]` (`F` is the wave packet at the entrance, `G` the test packet at the exit
of medium 1) satisfies
`|2L/T₁ + X_{n₁}(n₂−n₁)| ≤ C(kA₁² + k⁻¹(k^{−1/2} + A₂))`, `|T₁| ≥ c k^{−2}`.
Here `kA₁` is small, so there is no `2π` ambiguity, and the data are not used.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

lemma small2 {X D t : ℝ} (hXD : 2 * X ≤ D) (hD : 0 < D) (ht : t ≤ 1 / D) (ht0 : 0 ≤ t)
    (hX : 0 ≤ X) : X * t ≤ 1 / 2 := by
  have h1 : X * t ≤ X * (1 / D) := mul_le_mul_of_nonneg_left ht hX
  have h2 : X * (1 / D) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hD]; linarith
  linarith

set_option maxHeartbeats 3000000 in
theorem lin_asym (𝒩 : CausticClass) : ∃ C c εs : ℝ, 0 < C ∧ 0 < c ∧ 0 < εs ∧ ∀ n₁ n₂, 𝒩.mem n₁ →
    𝒩.mem n₂ → ∀ k : ℝ, 1 ≤ k → ∀ A₁ A₂ : ℝ, CjBound 1 (n₂ - n₁) A₁ → CjBound 2 (n₂ - n₁) A₂ →
    A₁ ≤ A₂ → A₂ + (Real.sqrt k)⁻¹ + k * A₁ ≤ εs → ∀ a b, St a b → ⟪a, b⟫ ≤ -1 →
    ∀ X₁ Y₁ X₂ Y₂, LinSys (Wr n₁ a b) (wL 𝒩) X₁ Y₁ → LinSys (Wr n₂ a b) (wL 𝒩) X₂ Y₂ →
    Y₁ 0 = N0 → Y₂ 0 = N0 → ∀ Ts, ExitT 𝒩 n₁ a b Ts →
    ∃ T₁ : ℂ, c * k⁻¹ ^ 2 ≤ ‖T₁‖ ∧
      ‖2 * (∫ x, (pot n₂ k x - pot n₁ k x) * (sol n₁ k (pk k a b N0) x *
          sol n₁ k (pk k (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2)
            (Nl (lamL 𝒩) (Mm X₁ Y₁ Ts))) x)) / T₁ + (Xr n₁ (n₂ - n₁) a b : ℂ)‖ ≤
        C * (k * A₁ ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + A₂)) := by
  obtain ⟨Cc, cc, εc, hCc, hcc, hεc, HC⟩ := ray_core 𝒩
  obtain ⟨CP, hCP, HP⟩ := PP_J 𝒩
  obtain ⟨CQ, hCQ, HQ⟩ := born_quad 𝒩 (w1L_ge1 𝒩)
  obtain ⟨CL, hCL, HL⟩ := born_lip 𝒩 (w1L_ge1 𝒩)
  obtain ⟨CE, εE, hCE, hεE, HE⟩ := E_lin 𝒩
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨K1, hK1d⟩ : ∃ K1 : ℝ, K1 = (2 * CL + 2 * CP + 3 * Cc) / cc := ⟨_, rfl⟩
  have hK1 : 0 < K1 := by rw [hK1d]; positivity
  obtain ⟨K2, hK2d⟩ : ∃ K2 : ℝ, K2 = |𝒩.M 0| * Tb 𝒩 + CE := ⟨_, rfl⟩
  have hK2 : 0 < K2 := by rw [hK2d]; positivity
  obtain ⟨D2, hD2d⟩ : ∃ D2 : ℝ, D2 = 2 * (K1 + Cc + K2) + 2 := ⟨_, rfl⟩
  have hD2 : 0 < D2 := by rw [hD2d]; positivity
  refine ⟨2 * CQ / cc + 16 * K2 ^ 2 + CE + (2 * CP + 3 * Cc) / cc + 11 * Cc + 1, cc,
    min (min εc εE) (1 / D2), by positivity, hcc, lt_min (lt_min hεc hεE) (by positivity), ?_⟩
  intro n₁ n₂ h₁ h₂ k hk A₁ A₂ c1 c2 hA hs a b hSt hab X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂ Ts hE
  have hk0 : 0 < k := by linarith
  have hA1 : 0 ≤ A₁ := (norm_nonneg _).trans (c1 0 (Nat.zero_le _) 0)
  have hA2 : 0 ≤ A₂ := hA1.trans hA
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hr0 : 0 < (Real.sqrt k)⁻¹ := inv_pos.2 hsk
  have hu : (0 : ℝ) < k⁻¹ ^ 2 := by positivity
  have hkA : 0 ≤ k * A₁ := mul_nonneg hk0.le hA1
  have hA1k : A₁ ≤ k * A₁ := by nlinarith
  obtain ⟨tot, htot⟩ : ∃ tot : ℝ, tot = A₂ + (Real.sqrt k)⁻¹ + k * A₁ := ⟨_, rfl⟩
  rw [← htot] at hs
  have htot0 : 0 ≤ tot := by rw [htot]; positivity
  have t1 : A₂ ≤ tot := by rw [htot]; linarith
  have t2 : (Real.sqrt k)⁻¹ ≤ tot := by rw [htot]; linarith
  have t3 : k * A₁ ≤ tot := by rw [htot]; linarith
  have s1 : tot ≤ εc := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have s2 : tot ≤ εE := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have s3 : tot ≤ 1 / D2 := hs.trans (min_le_right _ _)
  have hD1 : 1 / D2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hD2 (by norm_num)]; rw [hD2d]; nlinarith
  have hA11 : A₁ ≤ 1 := by linarith
  have f1 : K1 * tot ≤ 1 / 2 := small2 (by rw [hD2d]; linarith) hD2 s3 htot0 hK1.le
  have f2 : Cc * tot ≤ 1 / 2 := small2 (by rw [hD2d]; linarith) hD2 s3 htot0 hCc.le
  have f3 : K2 * tot ≤ 1 / 2 := small2 (by rw [hD2d]; linarith) hD2 s3 htot0 hK2.le
  have hE' := hE
  obtain ⟨hlo, hup, hnT, hqT⟩ := hE'
  have hTs0 : 0 ≤ Ts := (tauE_pos h₁).le.trans hlo
  have h6 : 0 < 6 / 𝒩.μ := by have := 𝒩.μ_pos; positivity
  have hTsT : Ts ≤ Tb 𝒩 := by
    have h86 : 6 / 𝒩.μ ≤ 8 / 𝒩.μ := by
      rw [div_le_div_iff_of_pos_right 𝒩.μ_pos]; norm_num
    have hTb : Tb 𝒩 = 8 / 𝒩.μ + 64 := rfl
    linarith
  obtain ⟨T₁, T₂, γ, c1e, c2e, cT, csq, cγ⟩ :=
    HC n₁ n₂ h₁ h₂ k hk A₁ A₂ c1 c2 hA (t1.trans s1) a b hSt X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂ Ts hE
  refine ⟨T₁, cT, ?_⟩
  obtain ⟨-, -, -, hNT, hNp, hNn⟩ := M0_props hL₁ hTs0 hTsT
  have hp1 : ‖(traj n₁ (a, b) Ts).2‖ = 1 := by
    rw [hSt.energy h₁, h₁.nic.one _ (by rw [hnT]; linarith [𝒩.r₀_lt])]
  have hyq : St (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2) := ⟨hnT, by rw [norm_neg, hp1]⟩
  have hN0 : ‖N0‖ ≤ w1L 𝒩 := by
    have := w1L_ge2 𝒩
    have h2 := lamL_ge 𝒩
    have h3 := sq_nonneg (eL 𝒩)
    linarith [N0_norm]
  have p1 := HP n₁ h₁ k hk a b hSt X₁ Y₁ hL₁ hY₁ _ _ hyq _ hNT hNp hNn
  have p2 := HP n₂ h₂ k hk a b hSt X₂ Y₂ hL₂ hY₂ _ _ hyq _ hNT hNp hNn
  have hsup : ∀ x, |n₂ x - n₁ x| ≤ A₁ := fun x => c1.abs_le x
  have bq := HQ n₁ n₂ h₁ h₂ A₁ hsup k hk _ _ hyq _ hNT hNp hNn a b hSt N0 N0_T N0_pos hN0
  have bl := HL n₁ n₂ h₁ h₂ A₁ hsup k hk _ _ hyq _ hNT hNp hNn a b hSt N0 N0_T N0_pos hN0
  have hEX := HE n₁ n₂ h₁ h₂ k hk A₁ A₂ c1 c2 hA ((hA1k.trans t3).trans s2) a b hSt hab
    X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂ Ts hE
  have hXb := Xr_bd hSt h₁ h₂ hab hE hTsT c1
  obtain ⟨Xv, hXv⟩ : ∃ Xv : ℝ, Xv = Xr n₁ (n₂ - n₁) a b := ⟨_, rfl⟩
  rw [← hXv] at hEX hXb ⊢
  obtain ⟨Ev, hEv⟩ : ∃ Ev : ℂ, Ev = Eph k (lamL 𝒩) (traj n₁ (a, b) Ts) (traj n₂ (a, b) Ts)
      (SS (traj n₁ (a, b)) Ts) (SS (traj n₂ (a, b)) Ts) (Mm X₁ Y₁ Ts) := ⟨_, rfl⟩
  rw [← hEv] at hEX csq
  have hEn : ‖Ev‖ ≤ K2 * (k * A₁) := by
    have e1 : Ev = (Ev - Complex.I * ((k * Xv : ℝ) : ℂ)) + Complex.I * ((k * Xv : ℝ) : ℂ) := by
      ring
    have h3 := norm_add_le (Ev - Complex.I * ((k * Xv : ℝ) : ℂ)) (Complex.I * ((k * Xv : ℝ) : ℂ))
    rw [← e1, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hk0] at h3
    have h4 : 𝒩.M 0 * A₁ * Tb 𝒩 ≤ |𝒩.M 0| * Tb 𝒩 * A₁ := by
      have := mul_le_mul_of_nonneg_right (le_abs_self (𝒩.M 0)) (mul_nonneg hA1 hT)
      linarith
    have h5 := mul_le_mul_of_nonneg_left (hXb.trans h4) hk0.le
    have h7 : CE * k * A₁ ^ 2 ≤ CE * (k * A₁) := by
      have : A₁ ^ 2 ≤ A₁ := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hCE.le hk0.le)
      linarith
    rw [hK2d]
    linarith
  have hE12 : ‖Ev‖ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left t3 hK2.le
    linarith
  have hg1 : Cc * A₂ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left t1 hCc.le
    linarith
  have hδ : k * (CL * A₁ / k ^ 2) = CL * (k * A₁) * k⁻¹ ^ 2 := by field_simp
  have hsmall : (2 * k * (CL * A₁ / k ^ 2) + 2 * (CP * (k⁻¹ ^ 2 * (Real.sqrt k)⁻¹)) +
      Cc * k⁻¹ ^ 2 * (Real.sqrt k)⁻¹ + Cc * k⁻¹ ^ 2 * ((Real.sqrt k)⁻¹ + A₂)) / (cc * k⁻¹ ^ 2) ≤
      1 / 2 := by
    have e : 2 * k * (CL * A₁ / k ^ 2) + 2 * (CP * (k⁻¹ ^ 2 * (Real.sqrt k)⁻¹)) +
        Cc * k⁻¹ ^ 2 * (Real.sqrt k)⁻¹ + Cc * k⁻¹ ^ 2 * ((Real.sqrt k)⁻¹ + A₂) =
        k⁻¹ ^ 2 * (2 * CL * (k * A₁) + (2 * CP + 2 * Cc) * (Real.sqrt k)⁻¹ + Cc * A₂) := by
      have : 2 * k * (CL * A₁ / k ^ 2) = 2 * (k * (CL * A₁ / k ^ 2)) := by ring
      rw [this, hδ]; ring
    rw [e, mul_comm cc, mul_div_mul_left _ _ hu.ne']
    have w1 : 2 * CL * (k * A₁) + (2 * CP + 2 * Cc) * (Real.sqrt k)⁻¹ + Cc * A₂ ≤
        (2 * CL + 2 * CP + 3 * Cc) * tot := by
      have a1 := mul_le_mul_of_nonneg_left t3 (by positivity : (0:ℝ) ≤ 2 * CL)
      have a2 := mul_le_mul_of_nonneg_left t2 (by positivity : (0:ℝ) ≤ 2 * CP + 2 * Cc)
      have a3 := mul_le_mul_of_nonneg_left t1 hCc.le
      linarith
    have w2 := div_le_div_of_nonneg_right w1 hcc.le
    have e2 : (2 * CL + 2 * CP + 3 * Cc) * tot / cc = K1 * tot := by rw [hK1d]; ring
    linarith
  have main := lin_alg hk0 c1e c2e p1 p2 bq bl cT (by positivity) csq cγ hg1 hE12 hEX hsmall
  refine main.trans ?_
  rw [div_le_iff₀ hk0]
  have eR : (2 * k * (CQ * A₁ ^ 2 / k) + 2 * (CP * (k⁻¹ ^ 2 * (Real.sqrt k)⁻¹)) +
      Cc * k⁻¹ ^ 2 * (Real.sqrt k)⁻¹ + Cc * k⁻¹ ^ 2 * ((Real.sqrt k)⁻¹ + A₂)) / (cc * k⁻¹ ^ 2) =
      2 * CQ / cc * (k ^ 2 * A₁ ^ 2) + ((2 * CP + 2 * Cc) * (Real.sqrt k)⁻¹ + Cc * A₂) / cc := by
    field_simp
    ring
  have eC : (2 * CQ / cc + 16 * K2 ^ 2 + CE + (2 * CP + 3 * Cc) / cc + 11 * Cc + 1) *
      (k * A₁ ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + A₂)) * k =
      (2 * CQ / cc + 16 * K2 ^ 2 + CE + (2 * CP + 3 * Cc) / cc + 11 * Cc + 1) *
      (k ^ 2 * A₁ ^ 2 + ((Real.sqrt k)⁻¹ + A₂)) := by
    field_simp
  rw [eR, eC]
  have hkk : 0 ≤ k ^ 2 * A₁ ^ 2 := by positivity
  have hra : 0 ≤ (Real.sqrt k)⁻¹ + A₂ := by positivity
  have b1 : ((2 * CP + 2 * Cc) * (Real.sqrt k)⁻¹ + Cc * A₂) / cc ≤
      (2 * CP + 3 * Cc) / cc * ((Real.sqrt k)⁻¹ + A₂) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hcc.le
    have := mul_nonneg hCc.le hr0.le
    have := mul_nonneg (by positivity : (0:ℝ) ≤ 2 * CP + 2 * Cc) hA2
    nlinarith
  have b2 : 11 * (Cc * A₂) ≤ 11 * Cc * ((Real.sqrt k)⁻¹ + A₂) := by
    have := mul_nonneg hCc.le hr0.le
    nlinarith
  have b3 : 16 * ‖Ev‖ ^ 2 ≤ 16 * K2 ^ 2 * (k ^ 2 * A₁ ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg _) hEn 2
    nlinarith
  have b4 : CE * k * A₁ ^ 2 ≤ CE * (k ^ 2 * A₁ ^ 2) := by
    have : k * A₁ ^ 2 ≤ k ^ 2 * A₁ ^ 2 := by nlinarith [sq_nonneg A₁]
    have := mul_le_mul_of_nonneg_left this hCE.le
    linarith
  have b5 : 0 ≤ 2 * CQ / cc * ((Real.sqrt k)⁻¹ + A₂) := by positivity
  have b6 : 0 ≤ (16 * K2 ^ 2 + CE) * ((Real.sqrt k)⁻¹ + A₂) := by positivity
  have b7 : 0 ≤ ((2 * CP + 3 * Cc) / cc + 11 * Cc) * (k ^ 2 * A₁ ^ 2) := by positivity
  have eF : (2 * CQ / cc + 16 * K2 ^ 2 + CE + (2 * CP + 3 * Cc) / cc + 11 * Cc + 1) *
      (k ^ 2 * A₁ ^ 2 + ((Real.sqrt k)⁻¹ + A₂)) =
      2 * CQ / cc * (k ^ 2 * A₁ ^ 2) + 16 * K2 ^ 2 * (k ^ 2 * A₁ ^ 2) + CE * (k ^ 2 * A₁ ^ 2) +
      (2 * CP + 3 * Cc) / cc * ((Real.sqrt k)⁻¹ + A₂) + 11 * Cc * ((Real.sqrt k)⁻¹ + A₂) +
      2 * CQ / cc * ((Real.sqrt k)⁻¹ + A₂) + (16 * K2 ^ 2 + CE) * ((Real.sqrt k)⁻¹ + A₂) +
      ((2 * CP + 3 * Cc) / cc + 11 * Cc) * (k ^ 2 * A₁ ^ 2) +
      (k ^ 2 * A₁ ^ 2 + ((Real.sqrt k)⁻¹ + A₂)) := by ring
  rw [eF]
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.lin_asym
