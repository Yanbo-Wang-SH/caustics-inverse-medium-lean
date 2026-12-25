import PaperVerify.IM3Interp
import PaperVerify.IM3Green

/-!
# Theorem 5.1 (thm:far) from Lemma 5.3 (lem:far) and Theorem 2.2

`LemFar 𝒩`: the conclusion of lem:far, `δ_k ≤ C δ_k^∞ + C e^{−ck}‖n₁−n₂‖_{L²(Ω)}` (statement of the paper,
proved in `IM3FarLem`).
`thmFar_of`: `ThmCmain 𝒩 → LemFar 𝒩 → ThmFar 𝒩`.
-/

open Real Filter Topology

namespace PaperVerify.IM3

/-- The conclusion of lem:far for the class `𝒩^∞` -/
def LemFar (𝒩 : CausticClass) : Prop := ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
  ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ → ∀ k : ℝ, 1 ≤ k →
    ∀ Gs₁ Gs₂ A₁ A₂ : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n₁ k Gs₁ → IsScatGreen 𝒩.r₀ n₂ k Gs₂ →
      IsFarPattern n₁ k A₁ → IsFarPattern n₂ k A₂ → ∀ δ : ℝ, 0 ≤ δ → FarBound A₁ A₂ δ →
        DataBound Gs₁ Gs₂ (C * δ + C * exp (-(c * k)) * L2Omega (n₁ - n₂))

/-- `‖n₁−n₂‖_{L²(Ω)}` is uniformly bounded on the class -/
lemma L2Omega_bdd (𝒩 : CausticClass) : ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ →
    L2Omega (n₁ - n₂) ≤ Φ := by
  refine ⟨2 * |𝒩.M 0| * Real.sqrt (MeasureTheory.volume.real (Metric.ball (0 : E3) 1)),
    by positivity, fun n₁ n₂ h₁ h₂ => ?_⟩
  have hs := diff_Sm h₁ h₂
  rw [nL_eq_L2Omega 𝒩.r₀_lt hs]
  refine nL_le_of_bound 𝒩.r₀_lt hs fun x => ?_
  have := Dl_le hs.1 (𝒩.diff_bound 0 h₁ h₂) [] (by simp) (by simp) x
  exact this.trans (by linarith [le_abs_self (𝒩.M 0)])

lemma tendsto_rpow_exp (s : ℝ) {c : ℝ} (hc : 0 < c) (K : ℝ) :
    Tendsto (fun k : ℝ => K * (k ^ s * exp (-(c * k)))) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).const_mul K
  simpa [neg_mul] using h

/-- **Theorem 5.1 from Theorem 2.2 and lem:far** -/
theorem thmFar_of (𝒩 : CausticClass) (hC : ThmCmain 𝒩) (hF : LemFar 𝒩) : ThmFar 𝒩 := by
  obtain ⟨ε₁, hε₁, hA, hB⟩ := hC
  obtain ⟨C, c, hC0, hc0, hL⟩ := hF
  obtain ⟨Φ, hΦ0, hΦ⟩ := L2Omega_bdd 𝒩
  -- transfer of the threshold condition
  have ev1 : ∀ᶠ k : ℝ in atTop, C * Φ * (k ^ (1 : ℝ) * exp (-(c * k))) < ε₁ / 2 :=
    (tendsto_order.1 (tendsto_rpow_exp 1 hc0 (C * Φ))).2 _ (by linarith)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 ev1
  have thr : ∀ k : ℝ, k₁ ≤ k → 1 ≤ k → ∀ δ φ : ℝ, φ ≤ Φ → k * δ ≤ ε₁ / (2 * C) →
      k * (C * δ + C * exp (-(c * k)) * φ) ≤ ε₁ := by
    intro k hk hk1 δ φ hφ hδ
    have h1 := hk₁ k hk
    rw [rpow_one] at h1
    rw [le_div_iff₀ (by positivity)] at hδ
    have h2 : k * (C * exp (-(c * k)) * φ) ≤ k * (C * exp (-(c * k)) * Φ) := by gcongr
    nlinarith
  refine ⟨ε₁ / (2 * C), by positivity, ?_, ?_⟩
  · -- (a)
    intro Λ hΛ
    obtain ⟨kΛ, CΛ, H⟩ := hA Λ hΛ
    have ev2 : ∀ᶠ k : ℝ in atTop, |CΛ| * C * (k ^ (0 : ℝ) * exp (-(c * k))) < 1 / 2 :=
      (tendsto_order.1 (tendsto_rpow_exp 0 hc0 (|CΛ| * C))).2 _ (by norm_num)
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 ev2
    refine ⟨max (max kΛ k₁) (max k₂ 1), 2 * (|CΛ| * C),
      fun n₁ n₂ h₁ h₂ k hk A₁ A₂ hA₁ hA₂ δ hδ0 hδ hkδ hcj => ?_⟩
    have g1 : kΛ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
    have g2 : k₁ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
    have g3 : k₂ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have g4 : 1 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    obtain ⟨Gs₁, hG₁⟩ := exists_scatGreen 𝒩.μ_pos h₁.med g4
    obtain ⟨Gs₂, hG₂⟩ := exists_scatGreen 𝒩.μ_pos h₂.med g4
    have hD := hL n₁ n₂ h₁ h₂ k g4 Gs₁ Gs₂ A₁ A₂ hG₁ hG₂ hA₁ hA₂ δ hδ0 hδ
    set φ := L2Omega (n₁ - n₂) with hφ
    have hφ0 : 0 ≤ φ := L2Omega_nonneg _
    have hD0 : 0 ≤ C * δ + C * exp (-(c * k)) * φ := by positivity
    have h3 := H n₁ n₂ h₁ h₂ k g1 Gs₁ Gs₂ hG₁ hG₂ _ hD0 hD
      (thr k g2 g4 δ φ (hΦ n₁ n₂ h₁ h₂) hkδ) hcj
    have h4 : φ ≤ |CΛ| * (C * δ + C * exp (-(c * k)) * φ) :=
      h3.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hD0)
    have h5 := hk₂ k g3
    rw [rpow_zero, one_mul] at h5
    have h6 : |CΛ| * C * exp (-(c * k)) * φ ≤ 1 / 2 * φ := mul_le_mul_of_nonneg_right h5.le hφ0
    nlinarith
  · -- (b)
    intro ϑ σ hϑ0 hϑ1 hσ
    obtain ⟨kst, C₂, H⟩ := hB ϑ σ hϑ0 hϑ1 hσ
    have hs0 : 0 < 1 - ϑ := by linarith
    have ev3 : ∀ᶠ k : ℝ in atTop, (C * Φ) ^ (1 - ϑ) * (k ^ σ * exp (-(c * (1 - ϑ) * k))) < 1 :=
      (tendsto_order.1 (tendsto_rpow_exp σ (mul_pos hc0 hs0) ((C * Φ) ^ (1 - ϑ)))).2 _ (by norm_num)
    obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 ev3
    refine ⟨max (max kst k₁) (max k₂ 1), |C₂| * (C ^ (1 - ϑ) + 2),
      fun n₁ n₂ h₁ h₂ k hk A₁ A₂ hA₁ hA₂ δ hδ0 hδ hkδ => ?_⟩
    have g1 : kst ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
    have g2 : k₁ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
    have g3 : k₂ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have g4 : 1 ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
    have hk0 : 0 < k := by linarith
    obtain ⟨Gs₁, hG₁⟩ := exists_scatGreen 𝒩.μ_pos h₁.med g4
    obtain ⟨Gs₂, hG₂⟩ := exists_scatGreen 𝒩.μ_pos h₂.med g4
    have hD := hL n₁ n₂ h₁ h₂ k g4 Gs₁ Gs₂ A₁ A₂ hG₁ hG₂ hA₁ hA₂ δ hδ0 hδ
    set φ := L2Omega (n₁ - n₂) with hφ
    have hφ0 : 0 ≤ φ := L2Omega_nonneg _
    have hφΦ : φ ≤ Φ := hΦ n₁ n₂ h₁ h₂
    have hD0 : 0 ≤ C * δ + C * exp (-(c * k)) * φ := by positivity
    have h3 := H n₁ n₂ h₁ h₂ k g1 Gs₁ Gs₂ hG₁ hG₂ _ hD0 hD (thr k g2 g4 δ φ hφΦ hkδ)
    have hkσ : 0 < k ^ (-σ) := rpow_pos_of_pos hk0 _
    have t1 : (C * exp (-(c * k)) * φ) ^ (1 - ϑ) ≤ k ^ (-σ) := by
      have a1 : (C * exp (-(c * k)) * φ) ^ (1 - ϑ) ≤ (C * Φ * exp (-(c * k))) ^ (1 - ϑ) := by
        refine rpow_le_rpow (by positivity) ?_ hs0.le
        have : C * exp (-(c * k)) * φ ≤ C * exp (-(c * k)) * Φ := by gcongr
        linarith
      refine a1.trans ?_
      rw [mul_rpow (by positivity) (exp_pos _).le, ← exp_mul]
      have a2 := hk₂ k g3
      have a3 : -(c * k) * (1 - ϑ) = -(c * (1 - ϑ) * k) := by ring
      rw [a3, rpow_neg hk0.le]
      have hkp : 0 < k ^ σ := rpow_pos_of_pos hk0 _
      rw [← one_div, le_div_iff₀ hkp]
      nlinarith
    have t2 : (C * δ + C * exp (-(c * k)) * φ) ^ (1 - ϑ) ≤
        C ^ (1 - ϑ) * δ ^ (1 - ϑ) + k ^ (-σ) := by
      refine (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hs0.le (by linarith)).trans ?_
      rw [mul_rpow hC0.le hδ0]
      linarith
    have hP : 0 ≤ C ^ (1 - ϑ) := rpow_nonneg hC0.le _
    have hQ : 0 ≤ δ ^ (1 - ϑ) := rpow_nonneg hδ0 _
    have t3 : 0 ≤ (C * δ + C * exp (-(c * k)) * φ) ^ (1 - ϑ) + k ^ (-σ) :=
      add_nonneg (rpow_nonneg hD0 _) hkσ.le
    calc φ ≤ C₂ * ((C * δ + C * exp (-(c * k)) * φ) ^ (1 - ϑ) + k ^ (-σ)) := h3
      _ ≤ |C₂| * ((C * δ + C * exp (-(c * k)) * φ) ^ (1 - ϑ) + k ^ (-σ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) t3
      _ ≤ |C₂| * ((C ^ (1 - ϑ) + 2) * (δ ^ (1 - ϑ) + k ^ (-σ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          nlinarith [mul_nonneg hP hkσ.le]
      _ = _ := by ring

end PaperVerify.IM3

#print axioms PaperVerify.IM3.thmFar_of
