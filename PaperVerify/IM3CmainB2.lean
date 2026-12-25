import PaperVerify.IM3XrayN

/-!
# Theorem 2.2 (b) without (eq:xray)

`cmainB_new`: there is `ε₀ > 0` such that for `ε₁ ≤ ε₀` part (b) follows from (eq:small) and prop:lin.
The ray estimate is `xray_new` ((X1) and (X2)): (X1) is used for `φ ≥ k^{−5/4}` and (X2) otherwise.
In both cases `X ≤ 2C(δ + k^{−1/8}φ^a + φ^{2a})` (`a ≥ 9/10`), and then `scalar_b` applies with
`k` replaced by `k^{1/8}` and `σ` by `8σ`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff
open Real

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- Choice of the exponents, with the additional condition `θ' ≤ 1/10` compared with `exponents` -/
lemma exponents2 (Ns : ℕ) {ϑ σ : ℝ} (hϑ0 : 0 < ϑ) (hσ : 0 < σ) :
    ∃ (N₂ : ℕ) (θ' : ℝ), Ns + 1 < N₂ ∧ 0 < θ' ∧ θ' ≤ 1 / 10 ∧
      ((Ns : ℝ) + 1) / N₂ ≤ ϑ ∧ 0 < ((Ns : ℝ) + 1) / N₂ ∧ ((Ns : ℝ) + 1) / N₂ < 1 ∧
      1 / 2 < (1 - ((Ns : ℝ) + 1) / N₂) * (1 - θ') ∧
      σ * (((Ns : ℝ) + 1) / N₂ + θ' - ((Ns : ℝ) + 1) / N₂ * θ') ≤ 1 - ((Ns : ℝ) + 1) / N₂ := by
  set η : ℝ := min (min ϑ (1 / 10)) (1 / (4 * (σ + 1))) with hη
  have hη0 : 0 < η := by positivity
  have h1 : η ≤ ϑ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : η ≤ 1 / 10 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : η * (4 * (σ + 1)) ≤ 1 := by
    have : η ≤ 1 / (4 * (σ + 1)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨N, hN⟩ := exists_nat_gt (((Ns : ℝ) + 1) / η)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  set θ := ((Ns : ℝ) + 1) / N with hθ
  have hθ0 : 0 < θ := by positivity
  have hθη : θ < η := by
    rw [hθ, div_lt_iff₀ hN0]; rwa [div_lt_iff₀ hη0, mul_comm] at hN
  have hθ1 : θ < 1 := by linarith
  refine ⟨N, η, ?_, hη0, h2, hθη.le.trans h1, hθ0, hθ1, by nlinarith, ?_⟩
  · have : (Ns : ℝ) + 1 < N := by rwa [hθ, div_lt_one hN0] at hθ1
    exact_mod_cast this
  · have h4 : θ + η - θ * η ≤ 2 * η := by nlinarith
    have h5 : σ * (θ + η - θ * η) ≤ σ * (2 * η) := mul_le_mul_of_nonneg_left h4 hσ.le
    nlinarith

set_option maxHeartbeats 1600000 in
theorem cmainB_new (𝒩 : CausticClass) {Ns : ℕ} : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε₁ : ℝ, ε₁ ≤ ε₀ →
    Small 𝒩 ε₁ → Lin 𝒩 (fun n₁ n₂ => XP 𝒩.r₀ n₁ (n₁ - n₂)) Ns → CmainB 𝒩 ε₁ := by
  obtain ⟨ε₀, hε₀, HX⟩ := xray_new 𝒩
  refine ⟨ε₀, hε₀, fun ε₁ hε hS hL => ?_⟩
  intro ϑ σ hϑ0 hϑ1 hσ
  obtain ⟨N₂, θ', hN₂, hθ'0, hθ'10, hθϑ, hθ0, hθ1, hhalf, hexp⟩ :=
    exponents2 Ns hϑ0 (show 0 < 8 * σ by positivity)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = ((Ns : ℝ) + 1) / N₂ := ⟨_, rfl⟩
  rw [← hθ] at hθϑ hθ0 hθ1 hhalf hexp
  obtain ⟨κ, k₁, hκ, HS⟩ := hS
  obtain ⟨C₂, HL⟩ := hL N₂ hN₂
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 1 - θ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 - θ' := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have ha9 : 9 / 10 ≤ a := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  obtain ⟨C, k₀, p₀, hC, hk₀, hp₀, H⟩ := HX a ha0 ha1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |C₂| * (2 * |𝒩.M N₂|) ^ θ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * C := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = D * B ^ s := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hp : 0 < 2 * a * s - 1 := by rw [ha, hs]; nlinarith
  have h2 : Tendsto (fun k => |κ k|) atTop (nhds 0) := by simpa using hκ.abs
  have hκ2 : ∀ᶠ k in atTop, E * |κ k| ^ (2 * a * s - 1) < 1 / 4 := by
    have h3 := (h2.rpow_const (Or.inr hp.le)).const_mul E
    rw [zero_rpow hp.ne', mul_zero] at h3
    exact (tendsto_order.1 h3).2 _ (by norm_num)
  have hκ3 : ∀ᶠ k in atTop, |κ k| ^ a < p₀ := by
    have h3 := h2.rpow_const (Or.inr ha0.le)
    rw [zero_rpow ha0.ne'] at h3
    exact (tendsto_order.1 h3).2 _ hp₀
  have hκ4 : ∀ᶠ k in atTop, |κ k| < 1 := (tendsto_order.1 h2).2 _ one_pos
  obtain ⟨k₃, hk₃⟩ := eventually_atTop.1 (hκ2.and (hκ3.and hκ4))
  refine ⟨max (max k₁ k₀) (max k₃ (max 1 ε₁)),
    2 * (D * B ^ s) + 2 * ((1 - a * s) *
      (D * B ^ s * (4 * (a * s)) ^ (a * s)) ^ (1 / (1 - a * s))),
    fun n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ hG₁ hG₂ δ hδ0 hδ hkδ => ?_⟩
  have hk1 : k₁ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
  have hk2 : k₀ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
  have hk3 : k₃ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk4 : 1 ≤ k :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk
  have hk5 : ε₁ ≤ k :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk
  have hk0 : 0 < k := by linarith
  have hδ1 : δ ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = L2Omega (n₁ - n₂) := ⟨_, rfl⟩
  have hφ0 : 0 ≤ φ := by rw [hφ]; exact L2Omega_nonneg _
  obtain ⟨hk3a, hk3b, hk3c⟩ := hk₃ k hk3
  have hsm : φ ≤ |κ k| := by
    rw [hφ]
    exact (HS n₁ n₂ h₁ h₂ k hk1 Gs₁ Gs₂ hG₁ hG₂ δ hδ0 hδ hkδ).trans (le_abs_self _)
  have hφ1 : φ ≤ 1 := by linarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = φ ^ a := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; exact rpow_nonneg hφ0 _
  have hPp : P ≤ p₀ := by rw [hP]; exact (rpow_le_rpow hφ0 hsm ha0.le).trans hk3b.le
  have hφP : φ ≤ P := by
    rw [hP]
    rcases hφ0.eq_or_lt with h0 | h0
    · rw [← h0, zero_rpow ha0.ne']
    · have := rpow_le_rpow_of_exponent_ge h0 hφ1 ha1.le
      rwa [rpow_one] at this
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = Real.sqrt (Real.sqrt (Real.sqrt k)) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = m⁻¹ := ⟨_, rfl⟩
  have hsk1 : 1 ≤ Real.sqrt k := by rw [Real.one_le_sqrt]; exact hk4
  have hssk1 : 1 ≤ Real.sqrt (Real.sqrt k) := by rw [Real.one_le_sqrt]; exact hsk1
  have hm1 : 1 ≤ m := by rw [hm, Real.one_le_sqrt]; exact hssk1
  have hg0 : 0 < g := by rw [hg]; positivity
  have hg1 : g ≤ 1 := by rw [hg]; exact inv_le_one_of_one_le₀ hm1
  have hg2 : g ^ 2 = (Real.sqrt (Real.sqrt k))⁻¹ := by
    rw [hg, hm, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hg4 : g ^ 4 = (Real.sqrt k)⁻¹ := by
    have : g ^ 4 = (g ^ 2) ^ 2 := by ring
    rw [this, hg2, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hg8 : g ^ 8 = k⁻¹ := by
    have : g ^ 8 = (g ^ 4) ^ 2 := by ring
    rw [this, hg4, inv_pow, Real.sq_sqrt hk0.le]
  have hkg : k * g ^ 8 = 1 := by rw [hg8]; exact mul_inv_cancel₀ hk0.ne'
  have hX1 : XP 𝒩.r₀ n₁ (n₁ - n₂) ≤ B * (δ + g * P + P ^ 2) := by
    have hQ : 0 ≤ B * (δ + g * P + P ^ 2) := by positivity
    refine Real.iSup_le (fun β => ?_) hQ
    obtain ⟨hi, hii⟩ := H n₁ n₂ h₁ h₂ k hk2 Gs₁ Gs₂ hG₁ hG₂ δ hδ0 hδ P (by rw [hP, hφ]) β.1 β.2
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = |Xr n₁ (n₁ - n₂) β.1.1 (wm β.1)| := ⟨_, rfl⟩
    rw [← hx] at hi hii ⊢
    have hgP : 0 ≤ g * P := by positivity
    have hpw : ∀ i j : ℕ, i ≤ j → g ^ j ≤ g ^ i := fun i j hij =>
      pow_le_pow_of_le_one hg0.le hg1 hij
    have hg21 : g ^ 2 ≤ g := by simpa using hpw 1 2 (by norm_num)
    have hg81 : g ^ 8 ≤ g := by simpa using hpw 1 8 (by norm_num)
    have hPsq : 0 ≤ P ^ 2 := sq_nonneg P
    by_cases hc : g ^ 10 ≤ φ
    · have h := hi hPp (hkδ.trans hε)
      rw [← hg8, ← hg4] at h
      have t1 : g ^ 8 * g ^ 4 ≤ g * P := by
        have e : g ^ 8 * g ^ 4 = g ^ 2 * g ^ 10 := by ring
        rw [e]
        have h1 : g ^ 2 * g ^ 10 ≤ g ^ 2 * P :=
          mul_le_mul_of_nonneg_left (hc.trans hφP) (by positivity)
        have h2 : g ^ 2 * P ≤ g * P := mul_le_mul_of_nonneg_right hg21 hP0
        linarith
      have t2 : g ^ 8 * P ≤ g * P := mul_le_mul_of_nonneg_right hg81 hP0
      have h3 : δ + g ^ 8 * g ^ 4 + g ^ 8 * P + P ^ 2 ≤ 2 * (δ + g * P + P ^ 2) := by linarith
      have h4 := h.trans (mul_le_mul_of_nonneg_left h3 hC.le)
      rw [hB]
      linarith
    · push Not at hc
      have hP9 : P ≤ g ^ 9 := by
        have h1 : P ≤ (g ^ 10) ^ a := by rw [hP]; exact rpow_le_rpow hφ0 hc.le ha0.le
        have e2 : (g ^ 10) ^ a = g ^ ((10 : ℝ) * a) := by
          rw [← Real.rpow_natCast g 10, ← Real.rpow_mul hg0.le]; norm_num
        have h3 : g ^ ((10 : ℝ) * a) ≤ g ^ ((9 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hg0 hg1 (by push_cast; linarith)
        rw [Real.rpow_natCast] at h3
        rw [e2] at h1
        exact h1.trans h3
      rw [← hg2] at hii
      have t1 : k * P ^ 2 ≤ g * P := by
        have h1 : k * P ≤ k * g ^ 9 := mul_le_mul_of_nonneg_left hP9 hk0.le
        have e : k * g ^ 9 = g := by
          have : k * g ^ 9 = (k * g ^ 8) * g := by ring
          rw [this, hkg, one_mul]
        rw [e] at h1
        have h5 := mul_le_mul_of_nonneg_right h1 hP0
        have e2 : k * P ^ 2 = k * P * P := by ring
        linarith
      have t2 : g ^ 2 * P ≤ g * P := mul_le_mul_of_nonneg_right hg21 hP0
      have h3 : δ + k * P ^ 2 + g ^ 2 * P ≤ 2 * (δ + g * P + P ^ 2) := by linarith
      have h4 := hii.trans (mul_le_mul_of_nonneg_left h3 hC.le)
      rw [hB]
      linarith
  have hl := HL n₁ n₂ h₁ h₂ _ (𝒩.diff_bound N₂ h₁ h₂)
  beta_reduce at hl
  rw [← hθ, ← hs, ← hφ] at hl
  have hXn := XP_nonneg 𝒩.r₀ n₁ (n₁ - n₂)
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = XP 𝒩.r₀ n₁ (n₁ - n₂) := ⟨_, rfl⟩
  rw [← hXd] at hl hX1 hXn
  have hmain : φ ≤ D * (B * (δ + m⁻¹ * φ ^ a + (φ ^ a) ^ 2)) ^ s := by
    rw [← hg, ← hP]
    have hMM : 0 ≤ 𝒩.M N₂ := (norm_nonneg _).trans (h₁.2.2.2.1 N₂ 0 (Nat.zero_le _) 0)
    have hM : (2 * 𝒩.M N₂) ^ θ ≤ (2 * |𝒩.M N₂|) ^ θ := by rw [abs_of_nonneg hMM]
    have hXs := rpow_nonneg hXn s
    have hMn : 0 ≤ (2 * 𝒩.M N₂) ^ θ := by positivity
    calc φ ≤ C₂ * X ^ s * (2 * 𝒩.M N₂) ^ θ := hl
      _ ≤ |C₂| * X ^ s * (2 * |𝒩.M N₂|) ^ θ := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hXs) hM hMn (by positivity)
      _ = D * X ^ s := by rw [hD]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow hXn hX1 hs0.le) hD0
  have hsmall : D * B ^ s * φ ^ (2 * a * s - 1) ≤ 1 / 4 := by
    rw [← hE]
    exact (mul_le_mul_of_nonneg_left (rpow_le_rpow hφ0 hsm hp.le) hE0).trans hk3a.le
  have hres := scalar_b (θ' := θ') (ϑ := ϑ) (σ := 8 * σ) hφ0 hδ0 hδ1 hm1 hs0 hs1 ha0 ha1 hD0 hB0
    (by rw [hs]; linarith) (by linarith)
    (by
      have : 1 - a * s = θ + θ' - θ * θ' := by rw [ha, hs]; ring
      rw [this, hs]; exact hexp) hmain hsmall
  have em : m = k ^ ((1 : ℝ) / 8) := by
    rw [hm, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hk0.le,
      ← Real.rpow_mul hk0.le]
    norm_num
  have ek : m ^ (-(8 * σ)) = k ^ (-σ) := by
    rw [em, ← Real.rpow_mul hk0.le]
    congr 1
    ring
  rw [ek] at hres
  rw [← hφ]
  exact hres

end PaperVerify.IM3

#print axioms PaperVerify.IM3.cmainB_new
