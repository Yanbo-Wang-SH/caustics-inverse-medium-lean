import PaperVerify.IM3Born3

/-!
# The core comparison along a single ray (without data; preparation for (X2))

`ray_core`: the part of the proof of `IM3RayB.ray_est` that does not depend on the data, stated as a separate
theorem.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

set_option maxHeartbeats 3000000 in
/-- **The core comparison along a single ray** (without data): if the `JJ` of the two media are close to the main
terms `T₁, T₂`, then `T₂² = γ e^{2E} T₁²`, `γ ≈ 1`, `|T₁| ≥ c k^{−2}` -/
theorem ray_core (𝒩 : CausticClass) : ∃ C c εs : ℝ, 0 < C ∧ 0 < c ∧ 0 < εs ∧ ∀ n₁ n₂, 𝒩.mem n₁ →
    𝒩.mem n₂ → ∀ k : ℝ, 1 ≤ k → ∀ A₁ A₂ : ℝ,
    CjBound 1 (n₂ - n₁) A₁ → CjBound 2 (n₂ - n₁) A₂ → A₁ ≤ A₂ → A₂ ≤ εs →
    ∀ a b, St a b → ∀ X₁ Y₁ X₂ Y₂, LinSys (Wr n₁ a b) (wL 𝒩) X₁ Y₁ →
    LinSys (Wr n₂ a b) (wL 𝒩) X₂ Y₂ → Y₁ 0 = N0 → Y₂ 0 = N0 → ∀ Ts, ExitT 𝒩 n₁ a b Ts →
    ∃ T₁ T₂ γ : ℂ,
      ‖JJ 𝒩 k (pk k (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2)
        (Nl (lamL 𝒩) (Mm X₁ Y₁ Ts))) (traj n₁ (a, b)) X₁ Y₁ - T₁‖ ≤
        C * k⁻¹ ^ 2 * (Real.sqrt k)⁻¹ ∧
      ‖JJ 𝒩 k (pk k (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2)
        (Nl (lamL 𝒩) (Mm X₁ Y₁ Ts))) (traj n₂ (a, b)) X₂ Y₂ - T₂‖ ≤
        C * k⁻¹ ^ 2 * ((Real.sqrt k)⁻¹ + A₂) ∧
      c * k⁻¹ ^ 2 ≤ ‖T₁‖ ∧
      T₂ ^ 2 = γ * Complex.exp (2 * Eph k (lamL 𝒩) (traj n₁ (a, b) Ts) (traj n₂ (a, b) Ts)
        (SS (traj n₁ (a, b)) Ts) (SS (traj n₂ (a, b)) Ts) (Mm X₁ Y₁ Ts)) * T₁ ^ 2 ∧
      ‖γ - 1‖ ≤ C * A₂ := by
  by_cases hne : ∃ n, 𝒩.mem n
  swap
  · exact ⟨1, 1, 1, one_pos, one_pos, one_pos, fun n₁ n₂ h₁ => (hne ⟨n₁, h₁⟩).elim⟩
  obtain ⟨n₀, hn₀⟩ := hne
  have he := eL_ge 𝒩
  have hlam := lamL_ge 𝒩
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have heL0 : 0 < eL 𝒩 := by linarith
  have hc₂ : (0 : ℝ) < 1 / eL 𝒩 ^ 2 := by positivity
  have hc₂' : 1 / eL 𝒩 ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hE0 : (0 : ℝ) ≤ eL 𝒩 ^ 2 := by positivity
  have hcT : 1 / eL 𝒩 ^ 2 ≤ 1 / eT (wL 𝒩) (Tb 𝒩) ^ 2 := le_of_eq (by rw [eL_eq])
  have hll : eL 𝒩 ^ 2 + 1 ≤ lamL 𝒩 := (lamL_eq 𝒩).ge
  have hc8 : (0 : ℝ) < 1 / eL 𝒩 ^ 2 / 8 := by positivity
  have hτ := tauE_pos hn₀
  have hρ := rhoE_pos hn₀
  obtain ⟨C₁, hC₁, HA₁⟩ := asym 𝒩 (wL 𝒩) hc₂ hc₂' hcT hE0 hll hτ hρ
  obtain ⟨C₂, hC₂, HA₂⟩ := asym 𝒩 (wL 𝒩) hc₂ hc₂' hcT hE0 hll hτ (half_pos hρ)
  obtain ⟨Cn, hCn, HN⟩ := near_data 𝒩
  obtain ⟨cA, hcAd⟩ : ∃ cA : ℝ, cA = Real.exp (-(3 / 2 * eL 𝒩 ^ 2 * Tb 𝒩)) := ⟨_, rfl⟩
  have hcA : 0 < cA := by rw [hcAd]; positivity
  obtain ⟨Cq, hCqd⟩ : ∃ Cq : ℝ, Cq = 9 / 2 * eL 𝒩 ^ 2 + 27 / 2 * (eL 𝒩 ^ 2) ^ 2 := ⟨_, rfl⟩
  have hCq : 0 < Cq := by rw [hCqd]; positivity
  obtain ⟨cK, hcKd⟩ : ∃ cK : ℝ, cK = (Real.pi / (lamL 𝒩 / 2)) ^ ((3 : ℝ) / 2) *
      Real.sqrt (Real.pi / Cq) := ⟨_, rfl⟩
  have hcK : 0 < cK := by
    rw [hcKd]
    have : 0 < Real.sqrt (Real.pi / Cq) := Real.sqrt_pos.2 (by positivity)
    positivity
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = 9 * eL 𝒩 ^ 2 + 27 * (eL 𝒩 ^ 2) ^ 2 := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hLd]; positivity
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = min (min (rhoE 𝒩 / 2) (tauE 𝒩 / 2)) (1 / 8) := ⟨_, rfl⟩
  have hm : 0 < m := by
    rw [hmd]; exact lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hm1 : m ≤ rhoE 𝒩 / 2 := by rw [hmd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ tauE 𝒩 / 2 := by rw [hmd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ 1 / 8 := by rw [hmd]; exact min_le_right _ _
  obtain ⟨cα, hcαd⟩ : ∃ cα : ℝ, cα = Cn / cA := ⟨_, rfl⟩
  have hcα : 0 < cα := by rw [hcαd]; positivity
  obtain ⟨cβ, hcβd⟩ : ∃ cβ : ℝ, cβ = 8 * L * Cn * eL 𝒩 ^ 2 := ⟨_, rfl⟩
  have hcβ : 0 < cβ := by rw [hcβd]; positivity
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = Cn + 24 * cα + 4 * cβ + 1 := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDd]; positivity
  refine ⟨C₁ + C₂ * (1 + 2 * Cn) + 6 * cα + cβ, cA * cK, m / D, by positivity, by positivity,
    by positivity, ?_⟩
  intro n₁ n₂ h₁ h₂ k hk A₁ A₂ c1 c2 hA hs a b hSt X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂ Ts hE
  have hk0 : 0 < k := by linarith
  have hA1 : 0 ≤ A₁ := (norm_nonneg _).trans (c1 0 (Nat.zero_le _) 0)
  have hA2 : 0 ≤ A₂ := hA1.trans hA
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hr0 : 0 < (Real.sqrt k)⁻¹ := inv_pos.2 hsk
  have f1 : Cn * A₁ ≤ m :=
    small_mul (by rw [hDd]; linarith) hD hm.le (hA.trans hs) hA1
  have f3 : 24 * cα * A₂ ≤ m :=
    small_mul (by rw [hDd]; linarith) hD hm.le hs hA2
  have f4 : 4 * cβ * A₁ ≤ m :=
    small_mul (by rw [hDd]; linarith) hD hm.le (hA.trans hs) hA1
  have hE' := hE
  obtain ⟨hlo, hup, hnT, hqT⟩ := hE'
  have hTs0 : 0 ≤ Ts := hτ.le.trans hlo
  have h6 : 0 < 6 / 𝒩.μ := by have := 𝒩.μ_pos; positivity
  have hTsT : Ts ≤ Tb 𝒩 := by
    have h86 : 6 / 𝒩.μ ≤ 8 / 𝒩.μ := by
      rw [div_le_div_iff_of_pos_right 𝒩.μ_pos]; norm_num
    have hTb : Tb 𝒩 = 8 / 𝒩.μ + 64 := rfl
    linarith
  have hz : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ‖traj n₂ (a, b) σ - traj n₁ (a, b) σ‖ ≤ Cn * A₁ :=
    fun σ h0 hσ => (HN n₁ n₂ h₁ h₂ A₁ A₂ c1 c2 hA a b hSt X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂ σ h0 hσ).1
  obtain ⟨hzT, hMd, hAd⟩ :=
    HN n₁ n₂ h₁ h₂ A₁ A₂ c1 c2 hA a b hSt X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂ Ts hTs0 hTsT
  have cross₁ := cross_self hSt h₁ hE
  have cross₂ := cross_near (n' := n₂) hSt h₁ hE (f1.trans hm1) (f1.trans hm2) (f1.trans hm3) hz
  have hp1 : ‖(traj n₁ (a, b) Ts).2‖ = 1 := by
    rw [hSt.energy h₁, h₁.nic.one _ (by rw [hnT]; linarith [𝒩.r₀_lt])]
  have hfree2 := cross₂.2.2.1 Ts (by rw [sub_self, abs_zero]; exact hτ.le)
  have hp2 : ‖(traj n₂ (a, b) Ts).2‖ = 1 := by
    rw [hSt.energy h₂, h₂.nic.one _ hfree2.le]
  obtain ⟨hsym, hM0, h0, hNT, hNp, hNn⟩ := M0_props hL₁ hTs0 hTsT
  have hyq : St (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2) := ⟨hnT, by rw [norm_neg, hp1]⟩
  have a1 := HA₁ n₁ h₁ a b hSt X₁ Y₁ hL₁ k hk (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2)
    (Mm X₁ Y₁ Ts) hsym hM0 h0 Ts cross₁
  have a2 := HA₂ n₂ h₂ a b hSt X₂ Y₂ hL₂ k hk (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2)
    (Mm X₁ Y₁ Ts) hsym hM0 h0 Ts cross₂
  have hq1 := q0_re_le (M0 := Mm X₁ Y₁ Ts) hc₂ hc₂' hsym hM0 hE0 hll h0 hp1
  have hq2 := q0_re_le (M0 := Mm X₁ Y₁ Ts) hc₂ hc₂' hsym hM0 hE0 hll h0 hp2
  have hq1n := q0_ne' hc8 hq1
  have hq2n := q0_ne' hc8 hq2
  have ez1 : (traj n₁ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2 = 0 := add_neg_cancel _
  have ez2 : (traj n₁ (a, b) Ts).1 - (traj n₁ (a, b) Ts).1 = 0 := sub_self _
  have e1 : ∫ s, mF k (lamL 𝒩) (Mm X₁ Y₁ Ts) ((traj n₁ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2)
      ((traj n₁ (a, b) Ts).1 - (traj n₁ (a, b) Ts).1) (traj n₁ (a, b) Ts).2 s =
      Kk k (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₁ (a, b) Ts).2 := by
    rw [ez1, ez2]
    exact mdl_K0' (M := Mm X₁ Y₁ Ts) hsym hk0 (by linarith) _ hc8 hq1
  have e2 : ‖(traj n₁ (a, b) Ts).1 - (traj n₁ (a, b) Ts).1‖ = 0 := by rw [ez2, norm_zero]
  have e3 : ‖Mm X₁ Y₁ Ts - Mm X₁ Y₁ Ts‖ = 0 := by rw [sub_self, norm_zero]
  have e4 : (Real.sqrt k)⁻¹ + ‖(traj n₁ (a, b) Ts).1 - (traj n₁ (a, b) Ts).1‖ +
      ‖Mm X₁ Y₁ Ts - Mm X₁ Y₁ Ts‖ = (Real.sqrt k)⁻¹ := by rw [e2, e3, add_zero, add_zero]
  rw [e1, e4] at a1
  have e5 : ∫ s, mF k (lamL 𝒩) (Mm X₁ Y₁ Ts) ((traj n₂ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2)
      ((traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1) (traj n₂ (a, b) Ts).2 s =
      Kk k (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₂ (a, b) Ts).2 *
        Complex.exp (k * Qm (lamL 𝒩) (Mm X₁ Y₁ Ts)
          ((traj n₂ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2)
          ((traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1) (traj n₂ (a, b) Ts).2) :=
    mdl_K (M := Mm X₁ Y₁ Ts) hsym hk0 (by linarith) _ _ _ (by linarith)
  rw [e5] at a2
  have hu : (0 : ℝ) < k⁻¹ ^ 2 := by positivity
  have hyx : ‖(traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1‖ ≤ Cn * A₂ := by
    rw [norm_sub_rev]
    exact ((norm_fst_le (traj n₂ (a, b) Ts - traj n₁ (a, b) Ts)).trans hzT).trans
      (mul_le_mul_of_nonneg_left hA hCn.le)
  have hpp : ‖(traj n₁ (a, b) Ts).2 - (traj n₂ (a, b) Ts).2‖ ≤ Cn * A₁ := by
    rw [norm_sub_rev]
    exact (norm_snd_le (traj n₂ (a, b) Ts - traj n₁ (a, b) Ts)).trans hzT
  have b2 := a2.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hyx) hMd)
    (mul_nonneg hC₂.le hu.le))
  have hph := ph_one k (SS (traj n₁ (a, b)) Ts) (traj n₁ (a, b) Ts).2
    ((traj n₁ (a, b) Ts).1 - (traj n₁ (a, b) Ts).1)
  have hAl : cA ≤ ‖AA X₁ Y₁ Ts‖ := by rw [hcAd, eL_eq]; exact (AA_bound hL₁ hTs0 hTsT).1
  have hKl : cK * k⁻¹ ^ 2 ≤ ‖Kk k (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₁ (a, b) Ts).2‖ := by
    rw [hcKd]
    refine Kk_ge hk0 (by linarith) hq1n ?_
    rw [hCqd]
    exact q0_norm hM0 hlam hp1
  have hcKu : 0 ≤ cK * k⁻¹ ^ 2 := by positivity
  have hT1 := norm3 hph hAl hKl hcKu
  have ha1 : AA X₁ Y₁ Ts ≠ 0 := norm_pos_iff.1 (hcA.trans_le hAl)
  have hα : ‖AA X₂ Y₂ Ts / AA X₁ Y₁ Ts - 1‖ ≤ cα * A₂ := by
    have e7 : AA X₂ Y₂ Ts / AA X₁ Y₁ Ts - 1 = (AA X₂ Y₂ Ts - AA X₁ Y₁ Ts) / AA X₁ Y₁ Ts := by
      field_simp
    rw [e7, norm_div, hcαd, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hAd hcA hAl
  have hK := Kk_ratio (lam := lamL 𝒩) hk0 hq1n hq2n
  have hq2l : 1 / eL 𝒩 ^ 2 / 8 ≤ ‖q0 (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₂ (a, b) Ts).2‖ := by
    have h3 := Complex.abs_re_le_norm (q0 (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₂ (a, b) Ts).2)
    rw [abs_of_nonpos (by linarith)] at h3
    linarith
  have hβ : ‖q0 (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₁ (a, b) Ts).2 /
      q0 (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₂ (a, b) Ts).2 - 1‖ ≤ cβ * A₁ := by
    have e8 : q0 (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₁ (a, b) Ts).2 /
        q0 (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₂ (a, b) Ts).2 - 1 =
        (q0 (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₁ (a, b) Ts).2 -
          q0 (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₂ (a, b) Ts).2) /
        q0 (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₂ (a, b) Ts).2 := by
      field_simp
    have h4 := (q0_lip hM0 hlam hp1 hp2).trans
      (mul_le_mul_of_nonneg_left hpp (by positivity))
    rw [← hLd] at h4
    rw [e8, norm_div]
    have h5 := div_le_div₀ (by positivity : 0 ≤ L * (Cn * A₁)) h4 hc8 hq2l
    refine h5.trans (le_of_eq ?_)
    rw [hcβd]; field_simp
  have hC2p : 0 < C₂ * (1 + 2 * Cn) := by positivity
  have hCa : C₁ ≤ C₁ + C₂ * (1 + 2 * Cn) + 6 * cα + cβ := by linarith
  have hCb : C₂ * (1 + 2 * Cn) ≤ C₁ + C₂ * (1 + 2 * Cn) + 6 * cα + cβ := by linarith
  have hα1 : cα * A₂ ≤ 1 := by linarith
  have hβ1 : cβ * A₁ ≤ 1 := by linarith
  have hsq := sq_id (a₁ := AA X₁ Y₁ Ts) (a₂ := AA X₂ Y₂ Ts)
    (c₁ := Complex.exp (Complex.I * k * ((SS (traj n₁ (a, b)) Ts : ℂ) +
        ∑ i, (((traj n₁ (a, b) Ts).2 i : ℝ) : ℂ) *
          ((((traj n₁ (a, b) Ts).1 - (traj n₁ (a, b) Ts).1) i : ℝ) : ℂ))))
    (c₂ := Complex.exp (Complex.I * k * ((SS (traj n₂ (a, b)) Ts : ℂ) +
        ∑ i, (((traj n₂ (a, b) Ts).2 i : ℝ) : ℂ) *
          ((((traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1) i : ℝ) : ℂ))))
    (eQ := Complex.exp (k * Qm (lamL 𝒩) (Mm X₁ Y₁ Ts)
          ((traj n₂ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2)
          ((traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1) (traj n₂ (a, b) Ts).2)) ha1 (exp_id _ _ _ _) hK
  have hγ := gam_est hα hβ hα1 hβ1
  refine ⟨AA X₁ Y₁ Ts * Complex.exp (Complex.I * k * ((SS (traj n₁ (a, b)) Ts : ℂ) +
        ∑ i, (((traj n₁ (a, b) Ts).2 i : ℝ) : ℂ) *
          ((((traj n₁ (a, b) Ts).1 - (traj n₁ (a, b) Ts).1) i : ℝ) : ℂ))) *
      Kk k (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₁ (a, b) Ts).2,
    AA X₂ Y₂ Ts * Complex.exp (Complex.I * k * ((SS (traj n₂ (a, b)) Ts : ℂ) +
        ∑ i, (((traj n₂ (a, b) Ts).2 i : ℝ) : ℂ) *
          ((((traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1) i : ℝ) : ℂ))) *
      (Kk k (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₂ (a, b) Ts).2 * Complex.exp (k * Qm (lamL 𝒩) (Mm X₁ Y₁ Ts)
          ((traj n₂ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2)
          ((traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1) (traj n₂ (a, b) Ts).2)),
    (AA X₂ Y₂ Ts / AA X₁ Y₁ Ts) ^ 2 *
      (q0 (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₁ (a, b) Ts).2 /
        q0 (lamL 𝒩) (Mm X₁ Y₁ Ts) (traj n₂ (a, b) Ts).2), ?_, ?_, ?_, ?_, ?_⟩
  · exact a1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCa hu.le) hr0.le)
  · refine b2.trans ?_
    have p1 : 0 ≤ C₂ * k⁻¹ ^ 2 * (2 * Cn * (Real.sqrt k)⁻¹ + A₂) := by positivity
    have e8 : C₂ * (1 + 2 * Cn) * k⁻¹ ^ 2 * ((Real.sqrt k)⁻¹ + A₂) =
        C₂ * k⁻¹ ^ 2 * ((Real.sqrt k)⁻¹ + Cn * A₂ + Cn * A₂) +
          C₂ * k⁻¹ ^ 2 * (2 * Cn * (Real.sqrt k)⁻¹ + A₂) := by ring
    have e9 : C₂ * k⁻¹ ^ 2 * ((Real.sqrt k)⁻¹ + Cn * A₂ + Cn * A₂) ≤
        C₂ * (1 + 2 * Cn) * k⁻¹ ^ 2 * ((Real.sqrt k)⁻¹ + A₂) := by rw [e8]; linarith
    exact e9.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCb hu.le)
      (by positivity))
  · refine le_trans (le_of_eq ?_) hT1
    ring
  · rw [Eph]
    exact hsq
  · refine hγ.trans ?_
    have g2 : cβ * A₁ ≤ cβ * A₂ := mul_le_mul_of_nonneg_left hA hcβ.le
    have p3 : 0 ≤ (C₁ + C₂ * (1 + 2 * Cn)) * A₂ := by positivity
    have e7 : (C₁ + C₂ * (1 + 2 * Cn) + 6 * cα + cβ) * A₂ =
        (C₁ + C₂ * (1 + 2 * Cn)) * A₂ + 6 * (cα * A₂) + cβ * A₂ := by ring
    rw [e7]; linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.ray_core
