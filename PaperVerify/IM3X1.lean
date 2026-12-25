import PaperVerify.IM3Cont3

/-!
# (X1): a bound for ray integrals

`EF`: the exponent `E` on the ray `(a,b)` (with the chosen exit time and `M`).
* `EF_est`: `|e^{2E} − 1| ≤ C(kδ + k^{−1/2} + A₂)`;
* `EF_cont`: continuity along the family of rays `apath e b t`; `EF_free`: `E = 0` if the ray does not meet `Ω₀`;
* **`X1_St`**: `|X_{n₁}(n₂−n₁)| ≤ C(δ + k⁻¹(k^{−1/2} + A₂) + A₁²)`
  under the condition `kδ + k^{−1/2} + A₂ ≤ ε_s`; the `2π` ambiguity is removed by continuity along the family of
  rays.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The exponent on the ray `(a,b)` -/
noncomputable def EF (𝒩 : CausticClass) (n₁ n₂ : E3 → ℝ) (k : ℝ) (a b : E3) : ℂ :=
  Eph k (lamL 𝒩) (traj n₁ (a, b) (TsF 𝒩 n₁ a b)) (traj n₂ (a, b) (TsF 𝒩 n₁ a b))
    (SS (traj n₁ (a, b)) (TsF 𝒩 n₁ a b)) (SS (traj n₂ (a, b)) (TsF 𝒩 n₁ a b))
    (MF 𝒩 n₁ a b (TsF 𝒩 n₁ a b))

section

variable {𝒩 : CausticClass} {n n₁ n₂ : E3 → ℝ} {a a' b : E3}

lemma TsF_mem (hSt : St a b) (hn : 𝒩.mem n) (hab : ⟪a, b⟫ ≤ -1) :
    0 ≤ TsF 𝒩 n a b ∧ TsF 𝒩 n a b ≤ Tb 𝒩 := by
  obtain ⟨hlo, hup, -, -⟩ := TsF_spec hSt hn hab
  have h6 : 0 < 6 / 𝒩.μ := by have := 𝒩.μ_pos; positivity
  have h86 : 6 / 𝒩.μ ≤ 8 / 𝒩.μ := by
    rw [div_le_div_iff_of_pos_right 𝒩.μ_pos]; norm_num
  have hTb : Tb 𝒩 = 8 / 𝒩.μ + 64 := rfl
  exact ⟨(tauE_pos hn).le.trans hlo, by linarith⟩

lemma traj_lip2 (hn : 𝒩.mem n) (ha' : St a' b) {σ σ' : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ Tb 𝒩) :
    ‖traj n (a', b) σ' - traj n (a, b) σ‖ ≤
      (𝒩.M 0 + cG 𝒩 0 + Real.exp (max 1 (cG 𝒩 1) * Tb 𝒩)) * (|σ' - σ| + ‖a' - a‖) := by
  have hM := M0_ge hn
  have hcg := cG_nonneg 𝒩 0
  have h1 : ‖traj n (a', b) σ' - traj n (a', b) σ‖ ≤ (𝒩.M 0 + cG 𝒩 0) * |σ' - σ| := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine (ha'.x_lip hn σ' σ).trans ?_
      nlinarith [abs_nonneg (σ' - σ)]
    · refine (St.p_lip (a := a') (b := b) hn σ' σ).trans ?_
      nlinarith [abs_nonneg (σ' - σ)]
  have h2 := traj_lip_a hn a a' b h0 hσ
  have h3 := norm_sub_le_norm_sub_add_norm_sub (traj n (a', b) σ') (traj n (a', b) σ)
    (traj n (a, b) σ)
  have h4 := abs_nonneg (σ' - σ)
  have h5 := norm_nonneg (a' - a)
  have h6 : 0 < Real.exp (max 1 (cG 𝒩 1) * Tb 𝒩) := Real.exp_pos _
  nlinarith

end

theorem EF_est (𝒩 : CausticClass) : ∃ C εs : ℝ, 0 < C ∧ 0 < εs ∧ ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ k : ℝ, 1 ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n₁ k Gs₁ →
    IsScatGreen 𝒩.r₀ n₂ k Gs₂ → ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ → ∀ A₁ A₂ : ℝ,
    CjBound 1 (n₂ - n₁) A₁ → CjBound 2 (n₂ - n₁) A₂ → A₁ ≤ A₂ →
    k * δ + (Real.sqrt k)⁻¹ + A₂ ≤ εs → ∀ a b, St a b → ⟪a, b⟫ ≤ -1 →
    ‖Complex.exp (2 * EF 𝒩 n₁ n₂ k a b) - 1‖ ≤ C * (k * δ + (Real.sqrt k)⁻¹ + A₂) := by
  obtain ⟨C, εs, hC, hε, H⟩ := ray_est 𝒩
  refine ⟨C, εs, hC, hε, ?_⟩
  intro n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₁ A₂ c1 c2 hA hs a b hSt hab
  obtain ⟨X₁, Y₁, hL₁, hY₁⟩ := exists_lin h₁ a b
  obtain ⟨X₂, Y₂, hL₂, hY₂⟩ := exists_lin h₂ a b
  obtain ⟨t0, tT⟩ := TsF_mem hSt h₁ hab
  have h := H n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₁ A₂ c1 c2 hA hs a b hSt X₁ Y₁ X₂ Y₂
    hL₁ hL₂ hY₁ hY₂ (TsF 𝒩 n₁ a b) (TsF_spec hSt h₁ hab)
  rw [MF_eq h₁ hL₁ hY₁ t0 tT] at h
  exact h

theorem EF_X (𝒩 : CausticClass) : ∃ C εr : ℝ, 0 < C ∧ 0 < εr ∧ ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ k : ℝ, 1 ≤ k → ∀ A₁ A₂ : ℝ, CjBound 1 (n₂ - n₁) A₁ → CjBound 2 (n₂ - n₁) A₂ → A₁ ≤ A₂ →
    A₁ ≤ εr → ∀ a b, St a b → ⟪a, b⟫ ≤ -1 →
    |Xr n₁ (n₂ - n₁) a b| ≤ ‖EF 𝒩 n₁ n₂ k a b‖ / k + C * A₁ ^ 2 := by
  obtain ⟨C, εr, hC, hε, H⟩ := ray_X 𝒩
  refine ⟨C, εr, hC, hε, ?_⟩
  intro n₁ n₂ h₁ h₂ k hk A₁ A₂ c1 c2 hA hs a b hSt hab
  obtain ⟨X₁, Y₁, hL₁, hY₁⟩ := exists_lin h₁ a b
  obtain ⟨X₂, Y₂, hL₂, hY₂⟩ := exists_lin h₂ a b
  obtain ⟨t0, tT⟩ := TsF_mem hSt h₁ hab
  have h := H n₁ n₂ h₁ h₂ k hk A₁ A₂ c1 c2 hA hs a b hSt hab X₁ Y₁ X₂ Y₂
    hL₁ hL₂ hY₁ hY₂ (TsF 𝒩 n₁ a b) (TsF_spec hSt h₁ hab)
  rw [MF_eq h₁ hL₁ hY₁ t0 tT] at h
  exact h

set_option maxHeartbeats 800000 in
theorem EF_q0 (𝒩 : CausticClass) : ∃ εr : ℝ, 0 < εr ∧ ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ A₁ A₂ : ℝ, CjBound 1 (n₂ - n₁) A₁ → CjBound 2 (n₂ - n₁) A₂ → A₁ ≤ A₂ → A₁ ≤ εr →
    ∀ a b, St a b → ⟪a, b⟫ ≤ -1 →
    q0 (lamL 𝒩) (MF 𝒩 n₁ a b (TsF 𝒩 n₁ a b)) (traj n₂ (a, b) (TsF 𝒩 n₁ a b)).2 ≠ 0 := by
  have he := eL_ge 𝒩
  have heL0 : 0 < eL 𝒩 := by linarith
  have hc₂ : (0 : ℝ) < 1 / eL 𝒩 ^ 2 := by positivity
  have hc₂' : 1 / eL 𝒩 ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hE0 : (0 : ℝ) ≤ eL 𝒩 ^ 2 := by positivity
  have hll : eL 𝒩 ^ 2 + 1 ≤ lamL 𝒩 := (lamL_eq 𝒩).ge
  have hc8 : (0 : ℝ) < 1 / eL 𝒩 ^ 2 / 8 := by positivity
  obtain ⟨Cn, hCn, HN⟩ := near_data 𝒩
  refine ⟨1 / (8 * Cn), by positivity, ?_⟩
  intro n₁ n₂ h₁ h₂ A₁ A₂ c1 c2 hA hsm a b hSt hab
  obtain ⟨X₁, Y₁, hL₁, hY₁⟩ := exists_lin h₁ a b
  obtain ⟨X₂, Y₂, hL₂, hY₂⟩ := exists_lin h₂ a b
  obtain ⟨t0, tT⟩ := TsF_mem hSt h₁ hab
  obtain ⟨-, -, hnT, -⟩ := TsF_spec hSt h₁ hab
  obtain ⟨hzT, -, -⟩ := HN n₁ n₂ h₁ h₂ A₁ A₂ c1 c2 hA a b hSt X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂
    (TsF 𝒩 n₁ a b) t0 tT
  have hsm' : Cn * A₁ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hsm hCn.le
    have e : Cn * (1 / (8 * Cn)) = 1 / 8 := by field_simp
    linarith
  have hx2 : 𝒩.r₀ ≤ ‖(traj n₂ (a, b) (TsF 𝒩 n₁ a b)).1‖ := by
    have h3 := norm_sub_norm_le (traj n₁ (a, b) (TsF 𝒩 n₁ a b)).1
      (traj n₂ (a, b) (TsF 𝒩 n₁ a b)).1
    have h4 := (norm_fst_le (traj n₂ (a, b) (TsF 𝒩 n₁ a b) -
      traj n₁ (a, b) (TsF 𝒩 n₁ a b))).trans hzT
    rw [norm_sub_rev] at h3
    have h5 : ‖(traj n₂ (a, b) (TsF 𝒩 n₁ a b)).1 - (traj n₁ (a, b) (TsF 𝒩 n₁ a b)).1‖ ≤
        Cn * A₁ := h4
    rw [hnT] at h3
    linarith [𝒩.r₀_lt]
  have hp2 : ‖(traj n₂ (a, b) (TsF 𝒩 n₁ a b)).2‖ = 1 := by
    rw [hSt.energy h₂, h₂.nic.one _ hx2]
  obtain ⟨hsym, hM0, h0, -, -, -⟩ := M0_props hL₁ t0 tT
  have hq2 := q0_re_le (M0 := Mm X₁ Y₁ (TsF 𝒩 n₁ a b)) hc₂ hc₂' hsym hM0 hE0 hll h0 hp2
  have := q0_ne' hc8 hq2
  rw [MF_eq h₁ hL₁ hY₁ t0 tT] at this
  exact this

section

variable {𝒩 : CausticClass} {n₁ n₂ : E3 → ℝ}

lemma EF_free (h₁ : 𝒩.mem n₁) (h₂ : 𝒩.mem n₂) (k : ℝ) {a b : E3} (hSt : St a b)
    (hq : 9 / 4 - ⟪a, b⟫ ^ 2 > 𝒩.r₀ ^ 2) : EF 𝒩 n₁ n₂ k a b = 0 := by
  rw [EF, free_same h₁ h₂ hSt hq]
  exact Eph_self _ _ _ _ _

set_option maxHeartbeats 1000000 in
theorem EF_cont (h₁ : 𝒩.mem n₁) (h₂ : 𝒩.mem n₂) (k : ℝ) {e b : E3} (he : ‖e‖ = 1)
    (hb : ‖b‖ = 1) (heb : ⟪e, b⟫ = 0) {t₀ r₁ : ℝ} (ht₀ : 0 ≤ t₀) (hr₁ : r₁ ^ 2 ≤ 5 / 4)
    (hq : ∀ t ∈ Icc t₀ r₁, q0 (lamL 𝒩) (MF 𝒩 n₁ (apath e b t) b (TsF 𝒩 n₁ (apath e b t) b))
      (traj n₂ (apath e b t, b) (TsF 𝒩 n₁ (apath e b t) b)).2 ≠ 0) :
    ContinuousOn (fun t => EF 𝒩 n₁ n₂ k (apath e b t) b) (Icc t₀ r₁) := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have hM := M0_ge h₁
  have hI : ∀ t ∈ Icc t₀ r₁, St (apath e b t) b ∧ ⟪apath e b t, b⟫ ≤ -1 := fun t ht => by
    have h1 : t ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (ht₀.trans ht.1) ht.2 2
    obtain ⟨s1, -, s3⟩ := apath_St he hb heb (h1.trans hr₁)
    exact ⟨s1, s3⟩
  have hA : ContinuousOn (apath e b) (Icc t₀ r₁) := (apath_cont e b).continuousOn
  have hτ : ContinuousOn (fun t => TsF 𝒩 n₁ (apath e b t) b) (Icc t₀ r₁) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    obtain ⟨δa, hδa, Ha⟩ := TsF_cont h₁ (hI t ht).1 (hI t ht).2 (half_pos hε)
    obtain ⟨δ, hδ, Hδ⟩ := Metric.continuous_iff.1 (apath_cont e b) t δa hδa
    refine ⟨δ, hδ, fun t' ht' hd => ?_⟩
    have h2 := Hδ t' hd
    rw [dist_eq_norm] at h2
    have h3 := Ha (apath e b t') (hI t' ht').1 (hI t' ht').2 h2
    rw [Real.dist_eq]
    linarith
  have hu : ∀ {n : E3 → ℝ}, 𝒩.mem n → ContinuousOn
      (fun t => traj n (apath e b t, b) (TsF 𝒩 n₁ (apath e b t) b)) (Icc t₀ r₁) := fun {n} hn =>
    cont_of_lip hτ hA fun t ht t' ht' =>
      traj_lip2 hn (hI t' ht').1 (TsF_mem (hI t ht).1 h₁ (hI t ht).2).1
        (TsF_mem (hI t ht).1 h₁ (hI t ht).2).2
  have hs : ∀ {n : E3 → ℝ}, 𝒩.mem n → ContinuousOn
      (fun t => SS (traj n (apath e b t, b)) (TsF 𝒩 n₁ (apath e b t) b)) (Icc t₀ r₁) := fun {n} hn =>
    cont_of_lip (C := 𝒩.M 0 ^ 2 + 2 * 𝒩.M 0 * Real.exp (max 1 (cG 𝒩 1) * Tb 𝒩) * Tb 𝒩) hτ hA
      fun t ht t' ht' => by
        have h1 := SS_lip hn (hI t ht).1 (hI t' ht').1
          (σ' := TsF 𝒩 n₁ (apath e b t') b) (TsF_mem (hI t ht).1 h₁ (hI t ht).2).1
          (TsF_mem (hI t ht).1 h₁ (hI t ht).2).2
        rw [Real.norm_eq_abs]
        refine h1.trans ?_
        have hM0 : 0 ≤ 𝒩.M 0 := by linarith
        have p1 : 0 ≤ 𝒩.M 0 ^ 2 * ‖apath e b t' - apath e b t‖ := by positivity
        have p2 : 0 ≤ 2 * 𝒩.M 0 * Real.exp (max 1 (cG 𝒩 1) * Tb 𝒩) * Tb 𝒩 *
            |TsF 𝒩 n₁ (apath e b t') b - TsF 𝒩 n₁ (apath e b t) b| := by positivity
        linarith
  obtain ⟨CM, hCM, HM⟩ := MF_lip 𝒩
  have hMc : ContinuousOn
      (fun t => MF 𝒩 n₁ (apath e b t) b (TsF 𝒩 n₁ (apath e b t) b)) (Icc t₀ r₁) :=
    cont_of_lip hτ hA fun t ht t' ht' =>
      HM n₁ h₁ (apath e b t) (apath e b t') b (hI t ht).1 (hI t' ht').1 _ _
        (TsF_mem (hI t ht).1 h₁ (hI t ht).2).1 (TsF_mem (hI t ht).1 h₁ (hI t ht).2).2
        (TsF_mem (hI t' ht').1 h₁ (hI t' ht').2).1 (TsF_mem (hI t' ht').1 h₁ (hI t' ht').2).2
  have R := Eph_contOn k (lamL 𝒩) (hu h₁) (hu h₂) (hs h₁) (hs h₂) hMc hq
  refine R.congr fun t _ => ?_
  simp only [EF]

end

lemma path_start {a b : E3} (hSt : St a b) (hab : ⟪a, b⟫ ≤ -1) :
    ∃ (e : E3) (t₀ : ℝ), ‖e‖ = 1 ∧ ⟪e, b⟫ = 0 ∧ 0 ≤ t₀ ∧ t₀ ^ 2 = 9 / 4 - ⟪a, b⟫ ^ 2 ∧
      a = apath e b t₀ := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ⟪a, b⟫ := ⟨_, rfl⟩
  rw [← hq] at hab ⊢
  have hq2 : q ^ 2 ≤ 9 / 4 := by
    have := abs_real_inner_le_norm a b
    rw [hSt.a1, hSt.b1, ← hq] at this
    have h2 := abs_le.1 this
    nlinarith
  obtain ⟨t₀, ht₀d⟩ : ∃ t₀ : ℝ, t₀ = Real.sqrt (9 / 4 - q ^ 2) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t₀ := by rw [ht₀d]; exact Real.sqrt_nonneg _
  have ht2 : t₀ ^ 2 = 9 / 4 - q ^ 2 := by rw [ht₀d, Real.sq_sqrt (by linarith)]
  have hsq : Real.sqrt (9 / 4 - t₀ ^ 2) = -q := by
    rw [ht2, show (9:ℝ) / 4 - (9 / 4 - q ^ 2) = q ^ 2 by ring, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (by linarith)]
  obtain ⟨v, hv⟩ : ∃ v : E3, v = a - q • b := ⟨_, rfl⟩
  have hvb : ⟪v, b⟫ = 0 := by
    rw [hv, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hSt.b1, ← hq]; ring
  have hvn : ‖v‖ ^ 2 = 9 / 4 - q ^ 2 := by
    rw [hv, norm_sub_sq_real, real_inner_smul_right, norm_smul, hSt.a1, hSt.b1, ← hq,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hvt : ‖v‖ = t₀ := by rw [ht₀d, ← hvn, Real.sqrt_sq (norm_nonneg _)]
  by_cases h0 : t₀ = 0
  · obtain ⟨e, he, heb⟩ := exists_perp b
    refine ⟨e, t₀, he, heb, ht0, ht2, ?_⟩
    have hv0 : v = 0 := norm_eq_zero.1 (by rw [hvt, h0])
    rw [hv, sub_eq_zero] at hv0
    rw [apath, hsq, h0, zero_smul, zero_sub, neg_smul, neg_neg]
    exact hv0
  · have ht0' : 0 < t₀ := lt_of_le_of_ne ht0 (Ne.symm h0)
    refine ⟨t₀⁻¹ • v, t₀, ?_, ?_, ht0, ht2, ?_⟩
    · rw [norm_smul, hvt, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0'), inv_mul_cancel₀ h0]
    · rw [real_inner_smul_left, hvb, mul_zero]
    · rw [apath, hsq, smul_smul, mul_inv_cancel₀ h0, one_smul, neg_smul, sub_neg_eq_add, hv,
        sub_add_cancel]

set_option maxHeartbeats 1000000 in
/-- **(X1)** -/
theorem X1_St (𝒩 : CausticClass) : ∃ C εs : ℝ, 0 < C ∧ 0 < εs ∧ ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ k : ℝ, 1 ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n₁ k Gs₁ →
    IsScatGreen 𝒩.r₀ n₂ k Gs₂ → ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ → ∀ A₁ A₂ : ℝ,
    CjBound 1 (n₂ - n₁) A₁ → CjBound 2 (n₂ - n₁) A₂ → A₁ ≤ A₂ →
    k * δ + (Real.sqrt k)⁻¹ + A₂ ≤ εs → ∀ a b, St a b → ⟪a, b⟫ ≤ -1 →
    9 / 4 - ((1 + 𝒩.r₀) / 2) ^ 2 ≤ ⟪a, b⟫ ^ 2 →
    |Xr n₁ (n₂ - n₁) a b| ≤ C * (δ + k⁻¹ * ((Real.sqrt k)⁻¹ + A₂) + A₁ ^ 2) := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, H1⟩ := EF_est 𝒩
  obtain ⟨C₂, ε₂, hC₂, hε₂, H2⟩ := EF_X 𝒩
  obtain ⟨ε₃, hε₃, H3⟩ := EF_q0 𝒩
  refine ⟨C₁ + C₂, min (min ε₁ ε₂) (min ε₃ (1 / (8 * C₁))), by positivity,
    lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (by positivity)), ?_⟩
  intro n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₁ A₂ c1 c2 hA hs a b hSt hab hqa
  have hk0 : 0 < k := by linarith
  have hA1 : 0 ≤ A₁ := (norm_nonneg _).trans (c1 0 (Nat.zero_le _) 0)
  have hr0 : 0 < (Real.sqrt k)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hk0)
  have hkδ0 : 0 ≤ k * δ := mul_nonneg hk0.le hδ0
  obtain ⟨tot, htot⟩ : ∃ tot : ℝ, tot = k * δ + (Real.sqrt k)⁻¹ + A₂ := ⟨_, rfl⟩
  rw [← htot] at hs
  have hs1 : tot ≤ ε₁ := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs2 : tot ≤ ε₂ := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs3 : tot ≤ ε₃ := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs4 : tot ≤ 1 / (8 * C₁) := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hA1t : A₁ ≤ tot := by rw [htot]; linarith
  have hC8 : C₁ * tot ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hs4 hC₁.le
    have e : C₁ * (1 / (8 * C₁)) = 1 / 8 := by field_simp
    linarith
  obtain ⟨e, t₀, he, heb, ht0, ht2, hpath⟩ := path_start hSt hab
  subst hpath
  obtain ⟨r₁, hr₁d⟩ : ∃ r₁ : ℝ, r₁ = (1 + 𝒩.r₀) / 2 := ⟨_, rfl⟩
  rw [← hr₁d] at hqa
  have hr0' := 𝒩.r₀_pos
  have hr1' := 𝒩.r₀_lt
  have hr₁0 : 0 < r₁ := by rw [hr₁d]; linarith
  have hr₁1 : r₁ < 1 := by rw [hr₁d]; linarith
  have hr₁r : 𝒩.r₀ < r₁ := by rw [hr₁d]; linarith
  have hr₁5 : r₁ ^ 2 ≤ 5 / 4 := by nlinarith
  have ht01 : t₀ ≤ r₁ := by
    have h1 : t₀ ^ 2 ≤ r₁ ^ 2 := by linarith
    exact le_of_sq_le_sq h1 hr₁0.le
  have hb := hSt.b1
  have hI : ∀ t ∈ Icc t₀ r₁, St (apath e b t) b ∧ ⟪apath e b t, b⟫ ≤ -1 := fun t ht => by
    have h1 : t ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (ht0.trans ht.1) ht.2 2
    obtain ⟨s1, -, s3⟩ := apath_St he hb heb (h1.trans hr₁5)
    exact ⟨s1, s3⟩
  have hq : ∀ t ∈ Icc t₀ r₁,
      q0 (lamL 𝒩) (MF 𝒩 n₁ (apath e b t) b (TsF 𝒩 n₁ (apath e b t) b))
      (traj n₂ (apath e b t, b) (TsF 𝒩 n₁ (apath e b t) b)).2 ≠ 0 := fun t ht =>
    H3 n₁ n₂ h₁ h₂ A₁ A₂ c1 c2 hA (hA1t.trans hs3) (apath e b t) b (hI t ht).1 (hI t ht).2
  have hc := EF_cont h₁ h₂ k he hb heb ht0 hr₁5 hq
  have hc2 : ContinuousOn (fun t => 2 * EF 𝒩 n₁ n₂ k (apath e b t) b) (Icc t₀ r₁) :=
    ((continuousOn_const (c := (2 : ℂ))).mul hc).congr fun t _ => by
      simp only [Pi.mul_apply]
  have hend : (fun t => 2 * EF 𝒩 n₁ n₂ k (apath e b t) b) r₁ = 0 := by
    obtain ⟨s1, s2, -⟩ := apath_St he hb heb hr₁5
    have h3 : 9 / 4 - ⟪apath e b r₁, b⟫ ^ 2 > 𝒩.r₀ ^ 2 := by
      rw [s2, neg_sq, Real.sq_sqrt (by linarith)]
      nlinarith
    show 2 * EF 𝒩 n₁ n₂ k (apath e b r₁) b = 0
    rw [EF_free h₁ h₂ k s1 h3, mul_zero]
  have hbd : ∀ t ∈ Icc t₀ r₁,
      ‖Complex.exp ((fun t => 2 * EF 𝒩 n₁ n₂ k (apath e b t) b) t) - 1‖ ≤ 1 / 8 := fun t ht =>
    (H1 n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₁ A₂ c1 c2 hA (by rw [← htot]; exact hs1)
      (apath e b t) b (hI t ht).1 (hI t ht).2).trans (by rw [← htot]; exact hC8)
  have h2π := two_pi ht01 hc2 hend hbd
  have h5 := H1 n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₁ A₂ c1 c2 hA (by rw [← htot]; exact hs1)
    (apath e b t₀) b hSt hab
  rw [← htot] at h5
  have h6 : ‖(2 : ℂ) * EF 𝒩 n₁ n₂ k (apath e b t₀) b‖ ≤ 2 * (C₁ * tot) :=
    h2π.trans (mul_le_mul_of_nonneg_left h5 (by norm_num))
  have h7 : ‖EF 𝒩 n₁ n₂ k (apath e b t₀) b‖ ≤ C₁ * tot := by
    rw [norm_mul] at h6
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this] at h6
    linarith
  have h8 := H2 n₁ n₂ h₁ h₂ k hk A₁ A₂ c1 c2 hA (hA1t.trans hs2) (apath e b t₀) b hSt hab
  have h9 : ‖EF 𝒩 n₁ n₂ k (apath e b t₀) b‖ / k ≤ C₁ * tot / k :=
    div_le_div_of_nonneg_right h7 hk0.le
  have e10 : C₁ * tot / k = C₁ * (δ + k⁻¹ * ((Real.sqrt k)⁻¹ + A₂)) := by
    rw [htot]; field_simp; ring
  have hA2' : 0 ≤ A₂ := hA1.trans hA
  have h11 : 0 ≤ δ + k⁻¹ * ((Real.sqrt k)⁻¹ + A₂) := by positivity
  have h12 : 0 ≤ A₁ ^ 2 := by positivity
  have p1 := mul_nonneg hC₂.le h11
  have p2 := mul_nonneg hC₁.le h12
  rw [e10] at h9
  have e13 : (C₁ + C₂) * (δ + k⁻¹ * ((Real.sqrt k)⁻¹ + A₂) + A₁ ^ 2) =
      C₁ * (δ + k⁻¹ * ((Real.sqrt k)⁻¹ + A₂)) + C₂ * A₁ ^ 2 +
      (C₂ * (δ + k⁻¹ * ((Real.sqrt k)⁻¹ + A₂)) + C₁ * A₁ ^ 2) := by ring
  rw [e13]
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.EF_cont
#print axioms PaperVerify.IM3.X1_St
