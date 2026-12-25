import PaperVerify.IM3RayZ1

/-!
# The core of (a): `X_{n₁ⱼ}(vⱼ)(β) → 0` along a bad sequence

`ray_zero`: there is `ε₀ > 0` such that for `ε₁ ≤ ε₀`, for a bad sequence (`Bad`) and its uniform limit
`vⱼ → w`, `X_{n₁ⱼ}(vⱼ)(β) → 0` (`β ∈ 𝒫`). lem:phase and lem:exact are not used:
* for `φⱼ ≥ kⱼ^{−5/4}` we use `ptA` ((X1));
* for `φⱼ < kⱼ^{−5/4}` we use `ptB` ((X2) in a fixed direction), where the direction is a smooth approximation
  `g_m` of `w` and `s = kⱼ^{−5/4}`. In the class `ext 𝒩 c` the numbers `c_j = 1 + Σ_{m ≤ j} ‖g_m‖_{C^j}` depend only
  on `w` and not on `m`, so the constant `C_B` does not depend on the accuracy of the approximation (the finitely
  many orders `j < m` are handled by taking `s` small).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

set_option maxHeartbeats 3200000 in
theorem ray_zero (𝒩 : CausticClass) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε₁ Λ : ℝ} {n₁ n₂ : ℕ → E3 → ℝ}
    {k δ φ : ℕ → ℝ} {G₁ G₂ : ℕ → E3 → E3 → ℂ}, ε₁ ≤ ε₀ → Bad 𝒩 ε₁ Λ n₁ n₂ k δ φ G₁ G₂ →
    ∀ w : E3 → ℝ, Continuous w → (∀ x, 𝒩.r₀ ≤ ‖x‖ → w x = 0) →
    TendstoUniformly (vj n₁ n₂ φ) w atTop → ∀ β ∈ Pset 𝒩.r₀,
    Tendsto (fun j => Xr (n₁ j) (vj n₁ n₂ φ j) β.1 (wm β)) atTop (𝓝 0) := by
  obtain ⟨CA, εA, b₂, hCA, hεA, hb₂, HA⟩ := ptA 𝒩
  refine ⟨εA, hεA, ?_⟩
  intro ε₁ Λ n₁ n₂ k δ φ G₁ G₂ hε h w hwc hw0 hv β hβ
  have hΛ : 0 ≤ Λ := by
    have h1 : 0 ≤ Λ * φ 0 := (norm_nonneg _).trans (h.c1 0 0 (Nat.zero_le _) 0)
    have h2 := h.φ0 0
    by_contra hc
    push Not at hc
    nlinarith
  have hb1 := Pset_wm 𝒩.r₀_lt hβ
  -- smooth approximation
  choose gs hgs hgc hgsup hgw using fun m : ℕ =>
    smooth_approx hwc hw0 (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  have hgz : ∀ m x, 𝒩.r₀ ≤ ‖x‖ → gs m x = 0 := fun m x hx => by
    refine image_eq_zero_of_notMem_tsupport fun h' => ?_
    have := hgsup m h'
    rw [mem_ball_zero_iff] at this
    linarith
  obtain ⟨gm, hgm⟩ : ∃ gm : ℕ → E3 → ℝ, gm = fun m x => -gs m x := ⟨_, rfl⟩
  have hgmx : ∀ m x, gm m x = -gs m x := fun m x => by rw [hgm]
  have hgms : ∀ m, ContDiff ℝ ∞ (gm m) := fun m => by rw [hgm]; exact (hgs m).neg
  have hgmz : ∀ m x, 𝒩.r₀ ≤ ‖x‖ → gm m x = 0 := fun m x hx => by
    rw [hgmx, hgz m x hx, neg_zero]
  choose Cb hCb using fun m => cj_exists (hgms m) (hgmz m)
  have hCb0 : ∀ m j, 0 ≤ Cb m j := fun m j =>
    (norm_nonneg _).trans (hCb m j 0 (Nat.zero_le _) 0)
  obtain ⟨c, hcd⟩ : ∃ c : ℕ → ℝ, c = fun j => 1 + ∑ m ∈ Finset.range (j + 1), Cb m j :=
    ⟨_, rfl⟩
  have hcj : ∀ j, c j = 1 + ∑ m ∈ Finset.range (j + 1), Cb m j := fun j => by rw [hcd]
  have hc1 : ∀ j, 1 ≤ c j := fun j => by
    rw [hcj]
    have := Finset.sum_nonneg (s := Finset.range (j + 1)) (fun m _ => hCb0 m j)
    linarith
  have hcm : ∀ m j, m ≤ j → Cb m j ≤ c j := fun m j hmj => by
    rw [hcj]
    have := Finset.single_le_sum (f := fun m => Cb m j) (fun m _ => hCb0 m j)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hmj))
    linarith
  obtain ⟨CB, εB, hCB, hεB, HB⟩ := ptB 𝒩 c (fun j => by linarith [hc1 j])
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 8 / 𝒩.μ * 𝒩.M 0 := ⟨_, rfl⟩
  have hM0 : 0 < 𝒩.M 0 := ((h.m₁ 0).nic.pos 0).trans_le ((h.m₁ 0).nic.le 0)
  have hR0 : 0 < R := by rw [hR]; have := 𝒩.μ_pos; positivity
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (R + CB) * (6 / ((m : ℝ) + 1)) < ε' / 2 := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((R + CB) * 6 / (ε' / 2))
    refine ⟨m, ?_⟩
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : (R + CB) * 6 / (ε' / 2) < (m : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    have e : (R + CB) * (6 / ((m : ℝ) + 1)) = (R + CB) * 6 / ((m : ℝ) + 1) := by ring
    rw [e, div_lt_iff₀ hm1]
    linarith
  obtain ⟨io, hio⟩ : ∃ io : ℝ, io = 1 / ((m : ℝ) + 1) := ⟨_, rfl⟩
  have hio0 : 0 < io := by rw [hio]; positivity
  have hm' : (R + CB) * (6 * io) < ε' / 2 := by
    have e : 6 * io = 6 / ((m : ℝ) + 1) := by rw [hio]; ring
    rw [e]; exact hm
  have hgw' : ∀ x, |w x - gs m x| ≤ 5 * io := fun x => by rw [hio]; exact hgw m x
  obtain ⟨Sm, hSm⟩ : ∃ Sm : ℝ, Sm = ∑ j ∈ Finset.range m, Cb m j := ⟨_, rfl⟩
  have hSm0 : 0 ≤ Sm := by rw [hSm]; exact Finset.sum_nonneg fun j _ => hCb0 m j
  have hSmj : ∀ j, j < m → Cb m j ≤ Sm := fun j hj => by
    rw [hSm]
    exact Finset.single_le_sum (f := fun j => Cb m j) (fun j _ => hCb0 m j)
      (Finset.mem_range.2 hj)
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = Cb m 0 := ⟨_, rfl⟩
  obtain ⟨c1, hc1'⟩ : ∃ c1 : ℝ, c1 = Cb m 1 := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c2 : ℝ, c2 = Cb m 2 := ⟨_, rfl⟩
  have hc00 : 0 ≤ c0 := by rw [hc0]; exact hCb0 m 0
  have hc10 : 0 ≤ c1 := by rw [hc1']; exact hCb0 m 1
  have hc20 : 0 ≤ c2 := by rw [hc2]; exact hCb0 m 2
  -- `g_j = k_j^{−1/8} → 0`
  obtain ⟨gf, hgf⟩ : ∃ gf : ℕ → ℝ,
      gf = fun j => (Real.sqrt (Real.sqrt (Real.sqrt (k j))))⁻¹ := ⟨_, rfl⟩
  have hgfj : ∀ j, gf j = (Real.sqrt (Real.sqrt (Real.sqrt (k j))))⁻¹ := fun j => by rw [hgf]
  have tg : Tendsto gf atTop (𝓝 0) := by
    rw [hgf]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp h.kt)))
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ, F = fun j =>
      CA * (δ j / φ j + (gf j ^ 2 + Λ * gf j ^ 8 + b₂ * gf j ^ 5 + Λ ^ 2 * φ j)) +
      CB * (δ j / φ j + Λ ^ 2 * gf j ^ 2 + Λ ^ 2 * φ j + gf j ^ 10 * c0 ^ 2 + gf j ^ 2 * c1 ^ 2 +
        gf j ^ 2 + gf j ^ 8 * (c1 + c2)) := ⟨_, rfl⟩
  have hFj : ∀ j, F j =
      CA * (δ j / φ j + (gf j ^ 2 + Λ * gf j ^ 8 + b₂ * gf j ^ 5 + Λ ^ 2 * φ j)) +
      CB * (δ j / φ j + Λ ^ 2 * gf j ^ 2 + Λ ^ 2 * φ j + gf j ^ 10 * c0 ^ 2 + gf j ^ 2 * c1 ^ 2 +
        gf j ^ 2 + gf j ^ 8 * (c1 + c2)) := fun j => by rw [hF]
  have tF : Tendsto F atTop (𝓝 0) := by
    have t := ((h.δφ.add ((((tg.pow 2).add ((tg.pow 8).const_mul Λ)).add
      ((tg.pow 5).const_mul b₂)).add (h.φt.const_mul (Λ ^ 2)))).const_mul CA).add
      (((((((h.δφ.add ((tg.pow 2).const_mul (Λ ^ 2))).add (h.φt.const_mul (Λ ^ 2))).add
        ((tg.pow 10).mul_const (c0 ^ 2))).add ((tg.pow 2).mul_const (c1 ^ 2))).add
        (tg.pow 2)).add ((tg.pow 8).mul_const (c1 + c2))).const_mul CB)
    have e : CA * (0 + ((0 : ℝ) ^ 2 + Λ * 0 ^ 8 + b₂ * 0 ^ 5 + Λ ^ 2 * 0)) +
        CB * (0 + Λ ^ 2 * 0 ^ 2 + Λ ^ 2 * 0 + 0 ^ 10 * c0 ^ 2 + 0 ^ 2 * c1 ^ 2 + 0 ^ 2 +
          0 ^ 8 * (c1 + c2)) = 0 := by ring
    rw [e] at t
    rw [hF]
    exact t
  have tφ : Tendsto (fun j => Λ * φ j + b₂ * φ j ^ ((3 : ℝ) / 4)) atTop (𝓝 0) := by
    have t := (h.φt.const_mul Λ).add ((h.φt.rpow_const (p := (3 : ℝ) / 4)
      (Or.inr (by norm_num))).const_mul b₂)
    rw [Real.zero_rpow (by norm_num), mul_zero, mul_zero, add_zero] at t
    exact t
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = min (min εA 1) (min (εB / (2 * c1 + c2 + 2)) (1 / (Sm + 1))) :=
    ⟨_, rfl⟩
  have hγ0 : 0 < γ := by
    rw [hγ]
    exact lt_min (lt_min hεA one_pos) (lt_min (by positivity) (by positivity))
  have E1 := h.kt.eventually_ge_atTop 1
  have E2 := tg.eventually (eventually_le_nhds hγ0)
  have E3 := tφ.eventually (eventually_le_nhds hεA)
  have E4 := Metric.tendstoUniformly_iff.1 hv io hio0
  have E5 := (tendsto_order.1 tF).2 _ (half_pos hε')
  obtain ⟨N, hN⟩ := eventually_atTop.1 (E1.and (E2.and (E3.and (E4.and E5))))
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨hk1, hgγ, hφs, hvw, hFs⟩ := hN j hj
  rw [Real.dist_eq, sub_zero]
  rw [hFj] at hFs
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = gf j := ⟨_, rfl⟩
  rw [← hg] at hgγ hFs
  have hgk : g = (Real.sqrt (Real.sqrt (Real.sqrt (k j))))⁻¹ := by rw [hg, hgfj]
  obtain ⟨kj, hkj⟩ : ∃ kj : ℝ, kj = k j := ⟨_, rfl⟩
  obtain ⟨φj, hφj⟩ : ∃ φj : ℝ, φj = φ j := ⟨_, rfl⟩
  obtain ⟨δj, hδj⟩ : ∃ δj : ℝ, δj = δ j := ⟨_, rfl⟩
  rw [← hkj] at hk1 hgk
  rw [← hφj] at hφs hFs
  rw [← hδj] at hFs
  have hφ0 : 0 < φj := by rw [hφj]; exact h.φ0 j
  have hδ0 : 0 ≤ δj := by rw [hδj]; exact h.δ0 j
  have hk0 : 0 < kj := by linarith
  have hsk1 : 1 ≤ Real.sqrt kj := by rw [Real.one_le_sqrt]; exact hk1
  have hssk1 : 1 ≤ Real.sqrt (Real.sqrt kj) := by rw [Real.one_le_sqrt]; exact hsk1
  have hm1 : 1 ≤ Real.sqrt (Real.sqrt (Real.sqrt kj)) := by rw [Real.one_le_sqrt]; exact hssk1
  have hg0 : 0 < g := by rw [hgk]; positivity
  have hg1 : g ≤ 1 := by rw [hgk]; exact inv_le_one_of_one_le₀ hm1
  have hg2 : g ^ 2 = (Real.sqrt (Real.sqrt kj))⁻¹ := by
    rw [hgk, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hg4 : g ^ 4 = (Real.sqrt kj)⁻¹ := by
    have : g ^ 4 = (g ^ 2) ^ 2 := by ring
    rw [this, hg2, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hg8 : g ^ 8 = kj⁻¹ := by
    have : g ^ 8 = (g ^ 4) ^ 2 := by ring
    rw [this, hg4, inv_pow, Real.sq_sqrt hk0.le]
  have hkg : kj * g ^ 8 = 1 := by rw [hg8]; exact mul_inv_cancel₀ hk0.ne'
  have hpw : ∀ i l : ℕ, i ≤ l → g ^ l ≤ g ^ i := fun i l hil =>
    pow_le_pow_of_le_one hg0.le hg1 hil
  have hgA : g ≤ εA := hgγ.trans (by rw [hγ]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hgB : g ≤ εB / (2 * c1 + c2 + 2) := hgγ.trans (by
    rw [hγ]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hgS : g ≤ 1 / (Sm + 1) := hgγ.trans (by
    rw [hγ]; exact (min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨dq, hdq⟩ : ∃ dq : ℝ, dq = δj / φj := ⟨_, rfl⟩
  have hdq0 : 0 ≤ dq := by rw [hdq]; exact div_nonneg hδ0 hφ0.le
  rw [← hdq] at hFs
  obtain ⟨Xv, hXv⟩ : ∃ Xv : ℝ, Xv = Xr (n₁ j) (vj n₁ n₂ φ j) β.1 (wm β) := ⟨_, rfl⟩
  rw [← hXv]
  have hFA : 0 ≤ CA * (dq + (g ^ 2 + Λ * g ^ 8 + b₂ * g ^ 5 + Λ ^ 2 * φj)) := by positivity
  have hFB : 0 ≤ CB * (dq + Λ ^ 2 * g ^ 2 + Λ ^ 2 * φj + g ^ 10 * c0 ^ 2 + g ^ 2 * c1 ^ 2 +
      g ^ 2 + g ^ 8 * (c1 + c2)) := by positivity
  by_cases hcase : g ^ 10 ≤ φj
  · -- (X1)
    have hA := HA (n₁ j) (n₂ j) (h.m₁ j) (h.m₂ j) kj hk1 (G₁ j) (G₂ j)
      (by rw [hkj]; exact h.g₁ j) (by rw [hkj]; exact h.g₂ j) δj hδ0 (by rw [hδj]; exact h.bd j)
      Λ φj (by rw [hφj]; exact h.φeq j) hφ0 (by rw [hφj]; exact h.c1 j) g hgk
      (by rw [hkj, hδj]; exact (h.thr j).trans hε) hgA hφs hcase β hβ
    have e : Xr (n₁ j) (n₁ j - n₂ j) β.1 (wm β) = φj * Xv := by
      rw [h.fv j, hXv, hφj]; exact Xr_smul _ _ _ _
    rw [e, abs_mul, abs_of_pos hφ0] at hA
    have e2 : CA * (δj + φj * (g ^ 2 + Λ * g ^ 8 + b₂ * g ^ 5 + Λ ^ 2 * φj)) =
        φj * (CA * (dq + (g ^ 2 + Λ * g ^ 8 + b₂ * g ^ 5 + Λ ^ 2 * φj))) := by
      rw [hdq]; field_simp
    rw [e2] at hA
    have hX := le_of_mul_le_mul_left hA hφ0
    linarith
  · -- (X2) in a fixed direction
    push Not at hcase
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = g ^ 10 := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; positivity
    have hsg : s ≤ g := by rw [hs]; simpa using hpw 1 10 (by norm_num)
    have hs1 : s ≤ 1 := hsg.trans hg1
    have hks : kj * s = g ^ 2 := by
      have : kj * g ^ 10 = (kj * g ^ 8) * g ^ 2 := by ring
      rw [hs, this, hkg, one_mul]
    have hkφ : kj * φj ≤ g ^ 2 := by
      rw [← hks]; exact mul_le_mul_of_nonneg_left (by rw [hs]; exact hcase.le) hk0.le
    have hgSm : s * Sm ≤ 1 := by
      have h1 : g * (Sm + 1) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hgS; exact hgS
      have h2 := mul_le_mul_of_nonneg_right hsg hSm0
      nlinarith
    have hsc : ∀ l, s * Cb m l ≤ c l := fun l => by
      by_cases hl : m ≤ l
      · have := mul_le_mul_of_nonneg_right hs1 (hCb0 m l)
        linarith [hcm m l hl]
      · push Not at hl
        have h1 := mul_le_mul_of_nonneg_left (hSmj l hl) hs0.le
        linarith [hc1 l]
    have hA0 : ∀ x, |n₂ j x - n₁ j x| ≤ Λ * φj := fun x => by
      rw [abs_sub_comm, hφj]; exact (h.c1 j).abs_le x
    have hvx : ∀ x, |vj n₁ n₂ φ j x - w x| ≤ io := fun x => by
      have := (hvw x).le
      rwa [Real.dist_eq, abs_sub_comm] at this
    have hdiff : ∀ x, |vj n₁ n₂ φ j x - gs m x| ≤ 6 * io := fun x => by
      have e : vj n₁ n₂ φ j x - gs m x = (vj n₁ n₂ φ j x - w x) + (w x - gs m x) := by ring
      rw [e]
      have := abs_add_le (vj n₁ n₂ φ j x - w x) (w x - gs m x)
      linarith [hvx x, hgw' x]
    have hη : ∀ x, |gm m x - (n₂ j x - n₁ j x) / φj| ≤ 6 * io := fun x => by
      have e : gm m x - (n₂ j x - n₁ j x) / φj = vj n₁ n₂ φ j x - gs m x := by
        rw [hgmx, vj, hφj]
        simp only [Pi.sub_apply]
        field_simp
        ring
      rw [e]; exact hdiff x
    have hsmB : s * (Cb m 1 + Cb m 2) + (Real.sqrt kj)⁻¹ + kj * (s * Cb m 1) ≤ εB := by
      rw [← hc1', ← hc2, ← hg4]
      have e : kj * (s * c1) = g ^ 2 * c1 := by rw [← hks]; ring
      rw [e]
      have h1 : s * (c1 + c2) ≤ g * (c1 + c2) := mul_le_mul_of_nonneg_right hsg (by positivity)
      have h2 : g ^ 4 ≤ g := by simpa using hpw 1 4 (by norm_num)
      have h3 : g ^ 2 * c1 ≤ g * c1 :=
        mul_le_mul_of_nonneg_right (by simpa using hpw 1 2 (by norm_num)) hc10
      have h4 : g * (2 * c1 + c2 + 2) ≤ εB := by
        rw [le_div_iff₀ (by positivity)] at hgB; exact hgB
      nlinarith
    have hB := HB (n₁ j) (n₂ j) (h.m₁ j) (h.m₂ j) (gm m) (hgms m) (hgmz m) (Cb m) (hCb m) s hs0
      hsc kj hk1 (G₁ j) (G₂ j) (by rw [hkj]; exact h.g₁ j) (by rw [hkj]; exact h.g₂ j) δj hδ0
      (by rw [hδj]; exact h.bd j) φj hφ0 (Λ * φj) hA0 (6 * io) hη hsmB β hβ
    rw [← hc0, ← hc1', ← hc2, ← hg8, ← hg4] at hB
    obtain ⟨TB, hTB⟩ : ∃ TB : ℝ, TB = dq + Λ ^ 2 * g ^ 2 + Λ ^ 2 * φj + g ^ 10 * c0 ^ 2 +
        g ^ 2 * c1 ^ 2 + g ^ 2 + g ^ 8 * (c1 + c2) := ⟨_, rfl⟩
    rw [← hTB] at hFs hFB
    have e12 : g ^ 8 * g ^ 4 = s * g ^ 2 := by rw [hs]; ring
    have hin : s / φj * (δj + kj * (Λ * φj) ^ 2 + (Λ * φj) ^ 2) + s * (6 * io) + s ^ 2 * c0 ^ 2 +
        kj * (s * c1) ^ 2 + g ^ 8 * (g ^ 4 + s * (c1 + c2)) ≤ s * (6 * io + TB) := by
      have e0 : g ^ 8 * (g ^ 4 + s * (c1 + c2)) = g ^ 8 * g ^ 4 + s * (g ^ 8 * (c1 + c2)) := by
        ring
      rw [e0, e12]
      have e : s / φj * (δj + kj * (Λ * φj) ^ 2 + (Λ * φj) ^ 2) + s * (6 * io) + s ^ 2 * c0 ^ 2 +
          kj * (s * c1) ^ 2 + (s * g ^ 2 + s * (g ^ 8 * (c1 + c2))) =
          s * (dq + kj * φj * Λ ^ 2 + Λ ^ 2 * φj + 6 * io + s * c0 ^ 2 + kj * s * c1 ^ 2 +
            g ^ 2 + g ^ 8 * (c1 + c2)) := by
        rw [hdq]; field_simp; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hs0.le
      have h1 : kj * φj * Λ ^ 2 ≤ g ^ 2 * Λ ^ 2 := mul_le_mul_of_nonneg_right hkφ (sq_nonneg Λ)
      have h2 : kj * s * c1 ^ 2 = g ^ 2 * c1 ^ 2 := by rw [hks]
      have h3 : s * c0 ^ 2 = g ^ 10 * c0 ^ 2 := by rw [hs]
      rw [hTB]
      linarith
    have h8 := hB.trans (mul_le_mul_of_nonneg_left hin hCB.le)
    have h9 : s * |Xr (n₁ j) (gm m) β.1 (wm β)| ≤ s * (CB * (6 * io + TB)) := by
      have : CB * (s * (6 * io + TB)) = s * (CB * (6 * io + TB)) := by ring
      linarith
    have h10 := le_of_mul_le_mul_left h9 hs0
    -- `v_j = (v_j − g_m) + g_m`
    have cvj := h.vcont j
    have cgs : Continuous (gs m) := (hgs m).continuous
    have hz : ∀ x, 𝒩.r₀ ≤ ‖x‖ → vj n₁ n₂ φ j x - gs m x = 0 := fun x hx => by
      rw [h.vzero j x hx, hgz m x hx, sub_zero]
    have cd : Continuous fun x => vj n₁ n₂ φ j x - gs m x := cvj.sub cgs
    have hadd := Xr_add (h.m₁ j).nic 𝒩.μ_pos 𝒩.r₀_lt cd hz cgs (hgz m) hβ.1 hb1
    have hsplit : Xv = Xr (n₁ j) (fun x => vj n₁ n₂ φ j x - gs m x) β.1 (wm β) +
        Xr (n₁ j) (gs m) β.1 (wm β) := by
      rw [hXv, ← hadd]
      exact congrArg (fun f => Xr (n₁ j) f β.1 (wm β)) (funext fun x => by ring)
    have hfirst : |Xr (n₁ j) (fun x => vj n₁ n₂ φ j x - gs m x) β.1 (wm β)| ≤ R * (6 * io) := by
      rw [hR]
      exact Xr_le (h.m₁ j).nic 𝒩.μ_pos 𝒩.r₀_lt hz hdiff hβ.1 hb1
    have hsecond : |Xr (n₁ j) (gs m) β.1 (wm β)| = |Xr (n₁ j) (gm m) β.1 (wm β)| := by
      have e : gm m = fun x => (-1) * gs m x := funext fun x => by rw [hgmx]; ring
      rw [e, Xr_smul, neg_one_mul, abs_neg]
    have habs : |Xv| ≤ R * (6 * io) + CB * (6 * io + TB) := by
      rw [hsplit]
      have := abs_add_le (Xr (n₁ j) (fun x => vj n₁ n₂ φ j x - gs m x) β.1 (wm β))
        (Xr (n₁ j) (gs m) β.1 (wm β))
      rw [hsecond] at this
      linarith
    have e13 : R * (6 * io) + CB * (6 * io + TB) = (R + CB) * (6 * io) + CB * TB := by ring
    rw [e13] at habs
    linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.ray_zero
