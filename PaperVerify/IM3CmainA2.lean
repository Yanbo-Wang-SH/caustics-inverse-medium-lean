import PaperVerify.IM3RayZ2

/-!
# Theorem 2.2 (a) without lem:phase and lem:exact

`cmainA_new`: there is `ε₀ > 0` such that for `ε₁ ≤ ε₀` part (a) follows from (eq:small) and the
injectivity result of [UV].
The proof is the compactness argument of `IM3CmainA.cmainA_of`, except that the step
"`X_m w = 0` on `𝒫`" uses `ray_zero`. The two cases `kφ ≥ c` and `kφ → 0` are no longer separated,
and `XrayP`, `ExactA`, `ExactB` are not needed.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PaperVerify.IM3

set_option maxHeartbeats 1600000 in
theorem cmainA_new (𝒩 : CausticClass) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε₁ : ℝ, ε₁ ≤ ε₀ → Small 𝒩 ε₁ →
    UVInj 𝒩 → CmainA 𝒩 ε₁ := by
  obtain ⟨ε₀, hε₀, HZ⟩ := ray_zero 𝒩
  refine ⟨ε₀, hε₀, fun ε₁ hε hS hU => ?_⟩
  intro Λ hΛ
  by_contra hcon
  push Not at hcon
  choose n₁ n₂ m₁ m₂ k hk G₁ G₂ g₁ g₂ δ δ0 bd thr c1 hlt using fun j : ℕ => hcon (j : ℝ) (j : ℝ)
  have hμ := 𝒩.μ_pos
  set φ : ℕ → ℝ := fun j => L2Omega (n₁ j - n₂ j) with hφ
  have hφ0 : ∀ j, 0 < φ j := fun j =>
    (mul_nonneg (Nat.cast_nonneg j) (δ0 j)).trans_lt (hlt j)
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_natCast_atTop_atTop
  have hφt : Tendsto φ atTop (𝓝 0) := by
    obtain ⟨κ, k₀, hκ, H⟩ := hS
    refine squeeze_zero' (Eventually.of_forall fun j => (hφ0 j).le) ?_ (hκ.comp hkt)
    filter_upwards [hkt.eventually_ge_atTop k₀] with j hj
    exact H _ _ (m₁ j) (m₂ j) _ hj _ _ (g₁ j) (g₂ j) _ (δ0 j) (bd j) (thr j)
  have hδφ : Tendsto (fun j => δ j / φ j) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun j => div_nonneg (δ0 j) (hφ0 j).le) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [div_le_div_iff₀ (hφ0 j) hj']
    have : (j : ℝ) * δ j < φ j := hlt j
    linarith
  have B0 : Bad 𝒩 ε₁ Λ n₁ n₂ k δ φ G₁ G₂ :=
    ⟨m₁, m₂, g₁, g₂, δ0, bd, thr, fun j => rfl, hφ0, c1, hkt, hφt, hδφ⟩
  -- pass to a subsequence
  obtain ⟨m, ψ₁, hm, hψ₁, hU₁⟩ := class_compact 𝒩 B0.m₁
  have B1 := B0.comp hψ₁
  obtain ⟨m', ψ₂, hm', hψ₂, hU₂⟩ := class_compact 𝒩 B1.m₂
  have B2 := B1.comp hψ₂
  obtain ⟨w, ψ₃, hwc, hw0, hψ₃, hvw⟩ := lip_compact 𝒩.r₀_lt B2.vabs B2.vlip B2.vcont B2.vzero
  have B3 := B2.comp hψ₃
  set N₁ := ((n₁ ∘ ψ₁) ∘ ψ₂) ∘ ψ₃ with hN₁
  set N₂ := ((n₂ ∘ ψ₁) ∘ ψ₂) ∘ ψ₃ with hN₂
  set Φ := ((φ ∘ ψ₁) ∘ ψ₂) ∘ ψ₃ with hΦ
  set K := ((k ∘ ψ₁) ∘ ψ₂) ∘ ψ₃ with hK
  have sub : ∀ {F : ℕ → E3 → ℝ} {f : E3 → ℝ} {ψ : ℕ → ℕ}, StrictMono ψ →
      (∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (F j)) (iteratedFDeriv ℝ l f) atTop) →
      ∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (F (ψ j))) (iteratedFDeriv ℝ l f) atTop :=
    fun hψ h l u hu => hψ.tendsto_atTop.eventually (h l u hu)
  have F₁ : ∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (N₁ j)) (iteratedFDeriv ℝ l m) atTop :=
    sub (ψ := ψ₂ ∘ ψ₃) (F := fun j => n₁ (ψ₁ j)) (hψ₂.comp hψ₃) hU₁
  have F₂ : ∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (N₂ j)) (iteratedFDeriv ℝ l m') atTop :=
    sub (ψ := ψ₃) (F := fun j => (n₂ ∘ ψ₁) (ψ₂ j)) hψ₃ hU₂
  have hv : TendstoUniformly (vj N₁ N₂ Φ) w atTop := hvw
  -- the two limits agree
  have hmm : m = m' := by
    funext x
    have ev : ∀ {F : ℕ → E3 → ℝ} {f : E3 → ℝ},
        (∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (F j)) (iteratedFDeriv ℝ l f) atTop) →
        Tendsto (fun j => F j x) atTop (𝓝 (f x)) := fun h => by
      have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E3) ℝ 0).continuous.tendsto _).comp
        ((h 0).tendsto_at x)
      simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this
    have h1 := (ev F₁).sub (ev F₂)
    have h2 : Tendsto (fun j => N₁ j x - N₂ j x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => (B3.c1 j).abs_le x) ?_
      simpa using B3.φt.const_mul Λ
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
  subst hmm
  have T₁ := GF_tendsto B3.m₁ hm F₁
  have T₂ := GF_tendsto B3.m₂ hm F₂
  -- `X_m w = 0` on `𝒫`
  have hP : ∀ β ∈ Pset 𝒩.r₀, Xr m w β.1 (wm β) = 0 := by
    intro β hβ
    have hb := Pset_wm 𝒩.r₀_lt hβ
    have h1 := HZ hε B3 w hwc hw0 hv β hβ
    have h2 := Xr_tendsto hμ 𝒩.r₀_lt (fun j => (B3.m₁ j).nic) hm.nic T₁ hv B3.vcont hwc B3.vzero
      hw0 B3.vabs hβ.1 hb
    exact tendsto_nhds_unique h2 h1
  -- injectivity
  have hw : w = 0 := hU m hm w hwc hw0 fun a b ha hb => by
    rcases Xr_eq_P hm.nic hμ 𝒩.r₀_pos.le 𝒩.r₀_lt hw0 ha hb with h | ⟨β, hβ, h⟩
    · exact h
    · rw [h]; exact hP β hβ
  -- contradiction with `‖v_j‖_{L²} = 1`
  set V := Real.sqrt (volume.real (ball (0 : E3) 1)) with hV
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformly_iff.1 hv (1 / (2 * (V + 1))) (by positivity)).exists
  have hs := diff_Sm (B3.m₁ j) (B3.m₂ j)
  have h1 : ∀ x, |(N₁ j - N₂ j) x| ≤ 1 / (2 * (V + 1)) * Φ j := fun x => by
    have h2 := (hj x).le
    rw [hw, Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, vj, abs_mul,
      abs_of_pos (inv_pos.2 (B3.φ0 j)), inv_mul_le_iff₀ (B3.φ0 j)] at h2
    linarith
  have h3 := nL_le_of_bound 𝒩.r₀_lt hs h1
  rw [← nL_eq_L2Omega 𝒩.r₀_lt hs, ← B3.φeq j] at h3
  have h4 : 1 / (2 * (V + 1)) * V ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h5 : Φ j ≤ 1 / 2 * Φ j := by
    calc Φ j ≤ 1 / (2 * (V + 1)) * Φ j * V := h3
      _ = 1 / (2 * (V + 1)) * V * Φ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (B3.φ0 j).le
  linarith [B3.φ0 j]

end PaperVerify.IM3

#print axioms PaperVerify.IM3.cmainA_new
