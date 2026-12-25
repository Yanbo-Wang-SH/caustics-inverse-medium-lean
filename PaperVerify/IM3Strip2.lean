import PaperVerify.IM3Strip1

/-!
# Reduction of prop:strip (Appendix C), part 2: layer stripping (Step 3) and assembly

* `peel_step`: from a `C^{s+3}` bound of `h` on `|x| ≥ ρ`, a cutoff `φ` (equal to 1 on `|x| ≤ ρ`, supported in
  `|x| < ρ + δ/2`) and the layer estimate give a `C^s` bound of `h` on `|x| ≥ ρ − δ/2`.
* `strip_of`: if for every `n₀` there is `rb` such that `LayerEst` and `CenterEst` hold, then `Strip 𝒩`.
  Each layer uses three derivatives of `X_n h`, so `N_* = 3J`, where `J` is the number of layers.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

set_option maxHeartbeats 1600000 in
lemma peel_step (𝒩 : CausticClass) {n₀ : E3 → ℝ} {rb δ ε : ℝ} {N : ℕ} (hδ : 0 < δ)
    (hrb : 0 < rb) (hrb' : rb ≤ 𝒩.r₀)
    (HL : ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n →
      CjBound N (n - n₀) ε → ∀ ρ : ℝ, rb ≤ ρ → ρ ≤ 𝒩.r₀ → ∀ u : E3 → ℝ, ContDiff ℝ ∞ u →
      (∀ x, ρ ≤ ‖x‖ → u x = 0) → ∀ A : ℝ,
      (∀ i ≤ s + 3, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 → ‖iteratedFDeriv ℝ i (Xt n u) q‖ ≤ A) →
      ∀ i ≤ s, ∀ x, ρ - δ ≤ ‖x‖ → ‖iteratedFDeriv ℝ i u x‖ ≤ C * A)
    {ρj : ℝ} (hρ1 : rb ≤ ρj) (hρ2 : ρj ≤ 𝒩.r₀) (s : ℕ) {C₂ : ℝ} (hC₂ : 0 ≤ C₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → CjBound N (n - n₀) ε → ∀ h : E3 → ℝ, ContDiff ℝ ∞ h →
      (∀ x, 𝒩.r₀ ≤ ‖x‖ → h x = 0) → ∀ A : ℝ, 0 ≤ A →
      (∀ i ≤ s + 3, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 → ‖iteratedFDeriv ℝ i (Xt n h) q‖ ≤ A) →
      (∀ i ≤ s + 3, ∀ x, ρj ≤ ‖x‖ → ‖iteratedFDeriv ℝ i h x‖ ≤ C₂ * A) →
      ∀ i ≤ s, ∀ x, ρj - δ / 2 ≤ ‖x‖ → ‖iteratedFDeriv ℝ i h x‖ ≤ C * A := by
  obtain ⟨C₃, hC₃, HL3⟩ := HL s
  obtain ⟨K, hK0, HK⟩ := Gx_bound 𝒩 (s + 3)
  have hρ0 : 0 < ρj := lt_of_lt_of_le hrb hρ1
  obtain ⟨φ, hφd⟩ : ∃ φ : ContDiffBump (0 : E3), φ = ⟨ρj, ρj + δ / 2, hρ0, by linarith⟩ :=
    ⟨_, rfl⟩
  have hφin : φ.rIn = ρj := by rw [hφd]
  have hφout : φ.rOut = ρj + δ / 2 := by rw [hφd]
  have hφs : ContDiff ℝ ∞ (φ : E3 → ℝ) := φ.contDiff
  obtain ⟨Bφ, hB0, hBφ⟩ := cs_bound hφs φ.hasCompactSupport (s + 3)
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = C₂ * (1 + 2 ^ (s + 3) * Bφ) := ⟨_, rfl⟩
  have hCw0 : 0 ≤ Cw := by rw [hCw]; positivity
  refine ⟨C₂ + C₃ * (1 + K * Cw), by positivity, ?_⟩
  intro n hn hnn h hs h0 A hA0 hX hH i hi x hx
  obtain ⟨u, hud⟩ : ∃ u : E3 → ℝ, u = fun x => φ x • h x := ⟨_, rfl⟩
  have hux : ∀ x, u x = φ x • h x := fun x => by rw [hud]
  have hus : ContDiff ℝ ∞ u := by rw [hud]; exact hφs.smul hs
  obtain ⟨w, hwd⟩ : ∃ w : E3 → ℝ, w = h - u := ⟨_, rfl⟩
  have hwx : ∀ x, w x = h x - u x := fun x => by rw [hwd]; rfl
  have hws : ContDiff ℝ ∞ w := by rw [hwd]; exact hs.sub hus
  have cd : ∀ {f : E3 → ℝ} (_ : ContDiff ℝ ∞ f) (i : ℕ) (x : E3), ContDiffAt ℝ i f x :=
    fun hf i x => (hf.of_le (by exact_mod_cast le_top)).contDiffAt
  have hφ1 : ∀ y : E3, ‖y‖ ≤ ρj → φ y = 1 := fun y hy =>
    φ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, hφin]; exact hy)
  have hφ0 : ∀ y : E3, ρj + δ / 2 ≤ ‖y‖ → φ y = 0 := fun y hy =>
    φ.zero_of_le_dist (by rw [dist_zero_right, hφout]; exact hy)
  have u0r : ∀ x, 𝒩.r₀ ≤ ‖x‖ → u x = 0 := fun x hx => by rw [hux, h0 x hx, smul_zero]
  have w0r : ∀ x, 𝒩.r₀ ≤ ‖x‖ → w x = 0 := fun x hx => by rw [hwx, h0 x hx, u0r x hx, sub_zero]
  have u0 : ∀ x, min 𝒩.r₀ (ρj + δ / 2) ≤ ‖x‖ → u x = 0 := fun x hx => by
    rcases min_le_iff.1 hx with h1 | h1
    · exact u0r x h1
    · rw [hux, hφ0 x h1, zero_smul]
  -- inside: `w = 0`, `u = h`
  have hin : ∀ x : E3, ‖x‖ < ρj → ∀ᶠ y in 𝓝 x, u y = h y := fun x hx => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    rw [hux, hφ1 y (le_of_lt hy), one_smul]
  have hu_out : ∀ i ≤ s + 3, ∀ x, ρj ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ i u x‖ ≤ 2 ^ (s + 3) * (Bφ * (C₂ * A)) := fun i hi x hx => by
    rw [hud]
    exact iter_smul hφs hs (fun l hl => hBφ l hl x) (fun l hl => hH l hl x hx) hi
  have hw_bd : CjBound (s + 3) w (Cw * A) := fun i hi x => by
    by_cases hx : ρj ≤ ‖x‖
    · rw [hwd, iteratedFDeriv_sub_apply (cd hs i x) (cd hus i x)]
      refine (norm_sub_le _ _).trans ?_
      have e : Cw * A = C₂ * A + 2 ^ (s + 3) * (Bφ * (C₂ * A)) := by rw [hCw]; ring
      rw [e]
      exact add_le_add (hH i hi x hx) (hu_out i hi x hx)
    · push Not at hx
      rw [iter_zero_of_eventually hws ((hin x hx).mono fun y hy => by rw [hwx, hy, sub_self]) i,
        norm_zero]
      positivity
  obtain ⟨gsw, gbw⟩ := HK n hn w hws w0r
  have hGw := gbw _ hw_bd
  have gsu := (HK n hn u hus u0r).1
  have gsh := (HK n hn h hs h0).1
  have hGeq : Gx n u = Gx n h - Gx n w := by
    funext q
    have h1 := Gx_add hn hus.continuous u0r hws.continuous w0r q
    have e : (fun x => u x + w x) = h := funext fun x => by rw [hwx]; ring
    rw [e] at h1
    show Gx n u q = Gx n h q - Gx n w q
    linarith
  have hXu : ∀ i ≤ s + 3, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 →
      ‖iteratedFDeriv ℝ i (Xt n u) q‖ ≤ (1 + K * Cw) * A := fun i hi q hq1 hq2 => by
    rw [Xt_Gx_iter n u i hq1 hq2, hGeq,
      iteratedFDeriv_sub_apply ((gsh.of_le (by exact_mod_cast le_top)).contDiffAt)
        ((gsw.of_le (by exact_mod_cast le_top)).contDiffAt)]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hX i hi q hq1 hq2
    rw [Xt_Gx_iter n h i hq1 hq2] at h1
    have h2 := hGw i hi q
    have e : (1 + K * Cw) * A = A + K * (Cw * A) := by ring
    rw [e]
    exact add_le_add h1 h2
  have hlay := HL3 n hn hnn (min 𝒩.r₀ (ρj + δ / 2)) (le_min hrb' (by linarith))
    (min_le_left _ _) u hus u0 _ hXu
  have hpos : 0 ≤ C₃ * ((1 + K * Cw) * A) := by positivity
  have e : (C₂ + C₃ * (1 + K * Cw)) * A = C₂ * A + C₃ * ((1 + K * Cw) * A) := by ring
  rw [e]
  by_cases hxo : ρj ≤ ‖x‖
  · have := hH i (hi.trans (Nat.le_add_right _ _)) x hxo
    linarith
  · push Not at hxo
    have ee : h =ᶠ[𝓝 x] u := (hin x hxo).mono fun y hy => hy.symm
    rw [(ee.iteratedFDeriv ℝ i).eq_of_nhds]
    have h3 : min 𝒩.r₀ (ρj + δ / 2) - δ ≤ ‖x‖ := by
      have := min_le_right 𝒩.r₀ (ρj + δ / 2)
      linarith
    have := hlay i hi x h3
    have hC2A : 0 ≤ C₂ * A := mul_nonneg hC₂ hA0
    linarith

set_option maxHeartbeats 1600000 in
/-- **Reduction of prop:strip**: the layer estimate and the estimate at the centre imply `Strip` -/
theorem strip_of (𝒩 : CausticClass) (H : ∀ n₀, 𝒩.mem n₀ → ∃ rb : ℝ, 0 < rb ∧ rb ≤ 𝒩.r₀ ∧
    LayerEst 𝒩 n₀ rb ∧ CenterEst 𝒩 n₀ rb) : Strip 𝒩 := by
  intro n₀ hn₀
  obtain ⟨rb, hrb, hrb', ⟨δ, ε₁, N₁, hδ, hε₁, HL⟩, ⟨ε₂, Cc, N₂, hε₂, hCc, HC⟩⟩ := H n₀ hn₀
  have hr0 := 𝒩.r₀_pos
  have hr1 := 𝒩.r₀_lt
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E3 (zero_le_one' ℝ)
  have ind : ∀ j : ℕ, ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → CjBound N₁ (n - n₀) ε₁ →
      ∀ h : E3 → ℝ, ContDiff ℝ ∞ h → (∀ x, 𝒩.r₀ ≤ ‖x‖ → h x = 0) → ∀ A : ℝ,
      (∀ i ≤ s + 3 * j, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 →
        ‖iteratedFDeriv ℝ i (Xt n h) q‖ ≤ A) →
      ∀ i ≤ s, ∀ x, max rb (𝒩.r₀ - j * (δ / 2)) ≤ ‖x‖ → ‖iteratedFDeriv ℝ i h x‖ ≤ C * A := by
    intro j
    induction j with
    | zero =>
      intro s
      refine ⟨0, le_rfl, fun n hn hnn h hs h0 A hX i hi x hx => ?_⟩
      have hx' : 𝒩.r₀ ≤ ‖x‖ := by
        have := (le_max_right rb (𝒩.r₀ - ((0 : ℕ) : ℝ) * (δ / 2))).trans hx
        simpa using this
      rw [iter_zero_of_ge hs hr0 h0 i hx', norm_zero, zero_mul]
    | succ j ih =>
      intro s
      obtain ⟨C₂, hC₂, H₂⟩ := ih (s + 3)
      have hj0 : (0 : ℝ) ≤ (j : ℝ) * (δ / 2) := by positivity
      by_cases hc : rb ≤ 𝒩.r₀ - j * (δ / 2)
      · obtain ⟨C, hC, HS⟩ := peel_step 𝒩 hδ hrb hrb' HL hc (by linarith) s hC₂
        refine ⟨C, hC, fun n hn hnn h hs h0 A hX i hi x hx => ?_⟩
        have hA0 : 0 ≤ A := (norm_nonneg _).trans (hX 0 (Nat.zero_le _) (e₀, e₀) he₀ he₀)
        refine HS n hn hnn h hs h0 A hA0 (fun l hl => hX l (by omega))
          (fun l hl y hy => H₂ n hn hnn h hs h0 A (fun l' hl' => hX l' (by omega)) l hl y
            (max_le (hc.trans hy) hy)) i hi x ?_
        have h1 := (le_max_right rb (𝒩.r₀ - ((j + 1 : ℕ) : ℝ) * (δ / 2))).trans hx
        push_cast at h1
        linarith
      · push Not at hc
        refine ⟨C₂, hC₂, fun n hn hnn h hs h0 A hX i hi x hx => ?_⟩
        exact H₂ n hn hnn h hs h0 A (fun l' hl' => hX l' (by omega)) i (by omega) x
          (max_le ((le_max_left _ _).trans hx) (hc.le.trans ((le_max_left _ _).trans hx)))
  obtain ⟨J, hJ⟩ := exists_nat_gt ((𝒩.r₀ - rb) / (δ / 2))
  have hJ' : 𝒩.r₀ - J * (δ / 2) < rb := by
    rw [div_lt_iff₀ (by positivity)] at hJ; linarith
  obtain ⟨CJ, hCJ, HJ⟩ := ind J 1
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = volume.real (ball (0 : E3) 1) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; exact measureReal_nonneg
  refine ⟨3 * J, max N₁ N₂, min ε₁ ε₂, Cc * (1 + CJ) + Real.sqrt W * CJ, lt_min hε₁ hε₂, ?_⟩
  intro n hn hnn h hs h0 A hA
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _) (e₀, e₀) he₀ he₀)
  have hB : ∀ i ≤ 1, ∀ x, rb ≤ ‖x‖ → ‖iteratedFDeriv ℝ i h x‖ ≤ CJ * A := fun i hi x hx =>
    HJ n hn (hnn.mono (le_max_left _ _) (min_le_left _ _)) h hs h0 A
      (fun l hl => hA l (by omega)) i hi x (max_le hx (hJ'.le.trans hx))
  have hc := HC n hn (hnn.mono (le_max_right _ _) (min_le_right _ _)) h hs h0 A (CJ * A)
    (fun i hi => hA i (by omega)) hB
  have hcA : 0 ≤ CJ * A := mul_nonneg hCJ hA0
  have ci : Continuous fun x => h x ^ 2 := hs.continuous.pow 2
  have hint : IntegrableOn (fun x => h x ^ 2) (ball (0 : E3) 1) :=
    (ci.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) 1)).mono_set
      ball_subset_closedBall
  have hsplit := integral_inter_add_diff (μ := volume) (f := fun x => h x ^ 2)
    (s := ball (0 : E3) 1) (t := ball (0 : E3) rb) measurableSet_ball hint
  have hsub : ball (0 : E3) 1 ∩ ball (0 : E3) rb = ball (0 : E3) rb :=
    inter_eq_right.2 (ball_subset_ball (by linarith))
  rw [hsub] at hsplit
  have hI1 : 0 ≤ ∫ x in ball (0 : E3) rb, h x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hI2 : 0 ≤ ∫ x in ball (0 : E3) 1 \ ball (0 : E3) rb, h x ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hdsub : ball (0 : E3) 1 \ ball (0 : E3) rb ⊆ closedBall (0 : E3) 1 :=
    diff_subset.trans ball_subset_closedBall
  have hI2le : ∫ x in ball (0 : E3) 1 \ ball (0 : E3) rb, h x ^ 2 ≤ W * (CJ * A) ^ 2 := by
    have cc : Continuous fun _ : E3 => (CJ * A) ^ 2 := continuous_const
    have h1 : ∫ x in ball (0 : E3) 1 \ ball (0 : E3) rb, h x ^ 2 ≤
        ∫ _ in ball (0 : E3) 1 \ ball (0 : E3) rb, (CJ * A) ^ 2 := by
      refine setIntegral_mono_on
        ((ci.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) 1)).mono_set hdsub)
        ((cc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) 1)).mono_set hdsub)
        (measurableSet_ball.diff measurableSet_ball) (fun x hx => ?_)
      have hx' : rb ≤ ‖x‖ := by
        have := hx.2
        rw [mem_ball, dist_zero_right, not_lt] at this
        exact this
      have h2 := hB 0 (Nat.zero_le _) x hx'
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h2
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [setIntegral_const, smul_eq_mul] at h1
    have h3 : volume.real (ball (0 : E3) 1 \ ball (0 : E3) rb) ≤ W := by
      rw [hW]
      exact measureReal_mono diff_subset measure_ball_lt_top.ne
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  show L2Omega h ≤ _
  unfold L2Omega
  rw [← hsplit]
  refine (sqrt_add_le' hI1 hI2).trans ?_
  have h4 : Real.sqrt (∫ x in ball (0 : E3) 1 \ ball (0 : E3) rb, h x ^ 2) ≤
      Real.sqrt W * (CJ * A) := by
    refine (Real.sqrt_le_sqrt hI2le).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hW0, Real.sqrt_sq hcA]
  have e : (Cc * (1 + CJ) + Real.sqrt W * CJ) * A = Cc * (A + CJ * A) + Real.sqrt W * (CJ * A) := by
    ring
  rw [e]
  exact add_le_add hc h4

end PaperVerify.IM3

#print axioms PaperVerify.IM3.peel_step
#print axioms PaperVerify.IM3.strip_of
