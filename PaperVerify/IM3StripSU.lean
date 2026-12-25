import PaperVerify.IM3StripUV
import PaperVerify.IM8SphArea

/-!
# Appendix C, Step 4 (T4): the estimate at the centre from [SU04, Theorem 3]

* `Nop n u x = ∫_{S²} Dph n u (x, θ) dθ`: the normal operator `N_g(u/n)` (`g = n²dx²`; the measure on the `g`-unit
  sphere is the standard measure in `θ ∈ S²`, and `I_g(u/n) = X_n u`).
* `Nop_bound`: `Nop n u` is differentiable on `|x| < (1+r₀)/2`, and `|N|`, `|∇N| ≤ C·‖Xt n u‖_{C¹(S²×S²)}`
  (differentiation under the integral sign, with `lift_bound` of T1).
* `SUCenter 𝒩 n₀ rb`: [SU04, Theorem 3] and the remark after it, in sup norms (**published result, hypothesis**): if
  `u` is smooth and supported in `|x| ≤ 2rb`, and the `C¹` norm of `Nop n u` on `B_{3rb}` is `≤ A`, then
  `‖u‖_{L²(B_{2rb})} ≤ C·A`, uniformly on a `C^N` neighbourhood of `n₀`.
* `center_of`: `SUCenter 𝒩 n₀ rb` (with `4rb ≤ r₀`) implies `CenterEst 𝒩 n₀ rb`.

The premise of `SUCenter` involves the derivative of `Nop n u`; `Nop_bound` shows that `Nop n u` is differentiable
on `B_{3rb}`, so the premise is not vacuous.

`SUCenter` includes two facts that are not in the original statement (both are arguments of Appendix C of the
paper, proved later in `IM3Simp3` and `IM3StripSU2`): the metric on `B_{4rb}` is simple (second paragraph of the
proof in Appendix C); and a ray meets the support only on its part inside the ball, so the normal operator of the
simple extension equals `Nop`, which is written with integrals over full rays (Step 4). In addition, a `C¹(B_{3rb})`
bound gives an `H¹(B_{3rb})` bound, because the volume is bounded.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The normal operator: the integral of the phase-space data over directions -/
noncomputable def Nop (n u : E3 → ℝ) (x : E3) : ℝ := ∫ θ : S2, Dph n u (x, (θ : E3)) ∂sigma2

/-- [SU04, Theorem 3] in sup norms (published result, hypothesis) -/
def SUCenter (𝒩 : CausticClass) (n₀ : E3 → ℝ) (rb : ℝ) : Prop :=
  ∃ (ε C : ℝ) (N : ℕ), 0 < ε ∧ 0 ≤ C ∧ ∀ n, 𝒩.mem n → CjBound N (n - n₀) ε →
    ∀ u : E3 → ℝ, ContDiff ℝ ∞ u → (∀ x, 2 * rb ≤ ‖x‖ → u x = 0) → ∀ A : ℝ,
    (∀ x : E3, ‖x‖ < 3 * rb → |Nop n u x| ≤ A ∧ ‖fderiv ℝ (Nop n u) x‖ ≤ A) →
    Real.sqrt (∫ x in ball (0 : E3) (2 * rb), u x ^ 2) ≤ C * A

/-- [SU04]: for every `n₀ ∈ 𝒩^∞` there is a small ball for which the stability estimate at the centre holds
(published result, hypothesis) -/
def SULocal (𝒩 : CausticClass) : Prop :=
  ∀ n₀, 𝒩.mem n₀ → ∃ rb : ℝ, 0 < rb ∧ 4 * rb ≤ 𝒩.r₀ ∧ SUCenter 𝒩 n₀ rb

set_option maxHeartbeats 800000 in
/-- Differentiability and `C¹` bounds of the normal operator -/
theorem Nop_bound (𝒩 : CausticClass) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → ∀ u : E3 → ℝ,
    ContDiff ℝ ∞ u → (∀ x, 𝒩.r₀ ≤ ‖x‖ → u x = 0) → ∀ A : ℝ,
    (∀ i ≤ 1, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 → ‖iteratedFDeriv ℝ i (Xt n u) q‖ ≤ A) →
    ∀ x : E3, ‖x‖ < rL 𝒩 → DifferentiableAt ℝ (Nop n u) x ∧ |Nop n u x| ≤ C * A ∧
      ‖fderiv ℝ (Nop n u) x‖ ≤ C * A := by
  obtain ⟨CT, hCT0, HT⟩ := lift_bound 𝒩 1
  refine ⟨CT * (4 * Real.pi), by positivity, fun n hn u hu u0 A hA x₀ hx₀ => ?_⟩
  obtain ⟨hsm, hbd⟩ := HT n hn u hu u0
  have hb := hbd A hA
  have hθ : ∀ θ : S2, ‖(θ : E3)‖ = 1 := fun θ => mem_sphere_zero_iff_norm.1 θ.2
  have hval : ∀ x : E3, ‖x‖ < rL 𝒩 → ∀ θ : S2, ‖Dph n u (x, (θ : E3))‖ ≤ CT * A :=
    fun x hx θ => by
      have := hb 0 (Nat.zero_le _) (x, (θ : E3)) hx (hθ θ)
      rwa [norm_iteratedFDeriv_zero] at this
  have hder : ∀ x : E3, ‖x‖ < rL 𝒩 → ∀ θ : S2,
      ‖fderiv ℝ (Dph n u) (x, (θ : E3))‖ ≤ CT * A := fun x hx θ => by
    have := hb 1 le_rfl (x, (θ : E3)) hx (hθ θ)
    rwa [norm_iteratedFDeriv_one] at this
  have hpair : ∀ x : E3, Continuous fun θ : S2 => ((x, (θ : E3)) : E6) := fun x =>
    continuous_const.prodMk continuous_subtype_val
  have hcont : ∀ x : E3, ‖x‖ < rL 𝒩 → Continuous fun θ : S2 => Dph n u (x, (θ : E3)) :=
    fun x hx => continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := Dph n u) (f := fun θ : S2 => ((x, (θ : E3)) : E6))
        (hsm (x, (θ : E3)) hx (hθ θ)).continuousAt (hpair x).continuousAt
  have hcont1 : Continuous fun θ : S2 => fderiv ℝ (Dph n u) (x₀, (θ : E3)) :=
    continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := fderiv ℝ (Dph n u)) (f := fun θ : S2 => ((x₀, (θ : E3)) : E6))
        (((hsm (x₀, (θ : E3)) hx₀ (hθ θ)).fderiv_right (m := ∞)
          (by exact_mod_cast le_top)).continuousAt) (hpair x₀).continuousAt
  have hcont' : Continuous fun θ : S2 =>
      (fderiv ℝ (Dph n u) (x₀, (θ : E3))).comp (ContinuousLinearMap.inl ℝ E3 E3) :=
    hcont1.clm_comp continuous_const
  have hinl : ‖ContinuousLinearMap.inl ℝ E3 E3‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ E3 E3
  have hF'b : ∀ x : E3, ‖x‖ < rL 𝒩 → ∀ θ : S2,
      ‖(fderiv ℝ (Dph n u) (x, (θ : E3))).comp (ContinuousLinearMap.inl ℝ E3 E3)‖ ≤ CT * A :=
    fun x hx θ => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 := hder x hx θ
      have h2 := norm_nonneg (fderiv ℝ (Dph n u) (x, (θ : E3)))
      calc ‖fderiv ℝ (Dph n u) (x, (θ : E3))‖ * ‖ContinuousLinearMap.inl ℝ E3 E3‖
          ≤ ‖fderiv ℝ (Dph n u) (x, (θ : E3))‖ * 1 := mul_le_mul_of_nonneg_left hinl h2
        _ ≤ CT * A := by rw [mul_one]; exact h1
  have hr : 0 < rL 𝒩 - ‖x₀‖ := by linarith
  have hball : ∀ x ∈ ball x₀ (rL 𝒩 - ‖x₀‖), ‖x‖ < rL 𝒩 := fun x hx => by
    rw [mem_ball, dist_eq_norm] at hx
    have := norm_le_norm_add_norm_sub' x x₀
    linarith
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := sigma2)
    (F := fun x (θ : S2) => Dph n u (x, (θ : E3)))
    (F' := fun x (θ : S2) =>
      (fderiv ℝ (Dph n u) (x, (θ : E3))).comp (ContinuousLinearMap.inl ℝ E3 E3))
    (x₀ := x₀) (s := ball x₀ (rL 𝒩 - ‖x₀‖)) (bound := fun _ => CT * A) (ball_mem_nhds x₀ hr)
    (by
      filter_upwards [ball_mem_nhds x₀ hr] with x hx
      exact (hcont x (hball x hx)).aestronglyMeasurable)
    (integrable_S2 (hcont x₀ hx₀)) hcont'.aestronglyMeasurable
    (Eventually.of_forall fun θ x hx => hF'b x (hball x hx) θ) (integrable_const _)
    (Eventually.of_forall fun θ x hx => by
      have hg : HasFDerivAt (Dph n u) (fderiv ℝ (Dph n u) (x, (θ : E3))) (x, (θ : E3)) :=
        ((hsm (x, (θ : E3)) (hball x hx) (hθ θ)).differentiableAt (by simp)).hasFDerivAt
      have hf : HasFDerivAt (fun e : E3 => ((e, (θ : E3)) : E6))
          (ContinuousLinearMap.inl ℝ E3 E3) x := hasFDerivAt_prodMk_left x (θ : E3)
      exact hg.comp x hf)
  have h1' : HasFDerivAt (Nop n u) (∫ θ : S2,
      (fderiv ℝ (Dph n u) (x₀, (θ : E3))).comp (ContinuousLinearMap.inl ℝ E3 E3) ∂sigma2) x₀ := h1
  have hmass : sigma2.real Set.univ = 4 * Real.pi := PaperVerify.IM8.sigma2_univ
  refine ⟨h1'.differentiableAt, ?_, ?_⟩
  · have h2 := norm_integral_le_of_norm_le_const (μ := sigma2)
      (f := fun θ : S2 => Dph n u (x₀, (θ : E3))) (C := CT * A)
      (Eventually.of_forall fun θ => hval x₀ hx₀ θ)
    rw [hmass] at h2
    rw [← Real.norm_eq_abs]
    refine (le_of_eq_of_le rfl h2).trans (le_of_eq ?_)
    ring
  · rw [h1'.fderiv]
    have h2 := norm_integral_le_of_norm_le_const (μ := sigma2)
      (f := fun θ : S2 =>
        (fderiv ℝ (Dph n u) (x₀, (θ : E3))).comp (ContinuousLinearMap.inl ℝ E3 E3))
      (C := CT * A) (Eventually.of_forall fun θ => hF'b x₀ hx₀ θ)
    rw [hmass] at h2
    refine h2.trans (le_of_eq ?_)
    ring

set_option maxHeartbeats 1600000 in
/-- **T4**: the estimate of [SU04] at the centre implies `CenterEst` -/
theorem center_of (𝒩 : CausticClass) {n₀ : E3 → ℝ} {rb : ℝ} (hrb : 0 < rb)
    (hrb4 : 4 * rb ≤ 𝒩.r₀) (H : SUCenter 𝒩 n₀ rb) : CenterEst 𝒩 n₀ rb := by
  obtain ⟨ε, C, N, hε, hC, H⟩ := H
  obtain ⟨CN, hCN0, HN⟩ := Nop_bound 𝒩
  obtain ⟨K, hK0, HK⟩ := Gx_bound 𝒩 1
  obtain ⟨φ, hφd⟩ : ∃ φ : ContDiffBump (0 : E3), φ = ⟨rb, 2 * rb, hrb, by linarith⟩ := ⟨_, rfl⟩
  have hφin : φ.rIn = rb := by rw [hφd]
  have hφout : φ.rOut = 2 * rb := by rw [hφd]
  have hφs : ContDiff ℝ ∞ (φ : E3 → ℝ) := φ.contDiff
  obtain ⟨Bφ, hB0, hBφ⟩ := cs_bound hφs φ.hasCompactSupport 1
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = 1 + 2 ^ 1 * Bφ := ⟨_, rfl⟩
  have hCw0 : 0 ≤ Cw := by rw [hCw]; positivity
  refine ⟨ε, C * (CN * (1 + K * Cw)), N, hε, by positivity, ?_⟩
  intro n hn hnn h hs h0 A B hX hH
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E3 (zero_le_one' ℝ)
  have hr1 := 𝒩.r₀_lt
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hX 0 (Nat.zero_le _) (e₀, e₀) he₀ he₀)
  have hB0' : 0 ≤ B := (norm_nonneg _).trans (hH 0 (Nat.zero_le _) e₀ (by rw [he₀]; linarith))
  obtain ⟨u, hud⟩ : ∃ u : E3 → ℝ, u = fun x => φ x • h x := ⟨_, rfl⟩
  have hux : ∀ x, u x = φ x • h x := fun x => by rw [hud]
  have hus : ContDiff ℝ ∞ u := by rw [hud]; exact hφs.smul hs
  obtain ⟨w, hwd⟩ : ∃ w : E3 → ℝ, w = h - u := ⟨_, rfl⟩
  have hwx : ∀ x, w x = h x - u x := fun x => by rw [hwd]; rfl
  have hws : ContDiff ℝ ∞ w := by rw [hwd]; exact hs.sub hus
  have cd : ∀ {f : E3 → ℝ} (_ : ContDiff ℝ ∞ f) (i : ℕ) (x : E3), ContDiffAt ℝ i f x :=
    fun hf i x => (hf.of_le (by exact_mod_cast le_top)).contDiffAt
  have hφ1 : ∀ y : E3, ‖y‖ ≤ rb → φ y = 1 := fun y hy =>
    φ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, hφin]; exact hy)
  have hφ0 : ∀ y : E3, 2 * rb ≤ ‖y‖ → φ y = 0 := fun y hy =>
    φ.zero_of_le_dist (by rw [dist_zero_right, hφout]; exact hy)
  have u0 : ∀ x, 2 * rb ≤ ‖x‖ → u x = 0 := fun x hx => by rw [hux, hφ0 x hx, zero_smul]
  have u0r : ∀ x, 𝒩.r₀ ≤ ‖x‖ → u x = 0 := fun x hx => u0 x (by linarith)
  have w0r : ∀ x, 𝒩.r₀ ≤ ‖x‖ → w x = 0 := fun x hx => by rw [hwx, h0 x hx, u0r x hx, sub_zero]
  have hin : ∀ x : E3, ‖x‖ < rb → ∀ᶠ y in 𝓝 x, u y = h y := fun x hx => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    rw [hux, hφ1 y (le_of_lt hy), one_smul]
  have hu_out : ∀ i ≤ 1, ∀ x, rb ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ i u x‖ ≤ 2 ^ 1 * (Bφ * B) := fun i hi x hx => by
    rw [hud]
    exact iter_smul hφs hs (fun l hl => hBφ l hl x) (fun l hl => hH l hl x hx) hi
  have hw_bd : CjBound 1 w (Cw * B) := fun i hi x => by
    by_cases hx : rb ≤ ‖x‖
    · rw [hwd, iteratedFDeriv_sub_apply (cd hs i x) (cd hus i x)]
      refine (norm_sub_le _ _).trans ?_
      have e : Cw * B = B + 2 ^ 1 * (Bφ * B) := by rw [hCw]; ring
      rw [e]
      exact add_le_add (hH i hi x hx) (hu_out i hi x hx)
    · push Not at hx
      rw [iter_zero_of_eventually hws ((hin x hx).mono fun y hy => by rw [hwx, hy, sub_self]) i,
        norm_zero]
      positivity
  obtain ⟨gsw, gbw⟩ := HK n hn w hws w0r
  have hGw := gbw _ hw_bd
  have gsh := (HK n hn h hs h0).1
  have hGeq : Gx n u = Gx n h - Gx n w := by
    funext q
    have h1 := Gx_add hn hus.continuous u0r hws.continuous w0r q
    have e : (fun x => u x + w x) = h := funext fun x => by rw [hwx]; ring
    rw [e] at h1
    show Gx n u q = Gx n h q - Gx n w q
    linarith
  have hXu : ∀ i ≤ 1, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 →
      ‖iteratedFDeriv ℝ i (Xt n u) q‖ ≤ A + K * (Cw * B) := fun i hi q hq1 hq2 => by
    rw [Xt_Gx_iter n u i hq1 hq2, hGeq,
      iteratedFDeriv_sub_apply ((gsh.of_le (by exact_mod_cast le_top)).contDiffAt)
        ((gsw.of_le (by exact_mod_cast le_top)).contDiffAt)]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hX i hi q hq1 hq2
    rw [Xt_Gx_iter n h i hq1 hq2] at h1
    exact add_le_add h1 (hGw i hi q)
  have h3L : 3 * rb < rL 𝒩 := by have := rL_gt 𝒩; linarith
  have hN := fun (x : E3) (hx : ‖x‖ < 3 * rb) =>
    (HN n hn u hus u0r (A + K * (Cw * B)) hXu x (hx.trans h3L)).2
  have hsu := H n hn hnn u hus u0 (CN * (A + K * (Cw * B))) hN
  -- the left-hand side
  have ci : Continuous fun x => u x ^ 2 := hus.continuous.pow 2
  have hint : IntegrableOn (fun x => u x ^ 2) (ball (0 : E3) (2 * rb)) :=
    (ci.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) (2 * rb))).mono_set
      ball_subset_closedBall
  have hle : ∫ x in ball (0 : E3) rb, h x ^ 2 ≤ ∫ x in ball (0 : E3) (2 * rb), u x ^ 2 := by
    have e1 : ∫ x in ball (0 : E3) rb, h x ^ 2 = ∫ x in ball (0 : E3) rb, u x ^ 2 := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
      rw [mem_ball, dist_zero_right] at hx
      show h x ^ 2 = u x ^ 2
      rw [hux, hφ1 x hx.le, one_smul]
    rw [e1]
    have hsub : ball (0 : E3) rb ⊆ ball (0 : E3) (2 * rb) := ball_subset_ball (by linarith)
    exact setIntegral_mono_set hint (Eventually.of_forall fun x => sq_nonneg (u x))
      (Eventually.of_forall fun x hx => hsub hx)
  refine (Real.sqrt_le_sqrt hle).trans (hsu.trans ?_)
  have hKC : 0 ≤ K * Cw := mul_nonneg hK0 hCw0
  have e : C * (CN * (1 + K * Cw)) * (A + B) =
      C * (CN * (A + K * (Cw * B))) + C * CN * (B + K * Cw * A) := by ring
  rw [e]
  have h9 : 0 ≤ C * CN * (B + K * Cw * A) := by positivity
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.Nop_bound
#print axioms PaperVerify.IM3.center_of
