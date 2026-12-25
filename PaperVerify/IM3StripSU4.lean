import PaperVerify.IM3Dist5
import PaperVerify.IM3StripSU3

/-!
# Appendix C, Step 4: [SU04, Theorem 3] with `ρ` the Riemannian distance in the kernel representation

* `SU04D 𝒩`: [SU04, Theorem 3] and the remark after it (**published result, hypothesis**). The only difference from
  `SU04K` is that in the kernel representation
  `N_g f(x) = (det g(x))^{-1/2} ∫_{B_{r₃}} f(y) ρ(x,y)^{1-n} |det ∂²(ρ²/2)/∂x∂y| dy` the function `ρ` is
  `distR n r₃`: the infimum of the lengths, in the metric `n²dx²`, of the `C¹` curves in `B̄_{r₃}` connecting the two
  points (`NgD`).
* **`t3_of_D : SU04D 𝒩 → SU04T3 𝒩`**: from `distR_eq` (calibration argument) and `NgK_eq`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- [SU04, Theorem 3] and the remark after it, with the normal operator in kernel form and `ρ` the Riemannian
distance (published result, hypothesis) -/
def SU04D (𝒩 : CausticClass) : Prop :=
  ∀ n₀, 𝒩.mem n₀ → ∀ r₂ r₃ r₄ : ℝ, 0 < r₂ → r₂ < r₃ → r₃ < r₄ →
    SimpleBall n₀ r₂ → SimpleBall n₀ r₃ → SimpleBall n₀ r₄ →
    ∃ (ε C : ℝ) (N : ℕ), 0 < ε ∧ 0 ≤ C ∧ ∀ n, 𝒩.mem n → CjBound N (n - n₀) ε →
      SimpleBall n r₂ → SimpleBall n r₃ → SimpleBall n r₄ →
      ∀ f : E3 → ℝ, ContDiff ℝ ∞ f → (∀ x, r₂ ≤ ‖x‖ → f x = 0) →
      (∀ x : E3, ‖x‖ < r₃ → DifferentiableAt ℝ (NgD n r₃ f) x) →
      IntegrableOn (fun x => NgD n r₃ f x ^ 2 + ‖fderiv ℝ (NgD n r₃ f) x‖ ^ 2)
        (ball (0 : E3) r₃) →
      Real.sqrt (∫ x in ball (0 : E3) r₂, f x ^ 2) ≤ C * Real.sqrt
        (∫ x in ball (0 : E3) r₃, (NgD n r₃ f x ^ 2 + ‖fderiv ℝ (NgD n r₃ f) x‖ ^ 2))

set_option maxHeartbeats 800000 in
/-- **The estimate of [SU04] in kernel form with the Riemannian distance implies the estimate in the form with an
integral over directions** -/
theorem t3_of_D (𝒩 : CausticClass) (H : SU04D 𝒩) : SU04T3 𝒩 := by
  intro n₀ hn₀ r₂ r₃ r₄ h2 h23 h34 s2 s3 s4
  obtain ⟨ε, C, N, hε, hC, HC⟩ := H n₀ hn₀ r₂ r₃ r₄ h2 h23 h34 s2 s3 s4
  refine ⟨ε, C / 2, N, hε, by positivity, ?_⟩
  intro n hn hnn t2 t3 t4 f hf f0 hdiff hint
  have hr0 : 0 < r₃ := h2.trans h23
  have hEq : ∀ x : E3, ‖x‖ < r₃ → NgD n r₃ f x = 1 / 2 * NgS n r₃ f x := fun x hx =>
    (NgD_eq_K hn t3 t4 hr0 h34 f hx).trans (NgK_eq hn t3 hr0 hx hf.continuous)
  have hEv : ∀ x : E3, ‖x‖ < r₃ → NgD n r₃ f =ᶠ[𝓝 x] fun y => 1 / 2 * NgS n r₃ f y := fun x hx => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact hEq y hy
  have hdK : ∀ x : E3, ‖x‖ < r₃ → DifferentiableAt ℝ (NgD n r₃ f) x := fun x hx =>
    ((hdiff x hx).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq (hEv x hx)
  have hfd : ∀ x : E3, ‖x‖ < r₃ →
      fderiv ℝ (NgD n r₃ f) x = (1 / 2 : ℝ) • fderiv ℝ (NgS n r₃ f) x := fun x hx => by
    rw [(hEv x hx).fderiv_eq]
    exact fderiv_const_mul (hdiff x hx) (1 / 2 : ℝ)
  have hpt : ∀ x ∈ ball (0 : E3) r₃,
      1 / 4 * (NgS n r₃ f x ^ 2 + ‖fderiv ℝ (NgS n r₃ f) x‖ ^ 2) =
        NgD n r₃ f x ^ 2 + ‖fderiv ℝ (NgD n r₃ f) x‖ ^ 2 := fun x hx => by
    have hx' := mem_ball_zero_iff.1 hx
    rw [hEq x hx', hfd x hx', norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    ring
  have hiK : IntegrableOn (fun x => NgD n r₃ f x ^ 2 + ‖fderiv ℝ (NgD n r₃ f) x‖ ^ 2)
      (ball (0 : E3) r₃) := by
    have h1 : IntegrableOn (fun x => 1 / 4 * (NgS n r₃ f x ^ 2 + ‖fderiv ℝ (NgS n r₃ f) x‖ ^ 2))
        (ball (0 : E3) r₃) := hint.const_mul (1 / 4 : ℝ)
    exact h1.congr_fun hpt measurableSet_ball
  have hsu := HC n hn hnn t2 t3 t4 f hf f0 hdK hiK
  have hI : ∫ x in ball (0 : E3) r₃, (NgD n r₃ f x ^ 2 + ‖fderiv ℝ (NgD n r₃ f) x‖ ^ 2) =
      (1 / 2) ^ 2 * ∫ x in ball (0 : E3) r₃, (NgS n r₃ f x ^ 2 + ‖fderiv ℝ (NgS n r₃ f) x‖ ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    show NgD n r₃ f x ^ 2 + ‖fderiv ℝ (NgD n r₃ f) x‖ ^ 2 =
      (1 / 2) ^ 2 * (NgS n r₃ f x ^ 2 + ‖fderiv ℝ (NgS n r₃ f) x‖ ^ 2)
    rw [← hpt x hx]
    ring
  rw [hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)] at hsu
  refine hsu.trans (le_of_eq ?_)
  ring

end PaperVerify.IM3

#print axioms PaperVerify.IM3.t3_of_D
