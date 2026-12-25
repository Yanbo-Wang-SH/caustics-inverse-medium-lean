import PaperVerify.IM3Simp3
import PaperVerify.IM3StripSU

/-!
# Appendix C, Step 4: [SU04, Theorem 3] stated for simple metrics

* `NgS n r f x`: the normal operator `N_g f` on `Ω₁ = B_r` (`g = n²dx²`), as an integral over directions: for
  `θ ∈ S²`, integrate in travel time `dt = n² dσ` over the part inside `B_r` of the geodesic through `x` in the
  direction `θ`. For `|x| < r` this part is an interval (`seg_ordConnected`).
* `SU04T3 𝒩`: [SU04, Theorem 3] and the remark after it (**published result, hypothesis**): if `g₀ = n₀²dx²` is
  simple on `B̄_{r₂}`, `B̄_{r₃}`, `B̄_{r₄}` (`r₂ < r₃ < r₄`), then uniformly for the simple metrics in a `C^N`
  neighbourhood of `n₀`, `‖f‖_{L²(B_{r₂})} ≤ C‖N_g f‖_{H¹(B_{r₃})}` for `f` smooth with support in `B̄_{r₂}`. The `H¹`
  norm of the `C¹` function `N_g f` is written with classical derivatives, and the premise requires that `N_g f` is
  differentiable on `B_{r₃}` and that the integrand is integrable (both are proved below, so the premise is not
  vacuous).
* `NgS_eq`: if `u` vanishes for `|x| ≥ r`, then `NgS n r (u/n) = Nop n u` (integrals over full rays; `Dph_local`).
* **`suLocal_of : SU04T3 𝒩 → SULocal 𝒩`**: from the simplicity of the metric on small balls (`simple_small`) and
  the two items above.

Compared with `SULocal`, the facts that the metric is simple on small balls and that a ray meets the support only
on its part inside the ball are no longer included in the hypothesis.
`SU04T3` still differs from the original: there `N_g = I_g^*I_g` is given by the kernel
`(det g)^{-1/2}∫ f(y) ρ(x,y)^{1-n}|det ∂²(ρ²/2)/∂x∂y| dy` in terms of the distance function, and here by its form
in polar coordinates (an integral over directions). The two are related by the change of variables given by the
exponential map (constant factors and the normalization of the surface measure affect only `C`). `L²(Ω)` is taken
with Lebesgue measure.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The normal operator on `B_r` (integral over directions, in travel time along geodesics) -/
noncomputable def NgS (n : E3 → ℝ) (r : ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  ∫ θ : S2, (∫ σ in {σ : ℝ | ‖(traj n (x, n x • (θ : E3)) σ).1‖ < r},
    f (traj n (x, n x • (θ : E3)) σ).1 * n (traj n (x, n x • (θ : E3)) σ).1 ^ 2) ∂sigma2

/-- [SU04, Theorem 3] and the remark after it (published result, hypothesis) -/
def SU04T3 (𝒩 : CausticClass) : Prop :=
  ∀ n₀, 𝒩.mem n₀ → ∀ r₂ r₃ r₄ : ℝ, 0 < r₂ → r₂ < r₃ → r₃ < r₄ →
    SimpleBall n₀ r₂ → SimpleBall n₀ r₃ → SimpleBall n₀ r₄ →
    ∃ (ε C : ℝ) (N : ℕ), 0 < ε ∧ 0 ≤ C ∧ ∀ n, 𝒩.mem n → CjBound N (n - n₀) ε →
      SimpleBall n r₂ → SimpleBall n r₃ → SimpleBall n r₄ →
      ∀ f : E3 → ℝ, ContDiff ℝ ∞ f → (∀ x, r₂ ≤ ‖x‖ → f x = 0) →
      (∀ x : E3, ‖x‖ < r₃ → DifferentiableAt ℝ (NgS n r₃ f) x) →
      IntegrableOn (fun x => NgS n r₃ f x ^ 2 + ‖fderiv ℝ (NgS n r₃ f) x‖ ^ 2)
        (ball (0 : E3) r₃) →
      Real.sqrt (∫ x in ball (0 : E3) r₂, f x ^ 2) ≤ C * Real.sqrt
        (∫ x in ball (0 : E3) r₃, (NgS n r₃ f x ^ 2 + ‖fderiv ℝ (NgS n r₃ f) x‖ ^ 2))

/-- For functions supported in `B_r`, the normal operator of `B_r` equals the integral over directions of the
full-ray integrals -/
lemma NgS_eq {𝒩 : CausticClass} {n : E3 → ℝ} (hn : 𝒩.mem n) {u : E3 → ℝ} {r : ℝ}
    (u0 : ∀ x, r ≤ ‖x‖ → u x = 0) : NgS n r (fun x => u x / n x) = Nop n u := by
  funext x
  unfold NgS Nop
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  have hθ : ‖(θ : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
  have hθ0 : (θ : E3) ≠ 0 := fun h => by rw [h, norm_zero] at hθ; exact zero_ne_one hθ
  have h := (Dph_local hn u0 ((x, (θ : E3)) : E6) hθ0).2
  simp only [hθ, inv_one, one_smul] at h
  show (∫ σ in {σ : ℝ | ‖(traj n (x, n x • (θ : E3)) σ).1‖ < r},
    u (traj n (x, n x • (θ : E3)) σ).1 / n (traj n (x, n x • (θ : E3)) σ).1 *
      n (traj n (x, n x • (θ : E3)) σ).1 ^ 2) = Dph n u (x, (θ : E3))
  rw [h]
  obtain ⟨hT, h0⟩ := traj_spec hn.nic (x, n x • (θ : E3))
  have he : ∀ σ, ‖(traj n (x, n x • (θ : E3)) σ).2‖ = n (traj n (x, n x • (θ : E3)) σ).1 :=
    hT.energy hn.nic (s := 0) (by
      rw [h0]
      show ‖n x • (θ : E3)‖ = n x
      rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos (hn.nic.pos _)])
  have hmeas : MeasurableSet {σ : ℝ | ‖(traj n (x, n x • (θ : E3)) σ).1‖ < r} :=
    (isOpen_lt hT.cont.fst.norm continuous_const).measurableSet
  refine setIntegral_congr_fun hmeas fun σ _ => ?_
  show u (traj n (x, n x • (θ : E3)) σ).1 / n (traj n (x, n x • (θ : E3)) σ).1 *
      n (traj n (x, n x • (θ : E3)) σ).1 ^ 2 =
    u (traj n (x, n x • (θ : E3)) σ).1 * ‖(traj n (x, n x • (θ : E3)) σ).2‖
  rw [he]
  have hp := (hn.nic.pos (traj n (x, n x • (θ : E3)) σ).1).ne'
  field_simp

set_option maxHeartbeats 1600000 in
/-- **The estimate of [SU04] for simple metrics and the simplicity of the metric on small balls imply the
hypothesis `SULocal` at the centre** -/
theorem suLocal_of (𝒩 : CausticClass) (H : SU04T3 𝒩) : SULocal 𝒩 := by
  obtain ⟨rs, hrs, HS⟩ := simple_small 𝒩
  obtain ⟨CN, hCN0, HN⟩ := Nop_bound 𝒩
  obtain ⟨Kx, hK0, HK⟩ := Gx_bound 𝒩 1
  intro n₀ hn₀
  have hr0 := 𝒩.r₀_pos
  obtain ⟨rb, hrbd⟩ : ∃ rb : ℝ, rb = min rs 𝒩.r₀ / 4 := ⟨_, rfl⟩
  have hrb : 0 < rb := by rw [hrbd]; exact div_pos (lt_min hrs hr0) (by norm_num)
  have h4a : 4 * rb ≤ rs := by
    have := min_le_left rs 𝒩.r₀
    rw [hrbd]; linarith
  have h4b : 4 * rb ≤ 𝒩.r₀ := by
    have := min_le_right rs 𝒩.r₀
    rw [hrbd]; linarith
  have hsim : ∀ n, 𝒩.mem n → SimpleBall n (2 * rb) ∧ SimpleBall n (3 * rb) ∧
      SimpleBall n (4 * rb) := fun n hn =>
    ⟨HS n hn _ (by linarith) (by linarith), HS n hn _ (by linarith) (by linarith),
      HS n hn _ (by linarith) h4a⟩
  obtain ⟨s2, s3, s4⟩ := hsim n₀ hn₀
  obtain ⟨ε, C, N, hε, hC, HC⟩ := H n₀ hn₀ (2 * rb) (3 * rb) (4 * rb) (by linarith) (by linarith)
    (by linarith) s2 s3 s4
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = volume.real (ball (0 : E3) (3 * rb)) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; exact measureReal_nonneg
  have hm := abs_nonneg (𝒩.M 0)
  refine ⟨rb, hrb, h4b, ε, |𝒩.M 0| * (C * Real.sqrt (2 * W)), N, hε, by positivity, ?_⟩
  intro n hn hnn u hu u0 A hA
  obtain ⟨t2, t3, t4⟩ := hsim n hn
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 (by rw [norm_zero]; linarith)).1
  have u0r : ∀ x, 𝒩.r₀ ≤ ‖x‖ → u x = 0 := fun x hx => u0 x (by linarith)
  have u03 : ∀ x, 3 * rb ≤ ‖x‖ → u x = 0 := fun x hx => u0 x (by linarith)
  -- `f = u/n`
  obtain ⟨f, hfd⟩ : ∃ f : E3 → ℝ, f = fun x => u x / n x := ⟨_, rfl⟩
  have hfx : ∀ x, f x = u x / n x := fun x => by rw [hfd]
  have hfs : ContDiff ℝ ∞ f := by
    rw [hfd]; exact hu.div hn.1 fun x => (hn.nic.pos x).ne'
  have f0 : ∀ x, 2 * rb ≤ ‖x‖ → f x = 0 := fun x hx => by rw [hfx, u0 x hx, zero_div]
  have hNeq : NgS n (3 * rb) f = Nop n u := by rw [hfd]; exact NgS_eq hn u03
  -- differentiability
  have hcs : HasCompactSupport u :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E3) (2 * rb)) fun x hx => u0 x (by
      rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)
  obtain ⟨Bu, hBu0, hBu⟩ := cs_bound hu hcs 1
  have hXt : ∀ i ≤ 1, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 →
      ‖iteratedFDeriv ℝ i (Xt n u) q‖ ≤ Kx * Bu := fun i hi q hq1 hq2 => by
    rw [Xt_Gx_iter n u i hq1 hq2]
    exact (HK n hn u hu u0r).2 Bu (fun j hj x => hBu j hj x) i hi q
  have h3L : 3 * rb < rL 𝒩 := by have := rL_gt 𝒩; linarith
  have hdiff : ∀ x : E3, ‖x‖ < 3 * rb → DifferentiableAt ℝ (Nop n u) x := fun x hx =>
    (HN n hn u hu u0r _ hXt x (hx.trans h3L)).1
  -- integrability
  have hcont : ContinuousOn (Nop n u) (ball (0 : E3) (3 * rb)) := fun x hx =>
    (hdiff x (mem_ball_zero_iff.1 hx)).continuousAt.continuousWithinAt
  have hm1 : AEStronglyMeasurable (fun x => Nop n u x ^ 2)
      (volume.restrict (ball (0 : E3) (3 * rb))) :=
    (hcont.pow 2).aestronglyMeasurable measurableSet_ball
  have hm2 : AEStronglyMeasurable (fun x => ‖fderiv ℝ (Nop n u) x‖ ^ 2)
      (volume.restrict (ball (0 : E3) (3 * rb))) :=
    ((measurable_fderiv ℝ (Nop n u)).norm.pow_const 2).aestronglyMeasurable
  have cc : Continuous fun _ : E3 => 2 * A ^ 2 := continuous_const
  have hci : IntegrableOn (fun _ : E3 => 2 * A ^ 2) (ball (0 : E3) (3 * rb)) :=
    (cc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) (3 * rb))).mono_set
      ball_subset_closedBall
  have hpt : ∀ x ∈ ball (0 : E3) (3 * rb),
      Nop n u x ^ 2 + ‖fderiv ℝ (Nop n u) x‖ ^ 2 ≤ 2 * A ^ 2 := fun x hx => by
    obtain ⟨a1, a2⟩ := hA x (mem_ball_zero_iff.1 hx)
    have b1 : Nop n u x ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
    have b2 : ‖fderiv ℝ (Nop n u) x‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a2 2
    linarith
  have hint : IntegrableOn (fun x => Nop n u x ^ 2 + ‖fderiv ℝ (Nop n u) x‖ ^ 2)
      (ball (0 : E3) (3 * rb)) := by
    refine Integrable.mono' hci (hm1.add hm2) ?_
    refine (ae_restrict_mem measurableSet_ball).mono fun x hx => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact hpt x hx
  have hsu := HC n hn hnn t2 t3 t4 f hfs f0 (by rw [hNeq]; exact hdiff) (by rw [hNeq]; exact hint)
  rw [hNeq] at hsu
  -- the right-hand side
  have hR : ∫ x in ball (0 : E3) (3 * rb), (Nop n u x ^ 2 + ‖fderiv ℝ (Nop n u) x‖ ^ 2) ≤
      2 * W * A ^ 2 := by
    have h1 := setIntegral_mono_on hint hci measurableSet_ball hpt
    rw [setIntegral_const, smul_eq_mul, ← hW] at h1
    linarith
  have hR2 : Real.sqrt (∫ x in ball (0 : E3) (3 * rb),
      (Nop n u x ^ 2 + ‖fderiv ℝ (Nop n u) x‖ ^ 2)) ≤ Real.sqrt (2 * W) * A := by
    refine (Real.sqrt_le_sqrt hR).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hA0]
  -- the left-hand side
  have cu : Continuous fun x => u x ^ 2 := hu.continuous.pow 2
  have cf : Continuous fun x => |𝒩.M 0| ^ 2 * f x ^ 2 :=
    continuous_const.mul (hfs.continuous.pow 2)
  have iu : IntegrableOn (fun x => u x ^ 2) (ball (0 : E3) (2 * rb)) :=
    (cu.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) (2 * rb))).mono_set
      ball_subset_closedBall
  have if' : IntegrableOn (fun x => |𝒩.M 0| ^ 2 * f x ^ 2) (ball (0 : E3) (2 * rb)) :=
    (cf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) (2 * rb))).mono_set
      ball_subset_closedBall
  have hL : ∫ x in ball (0 : E3) (2 * rb), u x ^ 2 ≤
      |𝒩.M 0| ^ 2 * ∫ x in ball (0 : E3) (2 * rb), f x ^ 2 := by
    have h1 := setIntegral_mono_on iu if' measurableSet_ball (fun x _ => by
      have hp := hn.nic.pos x
      have hle : n x ≤ |𝒩.M 0| := (hn.nic.le x).trans (le_abs_self _)
      have e : u x = f x * n x := by rw [hfx]; field_simp
      show u x ^ 2 ≤ |𝒩.M 0| ^ 2 * f x ^ 2
      rw [e, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hle 2) (sq_nonneg _))
    rwa [integral_const_mul] at h1
  have hL2 : Real.sqrt (∫ x in ball (0 : E3) (2 * rb), u x ^ 2) ≤
      |𝒩.M 0| * Real.sqrt (∫ x in ball (0 : E3) (2 * rb), f x ^ 2) := by
    refine (Real.sqrt_le_sqrt hL).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm]
  have h7 : C * Real.sqrt (∫ x in ball (0 : E3) (3 * rb),
      (Nop n u x ^ 2 + ‖fderiv ℝ (Nop n u) x‖ ^ 2)) ≤ C * (Real.sqrt (2 * W) * A) :=
    mul_le_mul_of_nonneg_left hR2 hC
  have h8 := mul_le_mul_of_nonneg_left (hsu.trans h7) hm
  refine hL2.trans (h8.trans (le_of_eq ?_))
  ring

end PaperVerify.IM3

#print axioms PaperVerify.IM3.NgS_eq
#print axioms PaperVerify.IM3.suLocal_of
