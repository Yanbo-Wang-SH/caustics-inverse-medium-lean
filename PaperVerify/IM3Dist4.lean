import PaperVerify.IM3Dist3
import PaperVerify.IM3StripSU2
import PaperVerify.PDE.Divergence

/-!
# From the distance kernel of [SU04] to an integral over directions, part 4: the two changes of variables

`NgK n r f x = (det g(x))^{-1/2} ∫_{B_r} f(y) ρ(x,y)^{1-3} |det ∂²(ρ²/2)/∂x∂y| dy` (`g = n²dx²`, `det g = n⁶`):
the kernel representation of the normal operator `N_g` on functions from Section 7 of [SU04], where
`ρ = rhoS n r` is the distance function on `B̄_r` (`IM3Dist2`).

* `Sv n r x = {v ≠ 0 : |expS n x v| < r}`; `expS n x` maps it bijectively onto `B_r ∖ {x}` (`Sv_image`, `Sv_inj`);
* `NgK_eq_v`: the change of variables `y = expS n x v` (`integral_image_eq_integral_abs_det_fderiv_smul` of
  Mathlib) and `Mk_det`: `NgK n r f x = ∫_{Sv} f(expS v) n(expS v)² |v|⁻² dv`;
* `radInt_eq_Jr`: the radial integral in the direction `w` equals the integral `Jr` over a half ray;
* **`NgK_eq`**: `NgK n r f x = ½ NgS n r f x` (`|x| < r`, `f` continuous, any radius `r > 0`). Polar
  coordinates are `PDE.polar_integral`. The factor `½` arises because `NgS` integrates over the whole geodesic
  segment and the kernel formula only over a half ray (symmetry `θ ↦ −θ`: `IM8.sphRot_mp`).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Asymptotics
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The kernel representation of Section 7 of [SU04] (on functions) -/
noncomputable def NgK (n : E3 → ℝ) (r : ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  (n x ^ 3)⁻¹ * ∫ y in ball (0 : E3) r, f y * (rhoS n r x y ^ 2)⁻¹ * |(Mk n r x y).det|

/-- The set of parameters of ray segments inside the ball -/
def Sv (n : E3 → ℝ) (r : ℝ) (x : E3) : Set E3 := {v | v ≠ 0 ∧ ‖expS n x v‖ < r}

/-- The set of parameters of the ray in the direction `w` inside `B_r` -/
def Tr (n : E3 → ℝ) (r : ℝ) (x w : E3) : Set ℝ := {σ | ‖(traj n (x, n x • w) σ).1‖ < r}

/-- The integrand `f(X(σ)) n(X(σ))²` -/
noncomputable def kr (n f : E3 → ℝ) (x w : E3) (σ : ℝ) : ℝ :=
  f (traj n (x, n x • w) σ).1 * n (traj n (x, n x • w) σ).1 ^ 2

/-- The integral over a half ray -/
noncomputable def Jr (n : E3 → ℝ) (r : ℝ) (f : E3 → ℝ) (x w : E3) : ℝ :=
  ∫ σ in Ioi (0:ℝ) ∩ Tr n r x w, kr n f x w σ

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {r : ℝ}

lemma Sv_sub (hn : 𝒩.mem n) {x : E3} (hx : ‖x‖ ≤ r) :
    Sv n r x ⊆ ball (0:E3) (Rv 𝒩 r) := fun v hv =>
  mem_ball_zero_iff.2 (seg_bd hn hv.1 (seg_in hn hx hv.2.le))

lemma Sv_open (hn : 𝒩.mem n) (r : ℝ) (x : E3) : IsOpen (Sv n r x) := by
  have e : Sv n r x = expS n x ⁻¹' ball (0:E3) r ∩ {0}ᶜ := by
    ext v
    constructor
    · intro h
      exact ⟨mem_ball_zero_iff.2 h.2, h.1⟩
    · rintro ⟨h2, h3⟩
      exact ⟨h3, mem_ball_zero_iff.1 h2⟩
  rw [e]
  exact (isOpen_ball.preimage (expS_cont hn x)).inter isOpen_compl_singleton

lemma Sv_image (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x : E3}
    (hx : ‖x‖ ≤ r) : expS n x '' Sv n r x = ball (0:E3) r \ {x} := by
  ext y
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨mem_ball_zero_iff.2 hv.2, no_loop hn hs hr0 hx hv.1 (seg_in hn hx hv.2.le)⟩
  · rintro ⟨hy, hyx⟩
    have hy' := mem_ball_zero_iff.1 hy
    obtain ⟨h1, h2, -⟩ := vS_spec hs hx hy'.le hyx
    exact ⟨vS n r x y, ⟨h1, by rw [h2]; exact hy'⟩, h2⟩

lemma Sv_inj (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x : E3}
    (hx : ‖x‖ ≤ r) : InjOn (expS n x) (Sv n r x) := by
  intro v hv w hw h
  calc v = vS n r x (expS n x v) := (vS_eq hn hs hr0 hx hv.1 hv.2.le).symm
    _ = vS n r x (expS n x w) := by rw [h]
    _ = w := vS_eq hn hs hr0 hx hw.1 hw.2.le

set_option maxHeartbeats 800000 in
/-- The change of variables `y = expS n x v` -/
theorem NgK_eq_v (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x : E3}
    (hx : ‖x‖ < r) (f : E3 → ℝ) :
    NgK n r f x = ∫ v in Sv n r x, f (expS n x v) * n (expS n x v) ^ 2 * (‖v‖ ^ 2)⁻¹ := by
  have hSm := (Sv_open hn r x).measurableSet
  have h1 : ∫ y in ball (0:E3) r, f y * (rhoS n r x y ^ 2)⁻¹ * |(Mk n r x y).det| =
      ∫ y in ball (0:E3) r \ {x}, f y * (rhoS n r x y ^ 2)⁻¹ * |(Mk n r x y).det| :=
    setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton x)).symm
  have h2 := integral_image_eq_integral_abs_det_fderiv_smul volume hSm
    (f' := fun v => fderiv ℝ (expS n x) v)
    (fun v hv => (Mk_det hn hs hr0 hx hv.1 hv.2).1.hasFDerivWithinAt)
    (Sv_inj hn hs hr0 hx.le) (fun y => f y * (rhoS n r x y ^ 2)⁻¹ * |(Mk n r x y).det|)
  rw [Sv_image hn hs hr0 hx.le] at h2
  rw [NgK, h1, h2, ← integral_const_mul]
  refine setIntegral_congr_fun hSm fun v hv => ?_
  have key := (Mk_det hn hs hr0 hx hv.1 hv.2).2
  have hρ : rhoS n r x (expS n x v) = tauS n x v := by
    rw [rhoS, vS_eq hn hs hr0 hx.le hv.1 hv.2.le]
  have hτ := (tauS_pos hn x hv.1).ne'
  have hnx := (hn.nic.pos x).ne'
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv.1
  show (n x ^ 3)⁻¹ * (|(fderiv ℝ (expS n x) v).det| •
      (f (expS n x v) * (rhoS n r x (expS n x v) ^ 2)⁻¹ * |(Mk n r x (expS n x v)).det|)) =
    f (expS n x v) * n (expS n x v) ^ 2 * (‖v‖ ^ 2)⁻¹
  rw [hρ, smul_eq_mul]
  calc _ = (n x ^ 3)⁻¹ * (f (expS n x v) * (tauS n x v ^ 2)⁻¹ *
        (|(fderiv ℝ (expS n x) v).det| * |(Mk n r x (expS n x v)).det|)) := by ring
    _ = _ := by
      rw [key]
      field_simp

/-- The integrand in the variable `v` is integrable -/
lemma hv_int (hn : 𝒩.mem n) (hr0 : 0 < r) {x : E3}
    (hx : ‖x‖ < r) {f : E3 → ℝ} (hf : Continuous f) :
    IntegrableOn (fun v => f (expS n x v) * n (expS n x v) ^ 2 * (‖v‖ ^ 2)⁻¹) (Sv n r x) := by
  have hSo := Sv_open hn r x
  have hSs : Sv n r x ⊆ ball (0:E3) (Rv 𝒩 r) := Sv_sub hn hx.le
  have hec : ContinuousOn (expS n x) (Sv n r x) := (expS_cont hn x).continuousOn
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0:E3) r).exists_bound_of_continuousOn hf.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp [hr0.le]))
  have hm := abs_nonneg (𝒩.M 0)
  have h3 : Module.finrank ℝ E3 = 3 := by simp
  have hdom : IntegrableOn (fun v : E3 => B * |𝒩.M 0| ^ 2 * (‖v‖ ^ 2)⁻¹) (ball (0:E3) (Rv 𝒩 r)) := by
    have h1 : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) •
        (B * |𝒩.M 0| ^ 2 * (y ^ 2)⁻¹)) (Ioo 0 (Rv 𝒩 r)) := by
      have hc : IntegrableOn (fun _ : ℝ => B * |𝒩.M 0| ^ 2) (Ioo 0 (Rv 𝒩 r)) :=
        (continuous_const.integrableOn_Icc (a := (0:ℝ)) (b := Rv 𝒩 r)).mono_set
          Ioo_subset_Icc_self
      refine hc.congr_fun (fun y hy => ?_) measurableSet_Ioo
      have hy0 : y ≠ 0 := hy.1.ne'
      rw [h3, smul_eq_mul]
      show B * |𝒩.M 0| ^ 2 = y ^ 2 * (B * |𝒩.M 0| ^ 2 * (y ^ 2)⁻¹)
      field_simp
    exact (integrableOn_fun_norm_addHaar (μ := (volume : Measure E3))
      (f := fun y : ℝ => B * |𝒩.M 0| ^ 2 * (y ^ 2)⁻¹)).2 h1
  refine Integrable.mono' (hdom.mono_set hSs) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ hSo.measurableSet
    refine ((hf.comp_continuousOn hec).mul ((hn.nic.cont.comp_continuousOn hec).pow 2)).mul ?_
    exact ((continuous_norm.pow 2).continuousOn).inv₀ fun v hv =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 hv.1)
  · refine (ae_restrict_mem hSo.measurableSet).mono fun v hv => ?_
    have h1 : ‖f (expS n x v)‖ ≤ B := hB _ (mem_closedBall_zero_iff.2 hv.2.le)
    have h2 : n (expS n x v) ^ 2 ≤ |𝒩.M 0| ^ 2 :=
      pow_le_pow_left₀ (hn.nic.pos _).le ((hn.nic.le _).trans (le_abs_self _)) 2
    have h4 : (0:ℝ) ≤ (‖v‖ ^ 2)⁻¹ := by positivity
    have e2 : ‖n (expS n x v) ^ 2‖ = n (expS n x v) ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
    have e3 : ‖(‖v‖ ^ 2)⁻¹‖ = (‖v‖ ^ 2)⁻¹ := Real.norm_of_nonneg h4
    rw [norm_mul, norm_mul, e2, e3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (sq_nonneg _) hB0) h4

lemma traj_negS (hn : 𝒩.mem n) (x w : E3) (σ : ℝ) :
    (traj n (x, n x • (-w)) σ).1 = (traj n (x, n x • w) (-σ)).1 := by
  obtain ⟨hz, hz0⟩ := traj_spec hn.nic (x, n x • w)
  have h := traj_eq hn.nic hz.rev
  simp only [neg_zero, hz0] at h
  rw [smul_neg, h]

lemma expS_unit (hn : 𝒩.mem n) (x : E3) {w : E3} (hw : ‖w‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    expS n x (s • w) = (traj n (x, n x • w) s).1 := by
  rw [expS_smul hn x w hs, hw, inv_one, one_smul, mul_one]

lemma Tr_meas (hn : 𝒩.mem n) (r : ℝ) (x w : E3) : MeasurableSet (Tr n r x w) :=
  (isOpen_lt (traj_spec hn.nic (x, n x • w)).1.cont.fst.norm continuous_const).measurableSet

lemma Tr_bound (hn : 𝒩.mem n) {x : E3} (hx : ‖x‖ ≤ r) {w : E3}
    (hw : ‖w‖ = 1) : Tr n r x w ⊆ Ioo (-Rv 𝒩 r) (Rv 𝒩 r) := by
  intro σ hσ
  have key : ∀ w : E3, ‖w‖ = 1 → ∀ s : ℝ, 0 < s → ‖(traj n (x, n x • w) s).1‖ < r → s < Rv 𝒩 r := by
    intro w hw s hs h
    have hnorm : ‖s • w‖ = s := by rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos hs]
    have hv : s • w ≠ 0 := by rw [← norm_pos_iff, hnorm]; exact hs
    have h1 : s • w ∈ Sv n r x := ⟨hv, by rw [expS_unit hn x hw hs.le]; exact h⟩
    have h2 := mem_ball_zero_iff.1 (Sv_sub hn hx h1)
    rwa [hnorm] at h2
  rw [Tr, mem_setOf_eq] at hσ
  have hRv : 0 < Rv 𝒩 r := by
    have := 𝒩.μ_pos
    unfold Rv; positivity
  constructor
  · by_contra hc
    push Not at hc
    have h3 := key (-w) (by rw [norm_neg]; exact hw) (-σ) (by linarith)
      (by rw [traj_negS hn, neg_neg]; exact hσ)
    linarith
  · by_contra hc
    push Not at hc
    have h3 := key w hw σ (by linarith) hσ
    linarith

/-- The radial integral equals the integral over a half ray -/
lemma radInt_eq_Jr (hn : 𝒩.mem n) (x : E3) (f : E3 → ℝ) {w : E3} (hw : ‖w‖ = 1) :
    PDE.radInt ((Sv n r x).indicator fun v => f (expS n x v) * n (expS n x v) ^ 2 * (‖v‖ ^ 2)⁻¹)
      w = Jr n r f x w := by
  have hTm := Tr_meas hn r x w
  have h3 : Module.finrank ℝ E3 = 3 := by simp
  rw [PDE.radInt, Jr, ← setIntegral_indicator hTm]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0:ℝ) < s := hs
  have he := expS_unit hn x hw hs0.le
  have hnorm : ‖s • w‖ = s := by rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos hs0]
  have hv : s • w ≠ 0 := by rw [← norm_pos_iff, hnorm]; exact hs0
  show s ^ (Module.finrank ℝ E3 - 1) * (Sv n r x).indicator
      (fun v => f (expS n x v) * n (expS n x v) ^ 2 * (‖v‖ ^ 2)⁻¹) (s • w) =
    (Tr n r x w).indicator (kr n f x w) s
  by_cases hT : s ∈ Tr n r x w
  · have hS : s • w ∈ Sv n r x := ⟨hv, by rw [he]; exact hT⟩
    rw [indicator_of_mem hS, indicator_of_mem hT, he, hnorm, h3]
    show s ^ 2 * (f (traj n (x, n x • w) s).1 * n (traj n (x, n x • w) s).1 ^ 2 * (s ^ 2)⁻¹) =
      f (traj n (x, n x • w) s).1 * n (traj n (x, n x • w) s).1 ^ 2
    have hs1 : s ≠ 0 := hs0.ne'
    field_simp
  · have hS : s • w ∉ Sv n r x := fun h => hT (by have := h.2; rwa [he] at this)
    rw [indicator_of_notMem hS, indicator_of_notMem hT, mul_zero]

set_option maxHeartbeats 1600000 in
/-- **The kernel form is one half of the form with an integral over directions** -/
theorem NgK_eq (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x : E3}
    (hx : ‖x‖ < r) {f : E3 → ℝ} (hf : Continuous f) : NgK n r f x = 1 / 2 * NgS n r f x := by
  have hSm := (Sv_open hn r x).measurableSet
  obtain ⟨g, hgd⟩ : ∃ g : E3 → ℝ, g = (Sv n r x).indicator
      fun v => f (expS n x v) * n (expS n x v) ^ 2 * (‖v‖ ^ 2)⁻¹ := ⟨_, rfl⟩
  have hgi : Integrable g := by
    rw [hgd]; exact (integrable_indicator_iff hSm).2 (hv_int hn hr0 hx hf)
  obtain ⟨hJi0, hpol⟩ := PDE.polar_integral (volume : Measure E3) hgi
  have hrad : ∀ θ : S2, PDE.radInt g (θ : E3) = Jr n r f x (θ : E3) := fun θ => by
    rw [hgd]; exact radInt_eq_Jr hn x f (mem_sphere_zero_iff_norm.1 θ.2)
  have hJi : Integrable (fun θ : S2 => Jr n r f x (θ : E3)) sigma2 :=
    hJi0.congr (Eventually.of_forall hrad)
  have hK : NgK n r f x = ∫ θ : S2, Jr n r f x (θ : E3) ∂sigma2 := by
    rw [NgK_eq_v hn hs hr0 hx f, ← integral_indicator hSm, ← hgd, hpol]
    exact integral_congr_ae (Eventually.of_forall hrad)
  -- split the whole segment into two half rays
  have hN : ∀ θ : S2, (∫ σ in Tr n r x (θ : E3), kr n f x (θ : E3) σ) =
      Jr n r f x (θ : E3) + Jr n r f x (-(θ : E3)) := by
    intro θ
    have hθ : ‖(θ : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
    obtain ⟨hz, -⟩ := traj_spec hn.nic (x, n x • (θ : E3))
    have hTm := Tr_meas hn r x (θ : E3)
    have hTm' := Tr_meas hn r x (-(θ : E3))
    have hkc : Continuous (kr n f x (θ : E3)) :=
      (hf.comp hz.cont.fst).mul ((hn.nic.cont.comp hz.cont.fst).pow 2)
    have hint : IntegrableOn (kr n f x (θ : E3)) (Tr n r x (θ : E3)) :=
      (hkc.integrableOn_Icc (a := -Rv 𝒩 r) (b := Rv 𝒩 r)).mono_set
        ((Tr_bound hn hx.le hθ).trans Ioo_subset_Icc_self)
    have h1 := integral_inter_add_sdiff (measurableSet_Ioi (a := (0:ℝ))) hint
    have h2 : ∫ σ in Tr n r x (θ : E3) \ Ioi 0, kr n f x (θ : E3) σ =
        Jr n r f x (-(θ : E3)) := by
      have e1 : Tr n r x (θ : E3) \ Ioi (0:ℝ) = Iic 0 ∩ Tr n r x (θ : E3) := by
        ext σ
        simp only [Set.mem_sdiff, mem_Ioi, not_lt, mem_inter_iff, mem_Iic]
        exact and_comm
      rw [e1, ← setIntegral_indicator hTm, Jr, ← setIntegral_indicator hTm']
      have h3 := integral_comp_neg_Ioi (0:ℝ) ((Tr n r x (θ : E3)).indicator (kr n f x (θ : E3)))
      rw [neg_zero] at h3
      rw [← h3]
      refine setIntegral_congr_fun measurableSet_Ioi fun σ _ => ?_
      show (Tr n r x (θ : E3)).indicator (kr n f x (θ : E3)) (-σ) =
        (Tr n r x (-(θ : E3))).indicator (kr n f x (-(θ : E3))) σ
      have e2 : (traj n (x, n x • (-(θ : E3))) σ).1 = (traj n (x, n x • (θ : E3)) (-σ)).1 :=
        traj_negS hn x θ σ
      by_cases hT : -σ ∈ Tr n r x (θ : E3)
      · have hT' : σ ∈ Tr n r x (-(θ : E3)) := by
          rw [Tr, mem_setOf_eq, e2]; exact hT
        rw [indicator_of_mem hT, indicator_of_mem hT']
        show f (traj n (x, n x • (θ : E3)) (-σ)).1 * n (traj n (x, n x • (θ : E3)) (-σ)).1 ^ 2 =
          f (traj n (x, n x • (-(θ : E3))) σ).1 * n (traj n (x, n x • (-(θ : E3))) σ).1 ^ 2
        rw [e2]
      · have hT' : σ ∉ Tr n r x (-(θ : E3)) := fun h => hT (by
          rw [Tr, mem_setOf_eq, e2] at h; exact h)
        rw [indicator_of_notMem hT, indicator_of_notMem hT']
    rw [← h1, h2, inter_comm]
    rfl
  have hNg : NgS n r f x = ∫ θ : S2, (Jr n r f x (θ : E3) + Jr n r f x (-(θ : E3))) ∂sigma2 := by
    show (∫ θ : S2, (∫ σ in Tr n r x (θ : E3), kr n f x (θ : E3) σ) ∂sigma2) = _
    exact integral_congr_ae (Eventually.of_forall fun θ => hN θ)
  -- `θ ↦ −θ` preserves the surface measure
  obtain ⟨R, hRd⟩ : ∃ R : E3 ≃ₗᵢ[ℝ] E3, R = LinearIsometryEquiv.neg ℝ := ⟨_, rfl⟩
  have hmp := IM8.sphRot_mp R
  have hJn : (fun θ : S2 => Jr n r f x (-(θ : E3))) =
      fun θ : S2 => (fun η : S2 => Jr n r f x (η : E3)) (IM8.sphRot R θ) := by
    funext θ
    show Jr n r f x (-(θ : E3)) = Jr n r f x ((IM8.sphRot R θ : S2) : E3)
    rw [IM8.sphRot_val, hRd, LinearIsometryEquiv.coe_neg]
  have hJi' : Integrable (fun θ : S2 => Jr n r f x (-(θ : E3))) sigma2 := by
    rw [hJn]
    exact (hmp.integrable_comp_emb (IM8.sphRot R).measurableEmbedding).2 hJi
  have hJe : ∫ θ : S2, Jr n r f x (-(θ : E3)) ∂sigma2 = ∫ θ : S2, Jr n r f x (θ : E3) ∂sigma2 := by
    rw [hJn]
    exact hmp.integral_comp' (fun η : S2 => Jr n r f x (η : E3))
  rw [hNg, integral_add hJi hJi', hJe, hK]
  ring

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.NgK_eq_v
#print axioms PaperVerify.IM3.NgK_eq
