import PaperVerify.IM3Simp3

/-!
# Smoothness of the exponential map, for any starting point and any size of `v`

`IM3Simp2.FS_exists` gives a smooth representative of `expS n x` only for `|x| ≤ 1` and `|v| ≤ 1` (there the
derivative bounds also have to be uniform on the class). Here the radius of the cutoff is a parameter and only
smoothness is needed:

* `expS_rep`: for all `x` and `R ≥ 0`, `expS n x` has a smooth representative on `|v| ≤ R`;
* `expS_smoothAt`: `expS n x` is smooth at every point; `expS_cont`;
* `expS_fderiv0`: `D(expS n x)(0) = n(x)·I` (from `expS_quad`);
* `exp_inv0`: a local inverse `g` of `expS n x` near `0`: `g x = 0`, `g` is continuous at `x`, and
  `expS n x (g y) = y` near `x`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Asymptotics
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

section

variable {𝒩 : CausticClass} {n : E3 → ℝ}

/-- A cutoff whose radius is a parameter -/
noncomputable def cutG (ϱ : ℝ) (hϱ : 0 < ϱ) : ContDiffBump (0 : E9) :=
  ⟨ϱ, ϱ + 1, hϱ, by linarith⟩

/-- The truncated vector field `(0, (π, |v|² n∇n(y)))` with cutoff radius `ϱ` -/
noncomputable def VG (ϱ : ℝ) (hϱ : 0 < ϱ) (n : E3 → ℝ) (q : E9) : E9 :=
  cutG ϱ hϱ q • (((0 : E3), (q.2.2, ‖q.1‖ ^ 2 • GF n q.2.1)) : E9)

lemma VG_smooth (hn : 𝒩.mem n) {ϱ : ℝ} (hϱ : 0 < ϱ) : ContDiff ℝ ∞ (VG ϱ hϱ n) :=
  (cutG ϱ hϱ).contDiff.smul (contDiff_const.prodMk ((contDiff_snd.comp contDiff_snd).prodMk
    (((contDiff_norm_sq ℝ).comp contDiff_fst).smul
      ((GF_smooth hn.nic).comp (contDiff_fst.comp contDiff_snd)))))

lemma VG_hcs {ϱ : ℝ} (hϱ : 0 < ϱ) (n : E3 → ℝ) : HasCompactSupport (VG ϱ hϱ n) :=
  (cutG ϱ hϱ).hasCompactSupport.smul_right

lemma flowG_exists (hn : 𝒩.mem n) {ϱ : ℝ} (hϱ : 0 < ϱ) : ∃ ψ : ℝ → E9 → E9, (∀ q, ψ 0 q = q) ∧
    ∀ q t, HasDerivAt (fun t => ψ t q) (VG ϱ hϱ n (ψ t q)) t := by
  obtain ⟨K, hK⟩ := (VG_smooth hn hϱ).lipschitzWith_of_hasCompactSupport (VG_hcs hϱ n) (by simp)
  choose z hz h0 using fun q => global_sol hK q
  exact ⟨fun t q => z q t, h0, fun q t => hz q t⟩

lemma traj_x_bd (hn : 𝒩.mem n) {x p : E3} (hp : ‖p‖ = n x) (σ : ℝ) :
    ‖(traj n (x, p) σ).1 - x‖ ≤ |𝒩.M 0| * |σ| := by
  obtain ⟨hT, hi⟩ := traj_spec hn.nic (x, p)
  have he : ∀ s, ‖(traj n (x, p) s).2‖ = n (traj n (x, p) s).1 :=
    hT.energy hn.nic (s := 0) (by rw [hi]; exact hp)
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => (traj n (x, p) s).1) (C := |𝒩.M 0|)
    (fun s _ => (hT.d1 s).hasDerivWithinAt)
    (fun s _ => by rw [he]; exact (hn.nic.le _).trans (le_abs_self _)) (mem_univ (0:ℝ))
    (mem_univ σ)
  rw [hi, sub_zero, Real.norm_eq_abs] at h
  exact h

set_option maxHeartbeats 800000 in
/-- The time-1 map of the flow gives `expS` -/
lemma flowG_eq (hn : 𝒩.mem n) {ϱ : ℝ} (hϱ : 0 < ϱ) {ψ : ℝ → E9 → E9} (h0 : ∀ q, ψ 0 q = q)
    (hd : ∀ q t, HasDerivAt (fun t => ψ t q) (VG ϱ hϱ n (ψ t q)) t) {x v : E3} {R : ℝ}
    (hv : ‖v‖ ≤ R) (hR : R + ‖x‖ + |𝒩.M 0| * R ≤ ϱ) :
    (ψ 1 ((v, (x, n x • v)) : E9)).2.1 = expS n x v := by
  obtain ⟨K, hK⟩ := (VG_smooth hn hϱ).lipschitzWith_of_hasCompactSupport (VG_hcs hϱ n) (by simp)
  have hm := abs_nonneg (𝒩.M 0)
  have hR0 : 0 ≤ R := (norm_nonneg v).trans hv
  by_cases hv0 : v = 0
  · have hu := ODE.sol_unique hK (T := 1) (f := fun t => ψ t ((v, (x, n x • v)) : E9))
      (g := fun _ : ℝ => ((v, (x, n x • v)) : E9))
      (fun t _ => (hd _ t).continuousAt.continuousWithinAt) (fun t _ => (hd _ t).hasDerivWithinAt)
      continuousOn_const (fun t _ => by
        have e : VG ϱ hϱ n ((v, (x, n x • v)) : E9) = 0 := by
          rw [hv0]; simp [VG]
        rw [e]
        exact (hasDerivAt_const t _).hasDerivWithinAt) (by simp [h0]) 1 ⟨zero_le_one, le_rfl⟩
    have hu' : ψ 1 ((v, (x, n x • v)) : E9) = (v, (x, n x • v)) := hu
    rw [hu', hv0, expS_zero hn]
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  obtain ⟨ph, hph⟩ : ∃ ph, ph = n x • (‖v‖⁻¹ • v) := ⟨_, rfl⟩
  have hp : ‖ph‖ = n x := by rw [hph]; exact dir_norm hn x hv0
  obtain ⟨hT, hi⟩ := traj_spec hn.nic (x, ph)
  have he : ∀ s, ‖(traj n (x, ph) s).2‖ = n (traj n (x, ph) s).1 :=
    hT.energy hn.nic (s := 0) (by rw [hi]; exact hp)
  have e0 : ‖v‖ • ph = n x • v := by
    rw [hph, smul_smul, smul_smul]
    congr 1
    field_simp
  have hc : ∀ t, HasDerivAt
      (fun t : ℝ => ((v, ((traj n (x, ph) (t * ‖v‖)).1, ‖v‖ • (traj n (x, ph) (t * ‖v‖)).2)) : E9))
      (((0 : E3), (‖v‖ • (traj n (x, ph) (t * ‖v‖)).2,
        ‖v‖ • (‖v‖ • GF n (traj n (x, ph) (t * ‖v‖)).1))) : E9) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => t * ‖v‖) ‖v‖ t := by
      simpa using (hasDerivAt_id t).mul_const ‖v‖
    have d1 : HasDerivAt (fun t : ℝ => (traj n (x, ph) (t * ‖v‖)).1)
        (‖v‖ • (traj n (x, ph) (t * ‖v‖)).2) t := (hT.d1 _).scomp t h1
    have d2 : HasDerivAt (fun t : ℝ => (traj n (x, ph) (t * ‖v‖)).2)
        (‖v‖ • GF n (traj n (x, ph) (t * ‖v‖)).1) t := (hT.d2 _).scomp t h1
    exact (hasDerivAt_const t v).prodMk (d1.prodMk (d2.const_smul ‖v‖))
  have hu := ODE.sol_unique hK (T := 1) (f := fun t => ψ t ((v, (x, n x • v)) : E9))
    (g := fun t : ℝ =>
      ((v, ((traj n (x, ph) (t * ‖v‖)).1, ‖v‖ • (traj n (x, ph) (t * ‖v‖)).2)) : E9))
    (fun t _ => (hd _ t).continuousAt.continuousWithinAt) (fun t _ => (hd _ t).hasDerivWithinAt)
    (fun t _ => (hc t).continuousAt.continuousWithinAt) (fun t ht => ?_)
    (by simp [h0, hi, e0]) 1 ⟨zero_le_one, le_rfl⟩
  · have hu' : ψ 1 ((v, (x, n x • v)) : E9) =
        (v, ((traj n (x, ph) (1 * ‖v‖)).1, ‖v‖ • (traj n (x, ph) (1 * ‖v‖)).2)) := hu
    rw [hu', one_mul, expS, ← hph]
  · have hσ0 : 0 ≤ t * ‖v‖ := mul_nonneg ht.1 (norm_nonneg _)
    have hσ1 : t * ‖v‖ ≤ R := by
      have h5 : t * ‖v‖ ≤ 1 * R := mul_le_mul ht.2.le hv (norm_nonneg _) zero_le_one
      linarith
    have hx1 : ‖(traj n (x, ph) (t * ‖v‖)).1‖ ≤ ‖x‖ + |𝒩.M 0| * R := by
      have h6 := traj_x_bd hn hp (t * ‖v‖)
      rw [abs_of_nonneg hσ0] at h6
      have h7 := norm_le_norm_add_norm_sub' (traj n (x, ph) (t * ‖v‖)).1 x
      have h8 := mul_le_mul_of_nonneg_left hσ1 hm
      linarith
    have hp1 : ‖‖v‖ • (traj n (x, ph) (t * ‖v‖)).2‖ ≤ |𝒩.M 0| * R := by
      rw [norm_smul, norm_norm, he, mul_comm]
      exact mul_le_mul ((hn.nic.le _).trans (le_abs_self _)) hv (norm_nonneg _) hm
    have hMR : 0 ≤ |𝒩.M 0| * R := mul_nonneg hm hR0
    have h3 : cutG ϱ hϱ ((v, ((traj n (x, ph) (t * ‖v‖)).1,
        ‖v‖ • (traj n (x, ph) (t * ‖v‖)).2)) : E9) = 1 := by
      refine (cutG ϱ hϱ).one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
      have hnx := norm_nonneg x
      exact max_le (by show ‖v‖ ≤ ϱ; linarith) (max_le (by show _ ≤ ϱ; linarith)
        (by show _ ≤ ϱ; linarith))
    convert (hc t).hasDerivWithinAt using 1
    simp only [VG, h3, one_smul]
    rw [smul_smul, ← sq]

/-- A smooth representative of `expS n x` on `|v| ≤ R` -/
theorem expS_rep (hn : 𝒩.mem n) (x : E3) {R : ℝ} (hR : 0 ≤ R) :
    ∃ G : E3 → E3, ContDiff ℝ ∞ G ∧ ∀ v, ‖v‖ ≤ R → G v = expS n x v := by
  obtain ⟨ϱ, hϱd⟩ : ∃ ϱ : ℝ, ϱ = R + ‖x‖ + |𝒩.M 0| * R + 1 := ⟨_, rfl⟩
  have hϱ : 0 < ϱ := by
    have := norm_nonneg x
    have := mul_nonneg (abs_nonneg (𝒩.M 0)) hR
    rw [hϱd]; linarith
  obtain ⟨ψ, h0, hd⟩ := flowG_exists hn hϱ
  have hsm : ContDiff ℝ ∞ (ψ 1) := contDiff_infty.2 fun k =>
    ODE.flow_contDiff k ((VG_smooth hn hϱ).of_le (by exact_mod_cast le_top)) (VG_hcs hϱ n)
      zero_le_one h0 (fun q => continuous_iff_continuousAt.2 fun t => (hd q t).continuousAt)
      (fun q t _ => (hd q t).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have hin : ContDiff ℝ ∞ fun v : E3 => ((v, (x, n x • v)) : E9) :=
    contDiff_id.prodMk (contDiff_const.prodMk (contDiff_const_smul (n x)))
  refine ⟨fun v => (ψ 1 ((v, (x, n x • v)) : E9)).2.1,
    contDiff_fst.comp (contDiff_snd.comp (hsm.comp hin)), fun v hv => ?_⟩
  exact flowG_eq hn hϱ h0 hd hv (by rw [hϱd]; linarith)

lemma expS_smoothAt (hn : 𝒩.mem n) (x v : E3) : ContDiffAt ℝ ∞ (expS n x) v := by
  obtain ⟨G, hGs, hGe⟩ := expS_rep hn x (R := ‖v‖ + 1) (by positivity)
  have hev : expS n x =ᶠ[𝓝 v] G := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖v‖ < ‖v‖ + 1 by linarith)] with w hw
    exact (hGe w (le_of_lt hw)).symm
  exact hGs.contDiffAt.congr_of_eventuallyEq hev

lemma expS_cont (hn : 𝒩.mem n) (x : E3) : Continuous (expS n x) :=
  continuous_iff_continuousAt.2 fun v => (expS_smoothAt hn x v).continuousAt

/-- `D(expS n x)(0) = n(x)·I` -/
lemma expS_fderiv0 (hn : 𝒩.mem n) (x : E3) :
    HasFDerivAt (expS n x) (n x • ContinuousLinearMap.id ℝ E3) 0 := by
  rw [hasFDerivAt_iff_isLittleO]
  have hO : (fun v => expS n x v - expS n x 0 - (n x • ContinuousLinearMap.id ℝ E3) (v - 0))
      =O[𝓝 (0:E3)] fun v => ‖v - 0‖ ^ 2 := by
    refine IsBigO.of_bound (cG 𝒩 0) (Eventually.of_forall fun v => ?_)
    rw [expS_zero hn, sub_zero, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 2)]
    exact expS_quad hn x v
  exact hO.trans_isLittleO (isLittleO_pow_sub_sub (0:E3) one_lt_two)

/-- The local inverse near `0` -/
theorem exp_inv0 (hn : 𝒩.mem n) (x : E3) : ∃ g : E3 → E3, ContinuousAt g x ∧ g x = 0 ∧
    ∀ᶠ y in 𝓝 x, expS n x (g y) = y := by
  have hnx := hn.nic.pos x
  have hinj : Function.Injective
      ((n x • ContinuousLinearMap.id ℝ E3 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) := by
    intro a b hab
    have h1 : n x • a = n x • b := hab
    exact smul_right_injective E3 hnx.ne' h1
  obtain ⟨A, hAd⟩ : ∃ A : E3 ≃L[ℝ] E3, A = (LinearEquiv.ofInjectiveEndo
      ((n x • ContinuousLinearMap.id ℝ E3 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)
      hinj).toContinuousLinearEquiv := ⟨_, rfl⟩
  have hA : (A : E3 →L[ℝ] E3) = n x • ContinuousLinearMap.id ℝ E3 := by
    rw [hAd]; ext w; rfl
  have hd : HasFDerivAt (expS n x) (A : E3 →L[ℝ] E3) 0 := by
    rw [hA]; exact expS_fderiv0 hn x
  have hst : HasStrictFDerivAt (expS n x) (A : E3 →L[ℝ] E3) 0 :=
    (expS_smoothAt hn x 0).hasStrictFDerivAt hd (by simp)
  have hg := hst.to_localInverse
  have hri := hst.eventually_right_inverse
  have hgv := hst.localInverse_apply_image
  rw [expS_zero hn] at hg hri hgv
  exact ⟨_, hg.hasFDerivAt.continuousAt, hgv, hri⟩

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.expS_rep
#print axioms PaperVerify.IM3.exp_inv0
