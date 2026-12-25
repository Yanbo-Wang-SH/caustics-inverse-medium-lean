import PaperVerify.IM3Strip2

/-!
# Appendix C, Step 1 (T1), part 1: phase-space data, the backward flow, and landing on the unit sphere

The phase-space data `Dph n u (x, v)` is `X_n u` along the ray through `x` in the direction `v/|v|` (momentum
`n(x) v/|v|`, on the energy surface; homogeneous of degree zero in `v`). Note that the values of
`(x, p) ↦ Xr n u x p` at `|p| ≠ n(x)` cannot be used as an extension: they belong to trajectories on other
energy surfaces, and their transversal derivatives are not controlled by `X_n u`.

This file contains only the pointwise geometry:

* `back_geo`, `back_in`, `back_imp`: starting from `|x| ≤ 1`, `|p| = n(x)`, after a fixed time `Tl` the trajectory
  is outside the medium, with `|y| ≥ 1`, `y·w > 0`, `|w| = 1`; if `|x| < rL = (1+r₀)/2`, the distance from the
  line `y + σw` to the origin is `≤ rL`.
* `land`: outside, the trajectory is a straight line; follow it back to the unit sphere (the intersection point
  is given by a square root).
* `lift_point`: `Dph n u (x, v) = Xr n u a (−w)`, `|a| = |w| = 1`, `a = y − (y·w − √(…))w`.
* `WL`, `flowL_exists`, `flowL_eq`, `WL_bound`: the time-1 flow of the truncated vector field `Tl·fld n` is the
  motion over the time `Tl`, with derivative bounds uniform on the class.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The phase-space data: the integral along the whole ray through `x` in the direction `v/|v|` -/
noncomputable def Dph (n u : E3 → ℝ) (z : E6) : ℝ := Xr n u z.1 (n z.1 • (‖z.2‖⁻¹ • z.2))

/-- `r₀' = (1 + r₀)/2` -/
noncomputable def rL (𝒩 : CausticClass) : ℝ := (1 + 𝒩.r₀) / 2

/-- The time of the backward motion -/
noncomputable def Tl (𝒩 : CausticClass) : ℝ := (4 * |𝒩.M 0| + 2) / 𝒩.μ + 1

/-- The radius in phase space -/
noncomputable def Rl (𝒩 : CausticClass) : ℝ := 1 + |𝒩.M 0| * Tl 𝒩 + |𝒩.M 0|

lemma rL_gt (𝒩 : CausticClass) : 𝒩.r₀ < rL 𝒩 := by unfold rL; linarith [𝒩.r₀_lt]
lemma rL_lt (𝒩 : CausticClass) : rL 𝒩 < 1 := by unfold rL; linarith [𝒩.r₀_lt]
lemma rL_pos (𝒩 : CausticClass) : 0 < rL 𝒩 := 𝒩.r₀_pos.trans (rL_gt 𝒩)

lemma Tl_ge (𝒩 : CausticClass) : 1 ≤ Tl 𝒩 := by
  have : 0 ≤ (4 * |𝒩.M 0| + 2) / 𝒩.μ := div_nonneg (by positivity) 𝒩.μ_pos.le
  unfold Tl; linarith

lemma Tl_mu (𝒩 : CausticClass) : 𝒩.μ * Tl 𝒩 = 4 * |𝒩.M 0| + 2 + 𝒩.μ := by
  have h := 𝒩.μ_pos.ne'
  rw [Tl, mul_add, mul_one, mul_comm, div_mul_eq_mul_div, mul_div_assoc, div_self h, mul_one]

lemma Rl_ge (𝒩 : CausticClass) : 1 ≤ Rl 𝒩 := by
  have h1 := abs_nonneg (𝒩.M 0)
  have h2 : 0 ≤ |𝒩.M 0| * Tl 𝒩 := mul_nonneg h1 (by linarith [Tl_ge 𝒩])
  unfold Rl; linarith

section Geo

variable {𝒩 : CausticClass} {n : E3 → ℝ}

/-- After the time `Tl` the trajectory is outside the medium and points outward -/
lemma back_geo (hn : 𝒩.mem n) {x p : E3} (hx : ‖x‖ ≤ 1) (hp : ‖p‖ = n x) :
    1 ≤ ‖(traj n (x, p) (Tl 𝒩)).1‖ ^ 2 ∧
    0 < ⟪(traj n (x, p) (Tl 𝒩)).1, (traj n (x, p) (Tl 𝒩)).2⟫ ∧
    ‖(traj n (x, p) (Tl 𝒩)).2‖ = 1 := by
  obtain ⟨hT, h0⟩ := traj_spec hn.nic (x, p)
  have he : ∀ σ, ‖(traj n (x, p) σ).2‖ = n (traj n (x, p) σ).1 :=
    hT.energy hn.nic (s := 0) (by rw [h0]; exact hp)
  have hTl := Tl_ge 𝒩
  obtain ⟨c1, c2⟩ := hT.conv hn.nic he (σ := Tl 𝒩) (by linarith)
  simp only [h0] at c1 c2
  have hm := abs_nonneg (𝒩.M 0)
  have hpm : ‖p‖ ≤ |𝒩.M 0| := by rw [hp]; exact (hn.nic.le x).trans (le_abs_self _)
  have hxp : -|𝒩.M 0| ≤ ⟪x, p⟫ := by
    have h1 := abs_real_inner_le_norm x p
    have h2 : ‖x‖ * ‖p‖ ≤ 1 * |𝒩.M 0| := mul_le_mul hx hpm (norm_nonneg _) zero_le_one
    have h3 := neg_abs_le ⟪x, p⟫
    linarith
  have hμT := Tl_mu 𝒩
  have e1 : 𝒩.μ / 2 * Tl 𝒩 = (4 * |𝒩.M 0| + 2 + 𝒩.μ) / 2 := by rw [← hμT]; ring
  have e2 : 𝒩.μ * Tl 𝒩 ^ 2 / 2 = Tl 𝒩 * (4 * |𝒩.M 0| + 2 + 𝒩.μ) / 2 := by rw [← hμT]; ring
  have e3 : 2 * Tl 𝒩 * (-|𝒩.M 0|) ≤ 2 * Tl 𝒩 * ⟪x, p⟫ :=
    mul_le_mul_of_nonneg_left hxp (by linarith)
  have hμ := 𝒩.μ_pos
  have hy2 : 1 ≤ ‖(traj n (x, p) (Tl 𝒩)).1‖ ^ 2 := by
    rw [e2] at c2
    have h5 : 0 ≤ 𝒩.μ * Tl 𝒩 := by rw [hμT]; linarith
    have h6 := sq_nonneg ‖x‖
    have h7 : Tl 𝒩 * (4 * |𝒩.M 0| + 2 + 𝒩.μ) / 2 =
        2 * Tl 𝒩 * |𝒩.M 0| + Tl 𝒩 + 𝒩.μ * Tl 𝒩 / 2 := by ring
    rw [h7] at c2
    have h8 : 2 * Tl 𝒩 * (-|𝒩.M 0|) = -(2 * Tl 𝒩 * |𝒩.M 0|) := by ring
    rw [h8] at e3
    linarith
  refine ⟨hy2, ?_, ?_⟩
  · rw [e1] at c1; linarith
  · rw [he]
    refine hn.2.2.1 _ ?_
    by_contra hc
    push Not at hc
    have h9 := norm_nonneg (traj n (x, p) (Tl 𝒩)).1
    nlinarith [𝒩.r₀_lt]

/-- On the time interval `[0, Tl]` the trajectory stays in the ball of radius `Rl` -/
lemma back_in (hn : 𝒩.mem n) {x p : E3} (hx : ‖x‖ ≤ 1) (hp : ‖p‖ = n x) {σ : ℝ}
    (h0 : 0 ≤ σ) (hσ : σ ≤ Tl 𝒩) : ‖traj n (x, p) σ‖ ≤ Rl 𝒩 := by
  obtain ⟨hT, hi⟩ := traj_spec hn.nic (x, p)
  have hm := abs_nonneg (𝒩.M 0)
  have he : ∀ s, ‖(traj n (x, p) s).2‖ = n (traj n (x, p) s).1 :=
    hT.energy hn.nic (s := 0) (by rw [hi]; exact hp)
  have h2 : ∀ s, ‖(traj n (x, p) s).2‖ ≤ |𝒩.M 0| := fun s => by
    rw [he]; exact (hn.nic.le _).trans (le_abs_self _)
  have h1 : ‖(traj n (x, p) σ).1 - (traj n (x, p) 0).1‖ ≤ |𝒩.M 0| * (σ - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hT.d1 s).hasDerivWithinAt)
      (fun s _ => h2 s) σ ⟨h0, le_rfl⟩
  rw [hi, sub_zero] at h1
  have h3 : ‖(traj n (x, p) σ).1‖ ≤ 1 + |𝒩.M 0| * Tl 𝒩 := by
    have h5 := norm_le_norm_add_norm_sub' (traj n (x, p) σ).1 x
    have h6 := mul_le_mul_of_nonneg_left hσ hm
    have h7 : ‖(traj n (x, p) σ).1 - x‖ ≤ |𝒩.M 0| * σ := h1
    linarith
  rw [Prod.norm_def, Rl]
  have h4 : 0 ≤ |𝒩.M 0| * Tl 𝒩 := mul_nonneg hm (by linarith [Tl_ge 𝒩])
  exact max_le (by linarith) (by linarith [h2 σ])

/-- The distance from the incoming line to the origin is `≤ rL` -/
lemma back_imp (hn : 𝒩.mem n) {x p : E3} (hx : ‖x‖ < rL 𝒩) (hp : ‖p‖ = n x) :
    ‖(traj n (x, p) (Tl 𝒩)).1‖ ^ 2 -
      ⟪(traj n (x, p) (Tl 𝒩)).1, (traj n (x, p) (Tl 𝒩)).2⟫ ^ 2 ≤ rL 𝒩 ^ 2 := by
  obtain ⟨hT, h0⟩ := traj_spec hn.nic (x, p)
  obtain ⟨-, -, h3⟩ := back_geo hn (hx.le.trans (rL_lt 𝒩).le) hp
  obtain ⟨y, hy⟩ : ∃ y, y = (traj n (x, p) (Tl 𝒩)).1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (traj n (x, p) (Tl 𝒩)).2 := ⟨_, rfl⟩
  rw [← hw] at h3
  rw [← hy, ← hw]
  by_contra hc
  push Not at hc
  have hsq : ∀ σ : ℝ, rL 𝒩 ^ 2 < ‖y + σ • w‖ ^ 2 := fun σ => by
    have e2 : ‖y + σ • w‖ ^ 2 = ‖y‖ ^ 2 + 2 * σ * ⟪y, w⟫ + σ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, h3, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    rw [e2]
    nlinarith [sq_nonneg (σ + ⟪y, w⟫)]
  have hline : ∀ σ : ℝ, 𝒩.r₀ < ‖y + σ • w‖ := fun σ => by
    have e4 : rL 𝒩 < ‖y + σ • w‖ := by
      by_contra h
      push Not at h
      have h1 := hsq σ
      have h2 := norm_nonneg (y + σ • w)
      nlinarith
    exact (rL_gt 𝒩).trans e4
  have h6 := traj_unique hn.nic (line_traj hn.nic hline) (hT.shift (Tl 𝒩)) (s := 0)
    (by simp [hy, hw])
  have h7 := congrFun h6 (-(Tl 𝒩))
  simp only [neg_add_cancel, h0] at h7
  have h8 : y + (-(Tl 𝒩)) • w = x := congrArg Prod.fst h7
  have h9 := hsq (-(Tl 𝒩))
  rw [h8] at h9
  have h10 := norm_nonneg x
  nlinarith

/-- Outside, the trajectory is a straight line: move along `−w` to the unit sphere -/
lemma land (hn : 𝒩.mem n) (a b : E3) (s₀ : ℝ) {y w : E3} (hYW : traj n (a, b) s₀ = (y, -w))
    (hw : ‖w‖ = 1) (hy : 1 ≤ ‖y‖ ^ 2) (hq : 0 ≤ ⟪y, w⟫) (hd : 0 ≤ ⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1) :
    traj n (a, b) (⟪y, w⟫ - Real.sqrt (⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1) + s₀) =
      (y - (⟪y, w⟫ - Real.sqrt (⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1)) • w, -w) ∧
    ‖y - (⟪y, w⟫ - Real.sqrt (⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1)) • w‖ = 1 := by
  obtain ⟨hT, -⟩ := traj_spec hn.nic (a, b)
  obtain ⟨K, hK⟩ := fld_lip hn.nic
  obtain ⟨q, hqd⟩ : ∃ q, q = ⟪y, w⟫ := ⟨_, rfl⟩
  rw [← hqd] at hq hd ⊢
  obtain ⟨r, hrd⟩ : ∃ r, r = Real.sqrt (q ^ 2 - ‖y‖ ^ 2 + 1) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact Real.sqrt_nonneg _
  have hr2 : r ^ 2 = q ^ 2 - ‖y‖ ^ 2 + 1 := by rw [hrd, Real.sq_sqrt hd]
  rw [← hrd]
  have hrq : r ≤ q := by
    have h1 : r ^ 2 ≤ q ^ 2 := by rw [hr2]; linarith
    exact abs_le_of_sq_le_sq' h1 hq |>.2
  have enorm : ∀ t : ℝ, ‖y - t • w‖ ^ 2 = ‖y‖ ^ 2 - q ^ 2 + (q - t) ^ 2 := fun t => by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hw, Real.norm_eq_abs, mul_one, sq_abs,
      ← hqd]
    ring
  have hsq : ∀ t : ℝ, t ≤ q - r → 1 ≤ ‖y - t • w‖ ^ 2 := fun t ht => by
    rw [enorm]
    have h5 : r * r ≤ (q - t) * (q - t) := mul_self_le_mul_self hr0 (by linarith)
    nlinarith
  have hone : ‖y - (q - r) • w‖ = 1 := by
    have h1 : ‖y - (q - r) • w‖ ^ 2 = 1 := by
      rw [enorm]
      have : q - (q - r) = r := by ring
      rw [this, hr2]; ring
    rw [← Real.sqrt_sq (norm_nonneg (y - (q - r) • w)), h1, Real.sqrt_one]
  refine ⟨?_, hone⟩
  have hgc : Continuous fun t : ℝ => ((y - t • w, -w) : E3 × E3) := by fun_prop
  have hg : ∀ t ∈ Ico (0 : ℝ) (q - r), HasDerivWithinAt (fun t : ℝ => ((y - t • w, -w) : E3 × E3))
      (fld n (y - t • w, -w)) (Ici t) t := fun t ht => by
    have h1 : HasDerivAt (fun σ : ℝ => y - σ • w) (-w) t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_sub y
    refine ((h1.prodMk (hasDerivAt_const t (-w))).congr_deriv ?_).hasDerivWithinAt
    simp only [fld]
    have h2 : 𝒩.r₀ < ‖y - t • w‖ := by
      have h3 := hsq t ht.2.le
      have h4 := norm_nonneg (y - t • w)
      have h5 := 𝒩.r₀_lt
      by_contra hc
      push Not at hc
      nlinarith [𝒩.r₀_pos]
    rw [GF_zero hn.nic h2]
  have hu := ODE.sol_unique hK (T := q - r) (f := fun t => traj n (a, b) (t + s₀))
    (g := fun t : ℝ => ((y - t • w, -w) : E3 × E3))
    (fun t _ => ((hT.shift s₀) t).continuousAt.continuousWithinAt)
    (fun t _ => ((hT.shift s₀) t).hasDerivWithinAt) hgc.continuousOn hg
    (by simp [hYW]) (q - r) ⟨by linarith, le_rfl⟩
  exact hu

/-- **The lift**: `Dph` equals the integral along a ray starting from a point of the unit sphere -/
lemma lift_point (hn : 𝒩.mem n) {x v : E3} (hx : ‖x‖ < rL 𝒩) (hv : chS v ≠ 0) :
    ∃ y w : E3, traj n (x, -(n x • m0 v)) (Tl 𝒩) = (y, w) ∧ ‖((y, w) : E6)‖ ≤ Rl 𝒩 ∧ ‖w‖ = 1 ∧
      1 - rL 𝒩 ^ 2 ≤ ⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1 ∧
      ‖y - (⟪y, w⟫ - Real.sqrt (⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1)) • w‖ = 1 ∧
      ∀ u : E3 → ℝ, Xr n u (y - (⟪y, w⟫ - Real.sqrt (⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1)) • w) (-w) =
        Xr n u x (n x • (‖v‖⁻¹ • v)) := by
  obtain ⟨hm1, hm2⟩ := m0_eq hv
  obtain ⟨ph, hph⟩ : ∃ ph, ph = n x • (‖v‖⁻¹ • v) := ⟨_, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := hx.le.trans (rL_lt 𝒩).le
  have hp : ‖-ph‖ = n x := by
    rw [norm_neg, hph, norm_smul, hm2, mul_one, Real.norm_eq_abs, abs_of_pos (hn.nic.pos x)]
  obtain ⟨hT, h0⟩ := traj_spec hn.nic (x, ph)
  have hrev : traj n (x, -ph) =
      fun σ => ((traj n (x, ph) (-σ)).1, -(traj n (x, ph) (-σ)).2) := by
    have h3 := traj_eq hn.nic hT.rev
    simp only [neg_zero, h0] at h3
    exact h3
  rw [hm1, ← hph]
  obtain ⟨y, hy⟩ : ∃ y, y = (traj n (x, -ph) (Tl 𝒩)).1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (traj n (x, -ph) (Tl 𝒩)).2 := ⟨_, rfl⟩
  have hyw : traj n (x, -ph) (Tl 𝒩) = (y, w) := by rw [hy, hw]
  obtain ⟨g1, g2, g3⟩ := back_geo hn hx1 hp
  have g4 := back_in hn hx1 hp (σ := Tl 𝒩) (by linarith [Tl_ge 𝒩]) le_rfl
  have g5 := back_imp hn hx hp
  rw [hyw] at g1 g2 g3 g4 g5
  simp only at g1 g2 g3 g5
  have hd : 1 - rL 𝒩 ^ 2 ≤ ⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1 := by linarith
  have hd0 : 0 ≤ ⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1 := by
    have := rL_lt 𝒩
    have := rL_pos 𝒩
    nlinarith
  have hYW : traj n (x, ph) (-(Tl 𝒩)) = (y, -w) := by
    have e := congrFun hrev (Tl 𝒩)
    rw [hyw] at e
    have e1 : y = (traj n (x, ph) (-(Tl 𝒩))).1 := congrArg Prod.fst e
    have e2 : w = -(traj n (x, ph) (-(Tl 𝒩))).2 := congrArg Prod.snd e
    rw [e1, e2, neg_neg]
  obtain ⟨l1, l2⟩ := land hn x ph (-(Tl 𝒩)) hYW g3 g1 g2.le hd0
  refine ⟨y, w, hyw, g4, g3, hd, l2, fun u => ?_⟩
  have h5 := Xr_shift hn.nic u x ph
    (⟪y, w⟫ - Real.sqrt (⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1) + -(Tl 𝒩))
  rw [l1] at h5
  exact h5

end Geo

/-! ## The truncated flow -/

section Flow

variable (𝒩 : CausticClass)

noncomputable def cutL : ContDiffBump (0 : E6) :=
  ⟨Rl 𝒩, Rl 𝒩 + 1, by have := Rl_ge 𝒩; linarith, by linarith⟩

/-- The cutoff coefficient times the time length -/
noncomputable def cfL (q : E6) : ℝ := cutL 𝒩 q * Tl 𝒩

lemma cfL_smooth : ContDiff ℝ ∞ (cfL 𝒩) := (cutL 𝒩).contDiff.mul contDiff_const

lemma cfL_hcs : HasCompactSupport (cfL 𝒩) := (cutL 𝒩).hasCompactSupport.mul_right

/-- The truncated vector field `Tl·(p, n∇n)` -/
noncomputable def WL (n : E3 → ℝ) (q : E6) : E6 := cfL 𝒩 q • fld n q

variable {𝒩}

lemma WL_smooth {n : E3 → ℝ} (hn : 𝒩.mem n) : ContDiff ℝ ∞ (WL 𝒩 n) :=
  (cfL_smooth 𝒩).smul (fld_smooth hn)

lemma WL_hcs (n : E3 → ℝ) : HasCompactSupport (WL 𝒩 n) := (cfL_hcs 𝒩).smul_right

lemma WL_bound (𝒩 : CausticClass) (K : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, 𝒩.mem n → ∀ i ≤ K, ∀ q,
    ‖iteratedFDeriv ℝ i (WL 𝒩 n) q‖ ≤ B := by
  set U : E6 → E6 := fun q => cfL 𝒩 q • ((q.2, 0) : E6) with hU
  have hUs : ContDiff ℝ ∞ U := (cfL_smooth 𝒩).smul (contDiff_snd.prodMk contDiff_const)
  obtain ⟨B₁, hB₁0, hB₁⟩ := cs_bound hUs (cfL_hcs 𝒩).smul_right K
  obtain ⟨B₂, hB₂0, hB₂⟩ := cs_bound (cfL_smooth 𝒩) (cfL_hcs 𝒩) K
  let ι : E3 →L[ℝ] E6 := ContinuousLinearMap.inr ℝ E3 E3
  let π : E6 →L[ℝ] E3 := ContinuousLinearMap.fst ℝ E3 E3
  have hπ : ‖π‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ E3 E3
  set P := 2 ^ K * (𝒩.M (K + 1) * 𝒩.M (K + 1)) with hP
  refine ⟨B₁ + 2 ^ K * (B₂ * (‖ι‖ * |P|)), by positivity, fun n hn i hi q => ?_⟩
  set W : E6 → E6 := fun q => cfL 𝒩 q • ι (GF n (π q)) with hW
  have hGs : ContDiff ℝ ∞ fun q => GF n (π q) := (GF_smooth hn.nic).comp π.contDiff
  have hWs : ContDiff ℝ ∞ W := (cfL_smooth 𝒩).smul (ι.contDiff.comp hGs)
  have e : WL 𝒩 n = U + W := by
    funext q
    simp only [WL, hU, hW, Pi.add_apply, ← smul_add]
    congr 1
    simp [ι, π, fld]
  rw [e, iteratedFDeriv_add_apply (hUs.contDiffAt.of_le (by exact_mod_cast le_top))
    (hWs.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_add_le _ _).trans (add_le_add (hB₁ i hi q) ?_)
  refine iter_smul (cfL_smooth 𝒩) (ι.contDiff.comp hGs) (fun j hj => hB₂ j hj q) (fun j hj => ?_) hi
  refine (iter_clm ι hGs j q).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((ODE.norm_iteratedFDeriv_comp_contraction (GF_smooth hn.nic) π hπ q
    (by exact_mod_cast le_top)).trans (GF_bound hn K hj _)).trans (le_abs_self _)

/-- The flow of `WL` -/
lemma flowL_exists {n : E3 → ℝ} (hn : 𝒩.mem n) : ∃ ψ : ℝ → E6 → E6, (∀ q, ψ 0 q = q) ∧
    ∀ q t, HasDerivAt (fun t => ψ t q) (WL 𝒩 n (ψ t q)) t := by
  obtain ⟨K, hK⟩ := (WL_smooth hn).lipschitzWith_of_hasCompactSupport (WL_hcs n) (by simp)
  choose z hz h0 using fun q => global_sol hK q
  exact ⟨fun t q => z q t, h0, fun q t => hz q t⟩

/-- The time-1 map of the flow is the motion along the trajectory over the time `Tl` -/
lemma flowL_eq {n : E3 → ℝ} (hn : 𝒩.mem n) {ψ : ℝ → E6 → E6} (h0 : ∀ q, ψ 0 q = q)
    (hd : ∀ q t, HasDerivAt (fun t => ψ t q) (WL 𝒩 n (ψ t q)) t) {x p : E3} (hx : ‖x‖ ≤ 1)
    (hp : ‖p‖ = n x) : ψ 1 (x, p) = traj n (x, p) (Tl 𝒩) := by
  obtain ⟨K, hK⟩ := (WL_smooth hn).lipschitzWith_of_hasCompactSupport (WL_hcs (𝒩 := 𝒩) n) (by simp)
  obtain ⟨hT, hi⟩ := traj_spec hn.nic (x, p)
  have hS : 0 ≤ Tl 𝒩 := by linarith [Tl_ge 𝒩]
  have hc : ∀ t, HasDerivAt (fun t : ℝ => traj n (x, p) (t * Tl 𝒩))
      (Tl 𝒩 • fld n (traj n (x, p) (t * Tl 𝒩))) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => t * Tl 𝒩) (Tl 𝒩) t := by
      simpa using (hasDerivAt_id t).mul_const (Tl 𝒩)
    exact (hT _).scomp t h1
  have hu := ODE.sol_unique hK (T := 1) (f := fun t => ψ t (x, p))
    (g := fun t : ℝ => traj n (x, p) (t * Tl 𝒩))
    (fun t _ => (hd _ t).continuousAt.continuousWithinAt) (fun t _ => (hd _ t).hasDerivWithinAt)
    (fun t _ => (hc t).continuousAt.continuousWithinAt) (fun t ht => ?_) (by simp [h0, hi])
    1 ⟨zero_le_one, le_rfl⟩
  · simpa using hu
  · have h2 := back_in hn hx hp (σ := t * Tl 𝒩) (mul_nonneg ht.1 hS)
      (by nlinarith [ht.2.le])
    have h3 : cutL 𝒩 (traj n (x, p) (t * Tl 𝒩)) = 1 := by
      refine (cutL 𝒩).one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff]
      exact h2
    convert (hc t).hasDerivWithinAt using 1
    simp only [WL, cfL, h3, one_mul]

end Flow

end PaperVerify.IM3

#print axioms PaperVerify.IM3.back_imp
#print axioms PaperVerify.IM3.land
#print axioms PaperVerify.IM3.lift_point
#print axioms PaperVerify.IM3.WL_bound
#print axioms PaperVerify.IM3.flowL_eq
