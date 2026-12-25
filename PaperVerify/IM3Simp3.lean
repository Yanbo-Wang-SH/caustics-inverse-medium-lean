import PaperVerify.IM3Simp2

/-!
# The metric is simple on small balls, part 3: definition and theorem

`SimpleBall n r`: the metric `n²dx²` is simple on the closed ball `B̄_r`, expressed with the exponential map in
polar coordinates `expS`:

1. the sphere `|x| = r` is strictly convex: at points of tangency (`x·p = 0`, `|p| = n(x)`)
   `(|x|²/2)'' = |p|² + x·n∇n > 0`;
2. for every `x ∈ B̄_r` and every `y ∈ B̄_r` with `y ≠ x` there is exactly one `v ≠ 0` such that `expS n x v = y` and
   the ray segment stays in `B̄_r` (the geodesic between two points staying in the ball is unique);
3. there are no conjugate points: `D(expS n x)(v)` is injective for every segment staying in the ball.

`expS n x (σθ)` (`|θ| = 1`) differs from the usual `exp_x(tξ)` by a reparametrization `t = ∫₀^σ n² dσ'`, which is
smooth in `(θ, σ)` and strictly monotone in `σ`. So this is the condition that the boundary is strictly convex
and the exponential map is a diffeomorphism.

**`simple_small`**: there is `r_s > 0`, depending only on the class, such that `SimpleBall n r` holds for every
`n ∈ 𝒩^∞` and every `0 < r ≤ r_s`.
This is the conclusion of the second paragraph of the proof in Appendix C of the paper (there for a
neighbourhood of `n₀`, here uniformly on the class).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- `n²dx²` is a simple metric on `B̄_r` -/
def SimpleBall (n : E3 → ℝ) (r : ℝ) : Prop :=
  (∀ x p : E3, ‖x‖ = r → ⟪x, p⟫ = 0 → ‖p‖ = n x → 0 < ‖p‖ ^ 2 + ⟪x, GF n x⟫) ∧
  ∀ x : E3, ‖x‖ ≤ r →
    (∀ y : E3, ‖y‖ ≤ r → y ≠ x → ∃! v : E3, v ≠ 0 ∧ expS n x v = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ‖expS n x (s • v)‖ ≤ r) ∧
    ∀ v : E3, v ≠ 0 → (∀ s ∈ Icc (0 : ℝ) 1, ‖expS n x (s • v)‖ ≤ r) →
      Function.Injective (fderiv ℝ (expS n x) v)

section

variable {𝒩 : CausticClass} {n : E3 → ℝ}

/-- The sphere is strictly convex (by (NT)) -/
lemma conv_sphere (hn : 𝒩.mem n) (x p : E3) (hp : ‖p‖ = n x) :
    0 < ‖p‖ ^ 2 + ⟪x, GF n x⟫ := by
  have h1 := hn.nic.nt x
  rw [fderiv_sq hn.nic.diff] at h1
  rw [hp, GF, inner_smul_right]
  nlinarith [𝒩.μ_pos]

/-- The parameter length of a ray segment staying in `B̄_r`: `μ|v|² ≤ 8r²` -/
lemma seg_len (hn : 𝒩.mem n) {x v : E3} (hv : v ≠ 0) {r : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ‖expS n x (s • v)‖ ≤ r) : 𝒩.μ * ‖v‖ ^ 2 ≤ 8 * r ^ 2 := by
  obtain ⟨ph, hph⟩ : ∃ ph, ph = n x • (‖v‖⁻¹ • v) := ⟨_, rfl⟩
  obtain ⟨hT, h0⟩ := traj_spec hn.nic (x, ph)
  have he : ∀ σ, ‖(traj n (x, ph) σ).2‖ = n (traj n (x, ph) σ).1 :=
    hT.energy hn.nic (s := 0) (by rw [h0, hph]; exact dir_norm hn x hv)
  have hZ : ∀ s ∈ Icc (0 : ℝ) 1, ‖(traj n (x, ph) (s * ‖v‖)).1‖ ^ 2 ≤ r ^ 2 := fun s hs => by
    have h1 := h s hs
    rw [expS_smul hn x v hs.1, ← hph] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ‖v‖ := ⟨_, rfl⟩
  rw [← hL] at hZ ⊢
  have hL0 : 0 ≤ L := by rw [hL]; exact norm_nonneg _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = L / 2 := ⟨_, rfl⟩
  have hL2 : (0 : ℝ) ≤ L / 2 := by positivity
  have hμ := 𝒩.μ_pos
  have hsq := sq_nonneg ‖(traj n (x, ph) m).1‖
  by_cases hq : 0 ≤ ⟪(traj n (x, ph) m).1, (traj n (x, ph) m).2⟫
  · have h1 := ((hT.shift m).conv hn.nic (fun σ => he _) (σ := L / 2) hL2).2
    simp only [zero_add] at h1
    have e : L / 2 + m = 1 * L := by rw [hm]; ring
    rw [e] at h1
    have h2 := hZ 1 ⟨zero_le_one, le_rfl⟩
    have h3 : 0 ≤ 2 * (L / 2) * ⟪(traj n (x, ph) m).1, (traj n (x, ph) m).2⟫ :=
      mul_nonneg (by positivity) hq
    nlinarith
  · push Not at hq
    have hzr := (hT.shift m).rev
    have h1 := (hzr.conv hn.nic (fun σ => by simp only [norm_neg]; exact he _) (σ := L / 2) hL2).2
    simp only [neg_zero, zero_add, inner_neg_right] at h1
    have e : -(L / 2) + m = 0 * L := by rw [hm]; ring
    rw [e] at h1
    have h2 := hZ 0 ⟨le_rfl, zero_le_one⟩
    have h3 : 0 ≤ 2 * (L / 2) * -⟪(traj n (x, ph) m).1, (traj n (x, ph) m).2⟫ :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith

/-- A ray segment with both endpoints in `B̄_r` stays in `B̄_r` -/
lemma seg_in (hn : 𝒩.mem n) {x v : E3} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖expS n x v‖ ≤ r) :
    ∀ s ∈ Icc (0 : ℝ) 1, ‖expS n x (s • v)‖ ≤ r := by
  intro s hs
  by_cases hv : v = 0
  · rw [hv, smul_zero, expS_zero hn]; exact hx
  obtain ⟨ph, hph⟩ : ∃ ph, ph = n x • (‖v‖⁻¹ • v) := ⟨_, rfl⟩
  obtain ⟨hT, h0⟩ := traj_spec hn.nic (x, ph)
  have he : ∀ σ, ‖(traj n (x, ph) σ).2‖ = n (traj n (x, ph) σ).1 :=
    hT.energy hn.nic (s := 0) (by rw [h0, hph]; exact dir_norm hn x hv)
  rw [expS_smul hn x v hs.1, ← hph]
  have hc0 : 0 ≤ s * ‖v‖ := mul_nonneg hs.1 (norm_nonneg _)
  have hc1 : s * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) hs.2
  by_cases hq : 0 ≤ ⟪(traj n (x, ph) (s * ‖v‖)).1, (traj n (x, ph) (s * ‖v‖)).2⟫
  · have h1 := norm_mono_out hn hT he hc1 hq
    have h2 : ‖(traj n (x, ph) ‖v‖).1‖ ≤ r := by rw [hph]; exact hy
    exact h1.trans h2
  · push Not at hq
    have h1 := norm_mono_in hn hT he hc0 hq.le
    rw [h0] at h1
    exact h1.trans hx

end

set_option maxHeartbeats 800000 in
/-- **The metric is simple on small balls**, with a radius uniform on the class -/
theorem simple_small (𝒩 : CausticClass) : ∃ rs : ℝ, 0 < rs ∧ ∀ n, 𝒩.mem n → ∀ r : ℝ, 0 < r →
    r ≤ rs → SimpleBall n r := by
  obtain ⟨C₂, hC₂, HF⟩ := FS_exists 𝒩
  have hnm := 𝒩.nm_pos
  have hμ := 𝒩.μ_pos
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = min (1 / 2) (𝒩.nm / (2 * (C₂ + 1))) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρd]; exact lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 / 2 := by rw [hρd]; exact min_le_left _ _
  have hρ2 : C₂ * ρ ≤ 𝒩.nm / 2 := by
    have h1 : ρ ≤ 𝒩.nm / (2 * (C₂ + 1)) := by rw [hρd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨min (𝒩.nm * ρ / 4) (min (𝒩.μ * ρ / 8) ρ), lt_min (by positivity)
    (lt_min (by positivity) hρ0), fun n hn r hr0 hr => ?_⟩
  have hr1 : r ≤ 𝒩.nm * ρ / 4 := hr.trans (min_le_left _ _)
  have hr2 : r ≤ 𝒩.μ * ρ / 8 := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : r ≤ ρ := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun x p _ _ hp => conv_sphere hn x p hp, fun x hx => ?_⟩
  have hx1 : ‖x‖ ≤ 1 := by linarith
  obtain ⟨G, hGs, hG2, hGe⟩ := HF n hn x hx1
  have ha : 𝒩.nm ≤ n x := hn.2.1 x
  have hapos : 0 < n x := hnm.trans_le ha
  have hc₀ := cG_nonneg 𝒩 0
  have h0 : ∀ v, ‖v‖ ≤ 1 → ‖G v - x - n x • v‖ ≤ cG 𝒩 0 * ‖v‖ ^ 2 := fun v hv => by
    rw [hGe v hv]; exact expS_quad hn x v
  have hρa : C₂ * ρ < n x := by linarith
  have key1 : ∀ v : E3, v ≠ 0 → (∀ s ∈ Icc (0 : ℝ) 1, ‖expS n x (s • v)‖ ≤ r) → ‖v‖ ≤ ρ := by
    intro v hv hs
    have h1 := seg_len hn hv hs
    have h2 : 8 * r ^ 2 ≤ 𝒩.μ * ρ ^ 2 := by
      have h3 : 8 * r ≤ 𝒩.μ * ρ := by linarith
      have h4 := mul_le_mul h3 hr3 hr0.le (by positivity)
      nlinarith
    have h5 : ‖v‖ ^ 2 ≤ ρ ^ 2 := by
      have h6 : 𝒩.μ * ‖v‖ ^ 2 ≤ 𝒩.μ * ρ ^ 2 := h1.trans h2
      exact le_of_mul_le_mul_left h6 hμ
    exact (abs_le_of_sq_le_sq' h5 hρ0.le).2
  refine ⟨fun y hy hyx => ?_, fun v hv0 hseg => ?_⟩
  · have hb : ‖y - x‖ ≤ (n x - C₂ * ρ) * ρ := by
      have h1 : ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      have h2 : 𝒩.nm / 2 * ρ ≤ (n x - C₂ * ρ) * ρ :=
        mul_le_mul_of_nonneg_right (by linarith) hρ0.le
      linarith
    obtain ⟨v, hvρ, hGv⟩ := quad_surj hGs hc₀ h0 hG2 hapos hρ0.le hb
    have hv1 : ‖v‖ ≤ 1 := by linarith
    have hev : expS n x v = y := by rw [← hGe v hv1]; exact hGv
    have hv0 : v ≠ 0 := fun h => by
      rw [h, expS_zero hn] at hev
      exact hyx hev.symm
    refine ⟨v, ⟨hv0, hev, seg_in hn hx (by rw [hev]; exact hy)⟩, ?_⟩
    rintro w ⟨hw0, hew, hws⟩
    have hwρ := key1 w hw0 hws
    have hw1 : ‖w‖ ≤ 1 := by linarith
    refine quad_inj hGs hc₀ h0 hG2 hapos hρa hwρ hvρ ?_
    rw [hGe w hw1, hGe v hv1, hew, hev]
  · have hvρ := key1 v hv0 hseg
    have hev : expS n x =ᶠ[𝓝 v] G := by
      filter_upwards [ball_mem_nhds v (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw
      rw [mem_ball, dist_eq_norm] at hw
      have h1 := norm_le_norm_add_norm_sub' w v
      exact (hGe w (by linarith)).symm
    rw [hev.fderiv_eq]
    exact quad_dinj hGs hc₀ h0 hG2 hapos hρa hvρ

end PaperVerify.IM3

#print axioms PaperVerify.IM3.simple_small
