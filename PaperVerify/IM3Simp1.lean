import PaperVerify.IM3Seg

/-!
# The metric is simple on small balls (Appendix C, second paragraph of the proof), part 1: a smooth
parametrization of the exponential map

`expS n x v = X(|v|; x, n(x) v/|v|)`: the position, at parameter `σ = |v|`, of the ray starting from `x` in the
direction `v/|v|` (`σ` is the ray parameter used in this project, `dt = n² dσ`; along each ray it is a smooth
monotone reparametrization of arc length, so this is a smooth reparametrization of the exponential map in polar
coordinates).

`(y, π)(s) = (X(s|v|), |v| P(s|v|))` satisfies `y' = π, π' = |v|² n∇n(y)` with initial value `(x, n(x) v)`, and the
right-hand side and the initial value are smooth in `v` (including `v = 0`). Hence `expS n x v` is the position
component, at `(v, (x, n(x)v))`, of the time-1 flow of the truncated vector field `VS` with frozen parameter `v`:

* `flowS_eq`: for `|x| ≤ 1` and `|v| ≤ 1`, `(ψ₁(v, (x, n(x)v))).2.1 = expS n x v`;
* `VS_bound`: derivative bounds for `VS`, uniform on the class;
* `FS_bound`: `v ↦ (ψ₁(v,(x,n(x)v))).2.1` is smooth with second derivative `≤ C`, where `C` depends only on the
  class;
* `expS_quad`: `|expS n x v − x − n(x)v| ≤ cG·|v|²`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

abbrev E9 := E3 × E6

/-- The exponential map (polar coordinates, parameter `σ = |v|`) -/
noncomputable def expS (n : E3 → ℝ) (x v : E3) : E3 :=
  (traj n (x, n x • (‖v‖⁻¹ • v)) ‖v‖).1

section Basic

variable {𝒩 : CausticClass} {n : E3 → ℝ}

lemma expS_zero (hn : 𝒩.mem n) (x : E3) : expS n x 0 = x := by
  rw [expS]
  simp only [norm_zero, smul_zero]
  rw [(traj_spec hn.nic (x, (0 : E3))).2]

lemma dir_norm (hn : 𝒩.mem n) (x : E3) {v : E3} (hv : v ≠ 0) :
    ‖n x • (‖v‖⁻¹ • v)‖ = n x := by
  rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv),
    mul_one, Real.norm_eq_abs, abs_of_pos (hn.nic.pos _)]

/-- Along the same ray -/
lemma expS_smul (hn : 𝒩.mem n) (x v : E3) {s : ℝ} (hs : 0 ≤ s) :
    expS n x (s • v) = (traj n (x, n x • (‖v‖⁻¹ • v)) (s * ‖v‖)).1 := by
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0, zero_smul, zero_mul, expS_zero hn, (traj_spec hn.nic _).2]
  · by_cases hv : v = 0
    · rw [hv, smul_zero, norm_zero, mul_zero, expS_zero hn, (traj_spec hn.nic _).2]
    · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have e1 : ‖s • v‖ = s * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos h0]
      have e2 : ‖s • v‖⁻¹ • (s • v) = ‖v‖⁻¹ • v := by
        rw [e1, smul_smul, mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
      rw [expS, e2, e1]

/-- `|expS n x v − x − n(x) v| ≤ cG |v|²` -/
lemma expS_quad (hn : 𝒩.mem n) (x v : E3) :
    ‖expS n x v - x - n x • v‖ ≤ cG 𝒩 0 * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · rw [hv, expS_zero hn]
    simp
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  obtain ⟨ph, hph⟩ : ∃ ph, ph = n x • (‖v‖⁻¹ • v) := ⟨_, rfl⟩
  obtain ⟨hT, h0⟩ := traj_spec hn.nic (x, ph)
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (traj n (x, ph) s).1 - s • ph)
      ((traj n (x, ph) s).2 - ph) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => s • ph) ph s := by
      simpa using (hasDerivAt_id s).smul_const ph
    exact (hT.d1 s).sub h1
  have hb : ∀ s ∈ Ico (0 : ℝ) ‖v‖, ‖(traj n (x, ph) s).2 - ph‖ ≤ cG 𝒩 0 * ‖v‖ := fun s hs => by
    have h1 := St.p_lip (a := x) (b := ph) hn s 0
    rw [h0, sub_zero, abs_of_nonneg hs.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hs.2.le (cG_nonneg 𝒩 0))
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => (traj n (x, ph) s).1 - s • ph) (a := 0) (b := ‖v‖)
    (fun s _ => (hd s).hasDerivWithinAt) hb ‖v‖ ⟨norm_nonneg _, le_rfl⟩
  simp only [h0, zero_smul, sub_zero] at h2
  have e : ‖v‖ • ph = n x • v := by
    rw [hph, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [e] at h2
  have e3 : expS n x v - x - n x • v = (traj n (x, ph) ‖v‖).1 - n x • v - x := by
    rw [expS, ← hph]; abel
  rw [e3]
  refine h2.trans (le_of_eq ?_)
  ring

end Basic

/-! ## The flow with a frozen parameter -/

section Flow

variable (𝒩 : CausticClass)

noncomputable def cutS : ContDiffBump (0 : E9) :=
  ⟨Rl 𝒩, Rl 𝒩 + 1, by have := Rl_ge 𝒩; linarith, by linarith⟩

/-- The coefficient `cut·|v|²` of the `W` part -/
noncomputable def cfS (q : E9) : ℝ := cutS 𝒩 q * ‖q.1‖ ^ 2

lemma cfS_smooth : ContDiff ℝ ∞ (cfS 𝒩) :=
  (cutS 𝒩).contDiff.mul ((contDiff_norm_sq ℝ).comp contDiff_fst)

lemma cfS_hcs : HasCompactSupport (cfS 𝒩) := (cutS 𝒩).hasCompactSupport.mul_right

/-- The truncated vector field `(0, (π, |v|² n∇n(y)))` -/
noncomputable def VS (n : E3 → ℝ) (q : E9) : E9 :=
  cutS 𝒩 q • (((0 : E3), (q.2.2, ‖q.1‖ ^ 2 • GF n q.2.1)) : E9)

variable {𝒩}

lemma VS_smooth {n : E3 → ℝ} (hn : 𝒩.mem n) : ContDiff ℝ ∞ (VS 𝒩 n) :=
  (cutS 𝒩).contDiff.smul (contDiff_const.prodMk ((contDiff_snd.comp contDiff_snd).prodMk
    (((contDiff_norm_sq ℝ).comp contDiff_fst).smul
      ((GF_smooth hn.nic).comp (contDiff_fst.comp contDiff_snd)))))

lemma VS_hcs (n : E3 → ℝ) : HasCompactSupport (VS 𝒩 n) := (cutS 𝒩).hasCompactSupport.smul_right

lemma VS_bound (𝒩 : CausticClass) (K : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, 𝒩.mem n → ∀ i ≤ K, ∀ q,
    ‖iteratedFDeriv ℝ i (VS 𝒩 n) q‖ ≤ B := by
  set U : E9 → E9 := fun q => cutS 𝒩 q • (((0 : E3), (q.2.2, (0 : E3))) : E9) with hU
  have hUs : ContDiff ℝ ∞ U := (cutS 𝒩).contDiff.smul
    (contDiff_const.prodMk ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const))
  obtain ⟨B₁, hB₁0, hB₁⟩ := cs_bound hUs (cutS 𝒩).hasCompactSupport.smul_right K
  obtain ⟨B₂, hB₂0, hB₂⟩ := cs_bound (cfS_smooth 𝒩) (cfS_hcs 𝒩) K
  let ι : E3 →L[ℝ] E9 := (ContinuousLinearMap.inr ℝ E3 E6).comp (ContinuousLinearMap.inr ℝ E3 E3)
  let π : E9 →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ E3 E3).comp (ContinuousLinearMap.snd ℝ E3 E6)
  have hπ : ‖π‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_one₀ (ContinuousLinearMap.norm_fst_le ℝ E3 E3) (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ E3 E6)
  set P := 2 ^ K * (𝒩.M (K + 1) * 𝒩.M (K + 1)) with hP
  refine ⟨B₁ + 2 ^ K * (B₂ * (‖ι‖ * |P|)), by positivity, fun n hn i hi q => ?_⟩
  set W : E9 → E9 := fun q => cfS 𝒩 q • ι (GF n (π q)) with hW
  have hGs : ContDiff ℝ ∞ fun q => GF n (π q) := (GF_smooth hn.nic).comp π.contDiff
  have hWs : ContDiff ℝ ∞ W := (cfS_smooth 𝒩).smul (ι.contDiff.comp hGs)
  have e : VS 𝒩 n = U + W := by
    funext q
    simp only [VS, hU, hW, Pi.add_apply, cfS, mul_smul, ← smul_add]
    congr 1
    simp [ι, π]
  rw [e, iteratedFDeriv_add_apply (hUs.contDiffAt.of_le (by exact_mod_cast le_top))
    (hWs.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_add_le _ _).trans (add_le_add (hB₁ i hi q) ?_)
  refine iter_smul (cfS_smooth 𝒩) (ι.contDiff.comp hGs) (fun j hj => hB₂ j hj q) (fun j hj => ?_) hi
  refine (iter_clm ι hGs j q).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((ODE.norm_iteratedFDeriv_comp_contraction (GF_smooth hn.nic) π hπ q
    (by exact_mod_cast le_top)).trans (GF_bound hn K hj _)).trans (le_abs_self _)

lemma flowS_exists {n : E3 → ℝ} (hn : 𝒩.mem n) : ∃ ψ : ℝ → E9 → E9, (∀ q, ψ 0 q = q) ∧
    ∀ q t, HasDerivAt (fun t => ψ t q) (VS 𝒩 n (ψ t q)) t := by
  obtain ⟨K, hK⟩ := (VS_smooth hn).lipschitzWith_of_hasCompactSupport (VS_hcs n) (by simp)
  choose z hz h0 using fun q => global_sol hK q
  exact ⟨fun t q => z q t, h0, fun q t => hz q t⟩

/-- The time-1 map of the flow gives `expS` -/
lemma flowS_eq {n : E3 → ℝ} (hn : 𝒩.mem n) {ψ : ℝ → E9 → E9} (h0 : ∀ q, ψ 0 q = q)
    (hd : ∀ q t, HasDerivAt (fun t => ψ t q) (VS 𝒩 n (ψ t q)) t) {x v : E3} (hx : ‖x‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) : (ψ 1 ((v, (x, n x • v)) : E9)).2.1 = expS n x v := by
  obtain ⟨K, hK⟩ := (VS_smooth hn).lipschitzWith_of_hasCompactSupport (VS_hcs (𝒩 := 𝒩) n) (by simp)
  by_cases hv0 : v = 0
  · have hu := ODE.sol_unique hK (T := 1) (f := fun t => ψ t ((v, (x, n x • v)) : E9))
      (g := fun _ : ℝ => ((v, (x, n x • v)) : E9))
      (fun t _ => (hd _ t).continuousAt.continuousWithinAt) (fun t _ => (hd _ t).hasDerivWithinAt)
      continuousOn_const (fun t _ => by
        have e : VS 𝒩 n ((v, (x, n x • v)) : E9) = 0 := by
          rw [hv0]; simp [VS]
        rw [e]
        exact (hasDerivAt_const t _).hasDerivWithinAt) (by simp [h0]) 1 ⟨zero_le_one, le_rfl⟩
    have hu' : ψ 1 ((v, (x, n x • v)) : E9) = (v, (x, n x • v)) := hu
    rw [hu', hv0, expS_zero hn]
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  obtain ⟨ph, hph⟩ : ∃ ph, ph = n x • (‖v‖⁻¹ • v) := ⟨_, rfl⟩
  have hp : ‖ph‖ = n x := by rw [hph]; exact dir_norm hn x hv0
  obtain ⟨hT, hi⟩ := traj_spec hn.nic (x, ph)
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
    have hσ1 : t * ‖v‖ ≤ Tl 𝒩 := by
      have h5 : t * ‖v‖ ≤ 1 * 1 := mul_le_mul ht.2.le hv (norm_nonneg _) zero_le_one
      linarith [Tl_ge 𝒩]
    have h2 := back_in hn hx hp hσ0 hσ1
    rw [Prod.norm_def] at h2
    have h3 : cutS 𝒩 ((v, ((traj n (x, ph) (t * ‖v‖)).1,
        ‖v‖ • (traj n (x, ph) (t * ‖v‖)).2)) : E9) = 1 := by
      refine (cutS 𝒩).one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
      have h6 : ‖‖v‖ • (traj n (x, ph) (t * ‖v‖)).2‖ ≤ ‖(traj n (x, ph) (t * ‖v‖)).2‖ := by
        rw [norm_smul, norm_norm]
        exact mul_le_of_le_one_left (norm_nonneg _) hv
      exact max_le (hv.trans (Rl_ge 𝒩)) (max_le ((le_max_left _ _).trans h2)
        (h6.trans ((le_max_right _ _).trans h2)))
    convert (hc t).hasDerivWithinAt using 1
    simp only [VS, h3, one_smul]
    rw [smul_smul, ← sq]

end Flow

end PaperVerify.IM3

#print axioms PaperVerify.IM3.expS_quad
#print axioms PaperVerify.IM3.VS_bound
#print axioms PaperVerify.IM3.flowS_eq
