import PaperVerify.IM3Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# lem:nt (Lemma 4.1)

Rays in the travel-time parameter: `ẋ = p/n²`, `ṗ = ∇n/n`, `|p| = n` (`IsRay`), defined on an arbitrary interval
`I`.

(i) `lem_nt_i`: along a ray `d/dt (x·p) = (2n² + x·∇(n²))/(2n²) ≥ μ/(2 n_max²)`; `x·p` is strictly increasing;
  `{t ∈ I : |x(t)| < R}` is an interval, and any two of its times differ by `≤ 4R n_max³/μ`.
(ii) `lem_nt_ii`: at a time `t₀` of tangency with the sphere `|x| = r` (`r > 0`), that is, `x·p = 0`, the second
  derivative of `|x|²/2` along the ray is `≥ μ/(2 n_max⁴) > 0`, and at all other times the ray is strictly outside
  the sphere; moreover `n + x·∇n > 0` (the criterion of [SUV, Prop. 6.1]). This is the meaning of strict
  convexity of the sphere for `g = n²dx²` (positive definite second fundamental form); [SUV] is not used.
-/

open Set InnerProductSpace
open scoped Gradient RealInnerProductSpace

namespace PaperVerify.IM3

/-- A ray in the travel-time parameter -/
structure IsRay (n : E3 → ℝ) (x p : ℝ → E3) (I : Set ℝ) : Prop where
  conv : I.OrdConnected
  dx : ∀ t ∈ I, HasDerivAt x (((n (x t)) ^ 2)⁻¹ • p t) t
  dp : ∀ t ∈ I, HasDerivAt p ((n (x t))⁻¹ • ∇ n (x t)) t
  norm_p : ∀ t ∈ I, ‖p t‖ = n (x t)

/-- One half of the left-hand side of (NT): `(2n² + x·∇(n²))/(2n²)` -/
noncomputable def rate (n : E3 → ℝ) (y : E3) : ℝ :=
  (2 * n y ^ 2 + fderiv ℝ (fun z => n z ^ 2) y y) / (2 * n y ^ 2)

variable {n : E3 → ℝ} {x p : ℝ → E3} {I : Set ℝ} {nm nmax μ : ℝ}

lemma fderiv_sq (hn : Differentiable ℝ n) (y : E3) :
    fderiv ℝ (fun z => n z ^ 2) y y = 2 * n y * ⟪y, ∇ n y⟫ := by
  have h := ((hn y).hasFDerivAt.pow 2).fderiv
  rw [h]
  have e : fderiv ℝ n y y = ⟪y, ∇ n y⟫ := by
    rw [real_inner_comm, gradient, toDual_symm_apply]
  rw [← e]
  simp [mul_assoc]

lemma rate_ge (hpos : ∀ y, 0 < n y) (hmax : ∀ y, n y ≤ nmax) (hμ : 0 < μ) (hNT : NT μ n) (y : E3) :
    μ / (2 * nmax ^ 2) ≤ rate n y := by
  unfold rate
  have h1 := hpos y
  have h2 := hmax y
  have h3 := hNT y
  exact div_le_div₀ (hμ.le.trans h3) h3 (by positivity) (by gcongr)

/-- `d/dt (x·p)` -/
lemma IsRay.deriv_xp (hr : IsRay n x p I) (hn : Differentiable ℝ n) (hpos : ∀ y, 0 < n y)
    {t : ℝ} (ht : t ∈ I) : HasDerivAt (fun s => ⟪x s, p s⟫) (rate n (x t)) t := by
  have h := (hr.dx t ht).inner ℝ (hr.dp t ht)
  convert h using 1
  have h0 := (hpos (x t)).ne'
  rw [rate, fderiv_sq hn, inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hr.norm_p t ht]
  field_simp
  ring

/-- `d/dt (|x|²/2) = x·p/n²` -/
lemma IsRay.deriv_sq (hr : IsRay n x p I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => ‖x s‖ ^ 2 / 2) (((n (x t)) ^ 2)⁻¹ * ⟪x t, p t⟫) t := by
  have h := ((hr.dx t ht).norm_sq).div_const 2
  convert h using 1
  rw [real_inner_smul_right]; ring

lemma IsRay.growth (hr : IsRay n x p I) (hn : Differentiable ℝ n) (hpos : ∀ y, 0 < n y)
    (hmax : ∀ y, n y ≤ nmax) (hμ : 0 < μ) (hNT : NT μ n) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hst : s ≤ t) : μ / (2 * nmax ^ 2) * (t - s) ≤ ⟪x t, p t⟫ - ⟪x s, p s⟫ := by
  have hd := fun u (hu : u ∈ I) => hr.deriv_xp hn hpos hu
  refine hr.conv.convex.mul_sub_le_image_sub_of_le_deriv
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu => ?_) s hs t ht hst
  rw [(hd u (interior_subset hu)).deriv]
  exact rate_ge hpos hmax hμ hNT _

/-- `|x|` is nondecreasing after a time with `x·p ≥ 0` -/
lemma IsRay.norm_mono (hr : IsRay n x p I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hst : s ≤ t) (h0 : ∀ u ∈ Icc s t, 0 ≤ ⟪x u, p u⟫) : ‖x s‖ ≤ ‖x t‖ := by
  have hI : Icc s t ⊆ I := hr.conv.out hs ht
  have hm : MonotoneOn (fun u => ‖x u‖ ^ 2 / 2) (Icc s t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun u hu => (hr.deriv_sq (hI hu)).continuousAt.continuousWithinAt)
      (fun u hu => (hr.deriv_sq (hI (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [(hr.deriv_sq (hI (interior_subset hu))).deriv]
    exact mul_nonneg (by positivity) (h0 u (interior_subset hu))
  have := hm (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  exact abs_le_of_sq_le_sq' (by simp only at this; linarith) (norm_nonneg _) |>.2

/-- `|x|` is nonincreasing before a time with `x·p ≤ 0` -/
lemma IsRay.norm_anti (hr : IsRay n x p I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hst : s ≤ t) (h0 : ∀ u ∈ Icc s t, ⟪x u, p u⟫ ≤ 0) : ‖x t‖ ≤ ‖x s‖ := by
  have hI : Icc s t ⊆ I := hr.conv.out hs ht
  have hm : AntitoneOn (fun u => ‖x u‖ ^ 2 / 2) (Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun u hu => (hr.deriv_sq (hI hu)).continuousAt.continuousWithinAt)
      (fun u hu => (hr.deriv_sq (hI (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [(hr.deriv_sq (hI (interior_subset hu))).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h0 u (interior_subset hu))
  have := hm (left_mem_Icc.2 hst) (right_mem_Icc.2 hst) hst
  exact abs_le_of_sq_le_sq' (by simp only at this; linarith) (norm_nonneg _) |>.2

/-- **lem:nt (i)** -/
theorem lem_nt_i (hn : Differentiable ℝ n) (hpos : ∀ y, 0 < n y) (hmax : ∀ y, n y ≤ nmax)
    (hμ : 0 < μ) (hNT : NT μ n) (hr : IsRay n x p I) :
    (∀ t ∈ I, HasDerivAt (fun s => ⟪x s, p s⟫)
        ((2 * n (x t) ^ 2 + fderiv ℝ (fun z => n z ^ 2) (x t) (x t)) / (2 * n (x t) ^ 2)) t ∧
      μ / (2 * nmax ^ 2) ≤
        (2 * n (x t) ^ 2 + fderiv ℝ (fun z => n z ^ 2) (x t) (x t)) / (2 * n (x t) ^ 2)) ∧
    StrictMonoOn (fun s => ⟪x s, p s⟫) I ∧
    ∀ R : ℝ, {t ∈ I | ‖x t‖ < R}.OrdConnected ∧
      ∀ s ∈ {t ∈ I | ‖x t‖ < R}, ∀ t ∈ {t ∈ I | ‖x t‖ < R}, t - s ≤ 4 * R * nmax ^ 3 / μ := by
  have hM : 0 < nmax := (hpos 0).trans_le (hmax 0)
  have hc : 0 < μ / (2 * nmax ^ 2) := by positivity
  have hsm : StrictMonoOn (fun s => ⟪x s, p s⟫) I := fun s hs t ht hst => by
    have := hr.growth hn hpos hmax hμ hNT hs ht hst.le
    have h2 : 0 < μ / (2 * nmax ^ 2) * (t - s) := mul_pos hc (sub_pos.2 hst)
    show ⟪x s, p s⟫ < ⟪x t, p t⟫
    linarith
  refine ⟨fun t ht => ⟨hr.deriv_xp hn hpos ht, rate_ge hpos hmax hμ hNT _⟩, hsm, fun R => ⟨?_, ?_⟩⟩
  · refine ⟨fun s hs t ht u hu => ?_⟩
    have hu' : u ∈ I := hr.conv.out hs.1 ht.1 hu
    refine ⟨hu', ?_⟩
    rcases le_total 0 ⟪x u, p u⟫ with h0 | h0
    · refine (hr.norm_mono hu' ht.1 hu.2 fun v hv => ?_).trans_lt ht.2
      exact h0.trans (hsm.monotoneOn hu' (hr.conv.out hu' ht.1 hv) hv.1)
    · refine (hr.norm_anti hs.1 hu' hu.1 fun v hv => ?_).trans_lt hs.2
      exact (hsm.monotoneOn (hr.conv.out hs.1 hu' hv) hu' hv.2).trans h0
  · intro s hs t ht
    have hR : 0 < R := (norm_nonneg _).trans_lt hs.2
    have hb : ∀ u ∈ {t ∈ I | ‖x t‖ < R}, |⟪x u, p u⟫| ≤ R * nmax := fun u hu => by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hr.norm_p u hu.1]
      exact mul_le_mul hu.2.le (hmax _) (hpos _).le hR.le
    rcases le_total s t with hst | hst
    · have h1 := hr.growth hn hpos hmax hμ hNT hs.1 ht.1 hst
      have h2 := (abs_le.1 (hb s hs)).1
      have h3 := (abs_le.1 (hb t ht)).2
      have h4 : μ / (2 * nmax ^ 2) * (t - s) ≤ 2 * R * nmax := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h4
      rw [le_div_iff₀ hμ]
      nlinarith
    · have : 0 ≤ 4 * R * nmax ^ 3 / μ := by positivity
      linarith

/-- **lem:nt (ii)**: the sphere `|x| = r` is strictly convex -/
theorem lem_nt_ii (hn : Differentiable ℝ n) (hpos : ∀ y, 0 < n y) (hmax : ∀ y, n y ≤ nmax)
    (hμ : 0 < μ) (hNT : NT μ n) :
    (∀ y, 0 < n y + ⟪y, ∇ n y⟫) ∧
    ∀ (x p : ℝ → E3) (I : Set ℝ), IsOpen I → IsRay n x p I → ∀ t₀ ∈ I, ⟪x t₀, p t₀⟫ = 0 →
      (∃ c, μ / (2 * nmax ^ 4) ≤ c ∧ HasDerivAt (deriv fun s => ‖x s‖ ^ 2 / 2) c t₀) ∧
      ∀ t ∈ I, t ≠ t₀ → ‖x t₀‖ < ‖x t‖ := by
  have hM : 0 < nmax := (hpos 0).trans_le (hmax 0)
  refine ⟨fun y => ?_, fun x p I hI hr t₀ ht₀ h0 => ⟨?_, ?_⟩⟩
  · have h1 := hNT y
    rw [fderiv_sq hn] at h1
    have h2 := hpos y
    by_contra hc
    push Not at hc
    nlinarith
  · have hd := hr.deriv_xp hn hpos ht₀
    have hinv : DifferentiableAt ℝ (fun s => ((n (x s)) ^ 2)⁻¹) t₀ :=
      (((hn _).comp t₀ (hr.dx t₀ ht₀).differentiableAt).pow 2).inv (pow_ne_zero 2 (hpos _).ne')
    have h1 := hinv.hasDerivAt.mul hd
    refine ⟨((n (x t₀)) ^ 2)⁻¹ * rate n (x t₀), ?_, ?_⟩
    · have a1 := rate_ge hpos hmax hμ hNT (x t₀)
      have a2 : (nmax ^ 2)⁻¹ ≤ ((n (x t₀)) ^ 2)⁻¹ := by
        have := hpos (x t₀); have := hmax (x t₀); gcongr
      calc μ / (2 * nmax ^ 4) = (nmax ^ 2)⁻¹ * (μ / (2 * nmax ^ 2)) := by field_simp
        _ ≤ _ := mul_le_mul a2 a1 (by positivity) (inv_nonneg.2 (sq_nonneg _))
    · have e : (deriv fun s => ‖x s‖ ^ 2 / 2) =ᶠ[nhds t₀]
          fun s => ((n (x s)) ^ 2)⁻¹ * ⟪x s, p s⟫ := by
        filter_upwards [hI.mem_nhds ht₀] with s hs
        exact (hr.deriv_sq hs).deriv
      refine HasDerivAt.congr_of_eventuallyEq ?_ e
      have h2 := h1
      rw [h0, mul_zero, zero_add] at h2
      exact h2
  · -- strictly outside at all other times
    have hsm := (lem_nt_i hn hpos hmax hμ hNT hr).2.1
    have hcont : ∀ u ∈ I, ContinuousAt (fun u => ‖x u‖ ^ 2 / 2) u := fun u hu =>
      (hr.deriv_sq hu).continuousAt
    intro t ht hne
    have key : ‖x t₀‖ ^ 2 / 2 < ‖x t‖ ^ 2 / 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hJ : Icc t t₀ ⊆ I := hr.conv.out ht ht₀
        refine (strictAntiOn_of_deriv_neg (convex_Icc t t₀)
          (fun u hu => (hcont u (hJ hu)).continuousWithinAt) (fun u hu => ?_))
          (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
        rw [interior_Icc] at hu
        have huI := hJ (Ioo_subset_Icc_self hu)
        rw [(hr.deriv_sq huI).deriv]
        have h3 : ⟪x u, p u⟫ < ⟪x t₀, p t₀⟫ := hsm huI ht₀ hu.2
        rw [h0] at h3
        exact mul_neg_of_pos_of_neg (inv_pos.2 (pow_pos (hpos _) 2)) h3
      · have hJ : Icc t₀ t ⊆ I := hr.conv.out ht₀ ht
        refine (strictMonoOn_of_deriv_pos (convex_Icc t₀ t)
          (fun u hu => (hcont u (hJ hu)).continuousWithinAt) (fun u hu => ?_))
          (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
        rw [interior_Icc] at hu
        have huI := hJ (Ioo_subset_Icc_self hu)
        rw [(hr.deriv_sq huI).deriv]
        have h3 : ⟪x t₀, p t₀⟫ < ⟪x u, p u⟫ := hsm ht₀ huI hu.1
        rw [h0] at h3
        exact mul_pos (inv_pos.2 (pow_pos (hpos _) 2)) h3
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

end PaperVerify.IM3

#print axioms PaperVerify.IM3.lem_nt_i
#print axioms PaperVerify.IM3.lem_nt_ii
