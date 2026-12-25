import PaperVerify.IM3Dist1
import PaperVerify.IM3Simp4

/-!
# From the distance kernel of [SU04] to an integral over directions, part 2: the distance function and
its first derivatives

The metric `n²dx²` is simple on `B̄_r` (`SimpleBall n r`), with `r > 0` arbitrary (there is no restriction
on the radius, since `expS n x` is smooth everywhere, `IM3Simp4`).

* `seg_bd`: a ray segment staying in `B̄_r` satisfies `|v| < Rv = 8r²/μ + 1`;
* `no_loop`: no ray segment returns to its starting point. (Item 2 of `SimpleBall` requires uniqueness only
  for `y ≠ x`; here the claim follows from item 3, from the fact that `expS n x` is a local
  diffeomorphism near `v` and near `0`, and from uniqueness);
* `vS n r x y`: the parameter `v` of the ray from `x` to `y` in `B̄_r` (`expS n x v = y`, with the whole segment
  in `B̄_r`); it is `0` for `x = y`;
* `rhoS n r x y = tauS n x (vS n r x y)`: the travel time along this ray, i.e. the distance function of `n²dx²`
  on `B̄_r` (for a simple metric the geodesic between two points staying in the ball is unique and
  minimizing; here the distance is **defined as the length of this geodesic**);
* `vS_eq`: `vS n r x (expS n x v) = v`; `rev_vS`: the symmetry `ρ(y,x) = ρ(x,y)` and the momentum on arrival of
  the reversed ray;
* `vS_fderiv`: `vS n r x` is differentiable at `y ≠ x` inside the ball, and its derivative is the inverse of
  `D(expS n x)(v)` (inverse function theorem);
* `rho_fderiv_y`: `∇_y ρ(x,y) = p` (the momentum on arrival);
* `rho_fderiv_x`: `∇_x ρ(x,y) = −n(x) v/|v|` (minus the initial momentum), by symmetry;
* **`grad_rho_sq`**: `∇_x (ρ²/2)(x,y) = −Ξ_x(v(x,y))`, `Ξ_x(v) = n(x) τ(x,v) v/|v|`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Asymptotics
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- Bound for the parameter length of a ray segment staying in `B̄_r` -/
noncomputable def Rv (𝒩 : CausticClass) (r : ℝ) : ℝ := 8 * r ^ 2 / 𝒩.μ + 1

open Classical in
/-- The parameter of the ray from `x` to `y` in `B̄_r` -/
noncomputable def vS (n : E3 → ℝ) (r : ℝ) (x y : E3) : E3 :=
  if h : ∃ v : E3, v ≠ 0 ∧ expS n x v = y ∧ ∀ s ∈ Icc (0:ℝ) 1, ‖expS n x (s • v)‖ ≤ r then h.choose
  else 0

/-- The distance of `n²dx²` on `B̄_r`: the travel time of the connecting geodesic -/
noncomputable def rhoS (n : E3 → ℝ) (r : ℝ) (x y : E3) : ℝ := tauS n x (vS n r x y)

/-- `Ξ_x(v) = n(x) τ(x,v) v/|v|` -/
noncomputable def Xi (n : E3 → ℝ) (x v : E3) : E3 := (tauS n x v * n x) • (‖v‖⁻¹ • v)

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {r : ℝ}

lemma vS_spec (hs : SimpleBall n r) {x y : E3} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxy : y ≠ x) :
    vS n r x y ≠ 0 ∧ expS n x (vS n r x y) = y ∧
      ∀ s ∈ Icc (0:ℝ) 1, ‖expS n x (s • vS n r x y)‖ ≤ r := by
  have h := ((hs.2 x hx).1 y hy hxy).exists
  unfold vS
  rw [dif_pos h]
  exact h.choose_spec

lemma seg_bd (hn : 𝒩.mem n) {x v : E3} (hv : v ≠ 0)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ‖expS n x (s • v)‖ ≤ r) : ‖v‖ < Rv 𝒩 r := by
  have h1 := seg_len hn hv h
  have hμ := 𝒩.μ_pos
  have h2 : ‖v‖ ^ 2 ≤ 8 * r ^ 2 / 𝒩.μ := by
    rw [le_div_iff₀ hμ]; linarith
  unfold Rv
  nlinarith [sq_nonneg (‖v‖ - 1 / 2)]

set_option maxHeartbeats 800000 in
/-- No ray segment returns to its starting point -/
lemma no_loop (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x v : E3} (hx : ‖x‖ ≤ r)
    (hv : v ≠ 0) (h : ∀ s ∈ Icc (0:ℝ) 1, ‖expS n x (s • v)‖ ≤ r) : expS n x v ≠ x := by
  intro hxx
  -- the local inverse near `v`
  have hsm := expS_smoothAt hn x v
  have hinj := (hs.2 x hx).2 v hv h
  obtain ⟨A, hAd⟩ : ∃ A : E3 ≃L[ℝ] E3, A = (LinearEquiv.ofInjectiveEndo
      (fderiv ℝ (expS n x) v : E3 →ₗ[ℝ] E3) hinj).toContinuousLinearEquiv := ⟨_, rfl⟩
  have hA : (A : E3 →L[ℝ] E3) = fderiv ℝ (expS n x) v := by
    rw [hAd]; ext w; rfl
  have hd : HasFDerivAt (expS n x) (A : E3 →L[ℝ] E3) v := by
    rw [hA]; exact (hsm.differentiableAt (by simp)).hasFDerivAt
  have hst : HasStrictFDerivAt (expS n x) (A : E3 →L[ℝ] E3) v :=
    hsm.hasStrictFDerivAt hd (by simp)
  have hg := hst.to_localInverse
  have hri := hst.eventually_right_inverse
  have hgv := hst.localInverse_apply_image
  rw [hxx] at hg hri hgv
  -- the local inverse near `0`
  obtain ⟨g, hgc, hg0, hgr⟩ := exp_inv0 hn x
  -- a point of the closed ball different from `x`
  obtain ⟨w, hw, hwx⟩ : ∃ w : E3, ‖w‖ ≤ r ∧ w ≠ x := by
    by_cases hx0 : x = 0
    · obtain ⟨u, hu⟩ := exists_ne (0:E3)
      have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
      refine ⟨(r * ‖u‖⁻¹) • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc,
          inv_mul_cancel₀ hun.ne', mul_one]
      · rw [hx0]
        exact smul_ne_zero (by positivity) hu
    · exact ⟨0, by rw [norm_zero]; exact hr0.le, fun h0 => hx0 h0.symm⟩
  -- a sequence of points tending to `x`
  have htend : Tendsto (fun k : ℕ => x + ((k:ℝ) + 2)⁻¹ • (w - x)) atTop (𝓝 x) := by
    have h1 : Tendsto (fun k : ℕ => ((k:ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := tendsto_const_nhds (x := x).add (h1.smul_const (w - x))
    rwa [zero_smul, add_zero] at h2
  have hne0 : ∀ᶠ y in 𝓝 x, hst.localInverse (expS n x) A v y ≠ 0 :=
    hg.hasFDerivAt.continuousAt.eventually_ne (by rw [hgv]; exact hv)
  have hneg : ∀ᶠ y in 𝓝 x, hst.localInverse (expS n x) A v y - g y ≠ 0 :=
    (hg.hasFDerivAt.continuousAt.sub hgc).eventually_ne (by
      show hst.localInverse (expS n x) A v x - g x ≠ 0
      rw [hgv, hg0, sub_zero]; exact hv)
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (htend.eventually (hri.and (hgr.and (hne0.and hneg)))).exists
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = ((k:ℝ) + 2)⁻¹ := ⟨_, rfl⟩
  rw [← htd] at hk1 hk2 hk3 hk4
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have ht0 : 0 < t := by rw [htd]; positivity
  have ht1 : t ≤ 1 := by rw [htd]; exact inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨y, hyd⟩ : ∃ y : E3, y = x + t • (w - x) := ⟨_, rfl⟩
  rw [← hyd] at hk1 hk2 hk3 hk4
  have hy : ‖y‖ ≤ r := by
    have e : y = (1 - t) • x + t • w := by rw [hyd]; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
      abs_of_pos ht0]
    have h1 := mul_le_mul_of_nonneg_left hx (by linarith : (0:ℝ) ≤ 1 - t)
    have h2 := mul_le_mul_of_nonneg_left hw ht0.le
    linarith
  have hyx : y ≠ x := by
    intro h1
    have h2 : t • (w - x) = 0 := by
      have h3 := congrArg (fun z => z - x) h1
      simpa [hyd] using h3
    rcases smul_eq_zero.1 h2 with h3 | h3
    · exact ht0.ne' h3
    · exact hwx (sub_eq_zero.1 h3)
  have hb0 : g y ≠ 0 := by
    intro h1
    rw [h1, expS_zero hn] at hk2
    exact hyx hk2.symm
  have huniq := ((hs.2 x hx).1 y hy hyx).unique
    ⟨hk3, hk1, seg_in hn hx (by rw [hk1]; exact hy)⟩
    ⟨hb0, hk2, seg_in hn hx (by rw [hk2]; exact hy)⟩
  exact hk4 (sub_eq_zero.2 huniq)

lemma vS_eq (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x v : E3}
    (hx : ‖x‖ ≤ r) (hv : v ≠ 0) (hy : ‖expS n x v‖ ≤ r) : vS n r x (expS n x v) = v := by
  have hseg := seg_in hn hx hy
  have hne := no_loop hn hs hr0 hx hv hseg
  exact ((hs.2 x hx).1 _ hy hne).unique (vS_spec hs hx hy hne) ⟨hv, rfl, hseg⟩

/-- Symmetry and the reversed ray -/
lemma rev_vS (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x y : E3}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hxy : y ≠ x) :
    rhoS n r y x = rhoS n r x y ∧
      pS n y (vS n r y x) = -(n x • (‖vS n r x y‖⁻¹ • vS n r x y)) := by
  obtain ⟨hv0, hev, -⟩ := vS_spec hs hx hy hxy
  obtain ⟨w, hw0, -, h1, h2, h3⟩ := rev_exp hn x hv0
  rw [hev] at h1 h2 h3
  have h4 : vS n r y x = w := by
    have := vS_eq hn hs hr0 hy hw0 (by rw [h1]; exact hx)
    rwa [h1] at this
  exact ⟨by rw [rhoS, rhoS, h4, h2], by rw [h4, h3]⟩

/-- `vS n r x` is differentiable inside the ball, with derivative the inverse of `D(expS n x)` -/
theorem vS_fderiv (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x y : E3}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ < r) (hxy : y ≠ x) :
    ∃ A : E3 ≃L[ℝ] E3, HasFDerivAt (expS n x) (A : E3 →L[ℝ] E3) (vS n r x y) ∧
      HasFDerivAt (vS n r x) (A.symm : E3 →L[ℝ] E3) y := by
  obtain ⟨hv0, hev, hseg⟩ := vS_spec hs hx hy.le hxy
  obtain ⟨v, hvd⟩ : ∃ v, v = vS n r x y := ⟨_, rfl⟩
  rw [← hvd] at hv0 hev hseg ⊢
  have hsm := expS_smoothAt hn x v
  have hinj := (hs.2 x hx).2 v hv0 hseg
  obtain ⟨A, hAd⟩ : ∃ A : E3 ≃L[ℝ] E3, A = (LinearEquiv.ofInjectiveEndo
      (fderiv ℝ (expS n x) v : E3 →ₗ[ℝ] E3) hinj).toContinuousLinearEquiv := ⟨_, rfl⟩
  have hA : (A : E3 →L[ℝ] E3) = fderiv ℝ (expS n x) v := by
    rw [hAd]; ext w; rfl
  have hd : HasFDerivAt (expS n x) (A : E3 →L[ℝ] E3) v := by
    rw [hA]; exact (hsm.differentiableAt (by simp)).hasFDerivAt
  have hst : HasStrictFDerivAt (expS n x) (A : E3 →L[ℝ] E3) v :=
    hsm.hasStrictFDerivAt hd (by simp)
  have hg := hst.to_localInverse
  have hri := hst.eventually_right_inverse
  have hgv := hst.localInverse_apply_image
  rw [hev] at hg hri hgv
  refine ⟨A, hd, ?_⟩
  have hne : ∀ᶠ y' in 𝓝 y, hst.localInverse (expS n x) A v y' ≠ 0 :=
    hg.hasFDerivAt.continuousAt.eventually_ne (by rw [hgv]; exact hv0)
  have hball : ∀ᶠ y' in 𝓝 y, ‖y'‖ < r :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hy
  have hE : vS n r x =ᶠ[𝓝 y] hst.localInverse (expS n x) A v := by
    filter_upwards [hne, hball, hri] with y' h1 h2 h3
    have := vS_eq hn hs hr0 hx h1 (by rw [h3]; exact h2.le)
    rwa [h3] at this
  exact hg.hasFDerivAt.congr_of_eventuallyEq hE

/-- `∇_y ρ(x,y)` is the momentum on arrival -/
theorem rho_fderiv_y (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x y : E3}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ < r) (hxy : y ≠ x) :
    HasFDerivAt (rhoS n r x) (innerSL ℝ (pS n x (vS n r x y))) y := by
  obtain ⟨A, hA1, hA2⟩ := vS_fderiv hn hs hr0 hx hy hxy
  have hv0 := (vS_spec hs hx hy.le hxy).1
  have h1 := (tau_fderiv hn x hv0 hA1).comp y hA2
  refine h1.congr_fderiv ?_
  ext w
  simp

/-- `∇_x ρ(x,y)` is minus the initial momentum -/
theorem rho_fderiv_x (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x y : E3}
    (hx : ‖x‖ < r) (hy : ‖y‖ ≤ r) (hxy : y ≠ x) :
    HasFDerivAt (fun x' => rhoS n r x' y)
      (innerSL ℝ (-(n x • (‖vS n r x y‖⁻¹ • vS n r x y)))) x := by
  have h1 := rho_fderiv_y hn hs hr0 hy hx (Ne.symm hxy)
  rw [(rev_vS hn hs hr0 hx.le hy hxy).2] at h1
  refine h1.congr_of_eventuallyEq ?_
  have hball : ∀ᶠ x' in 𝓝 x, ‖x'‖ < r :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hx
  have hne : ∀ᶠ x' in 𝓝 x, x' ≠ y := (continuousAt_id (x := x)).eventually_ne (Ne.symm hxy)
  filter_upwards [hball, hne] with x' h2 h3
  exact ((rev_vS hn hs hr0 h2.le hy (Ne.symm h3)).1).symm

/-- **`∇_x (ρ²/2)(x,y) = −Ξ_x(v(x,y))`** -/
theorem grad_rho_sq (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x y : E3}
    (hx : ‖x‖ < r) (hy : ‖y‖ ≤ r) (hxy : y ≠ x) :
    ∇ (fun x' => rhoS n r x' y ^ 2 / 2) x = -Xi n x (vS n r x y) := by
  have h1 := ((rho_fderiv_x hn hs hr0 hx hy hxy).pow 2).const_mul (1 / 2 : ℝ)
  have h2 : HasGradientAt (fun x' => rhoS n r x' y ^ 2 / 2) (-Xi n x (vS n r x y)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)).congr_fderiv ?_
    · show rhoS n r x' y ^ 2 / 2 = 1 / 2 * rhoS n r x' y ^ 2
      ring
    · ext w
      simp [Xi, rhoS, inner_neg_left, inner_smul_left] <;> ring
  exact h2.gradient

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.vS_fderiv
#print axioms PaperVerify.IM3.rho_fderiv_y
#print axioms PaperVerify.IM3.grad_rho_sq
