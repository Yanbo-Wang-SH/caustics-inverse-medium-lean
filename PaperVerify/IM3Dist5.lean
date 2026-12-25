import PaperVerify.IM3Dist4

/-!
# The distance kernel of [SU04], part 5: `rhoS` is the Riemannian distance

`distR n r x y`: the infimum of the lengths `∫₀¹ n(γ)|γ'| dt`, in the metric `n²dx²`, of `C¹` curves from `x` to `y`
inside `B̄_r`.

* `geo_mem`: the connecting geodesic is itself an admissible curve, and its length is the travel time
  `rhoS n r x y` (upper bound);
* `calib`: calibration. Since `|∇_y ρ(x,y)| = |p| = n(y)` (`rho_fderiv_y`, `pS_norm`), along any admissible curve
  `d/dt ρ(x,γ(t)) ≤ n(γ)|γ'|`. The curve may touch the sphere `|y| = r`, so the calibration uses the distance
  function on a slightly larger ball `B̄_{r'}` (`r < r'`; the two functions `rhoS` agree on `B̄_r`:
  `rhoS_mono_r`). The curve may return to `x`; we take the last time `t₀` at which it is at `x`, compare on
  `(t₀, 1]`, and let `s ↓ t₀`, using `ρ(x,y) → 0` as `y → x` (`rho_small`, from the local inverse near `0`);
* **`distR_eq`**: if `SimpleBall n r`, `SimpleBall n r'`, `0 < r < r'` and `|x|, |y| ≤ r`, then
  `distR n r x y = rhoS n r x y`.

`NgOf n r ρ`: the kernel representation for a given function `ρ` of two variables;
`NgK n r = NgOf n r (rhoS n r)`; `NgD n r = NgOf n r (distR n r)`: the kernel representation of Section 7 of
[SU04] with `ρ` the Riemannian distance. **`NgD_eq_K`**.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Asymptotics
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The set of lengths (in the metric `n²dx²`) of `C¹` curves from `x` to `y` inside `B̄_r` -/
def lenSet (n : E3 → ℝ) (r : ℝ) (x y : E3) : Set ℝ :=
  {ℓ | ∃ γ : ℝ → E3, ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ (∀ t ∈ Icc (0:ℝ) 1, ‖γ t‖ ≤ r) ∧
    ℓ = ∫ t in (0:ℝ)..1, n (γ t) * ‖deriv γ t‖}

/-- The Riemannian distance of `n²dx²` on `B̄_r` -/
noncomputable def distR (n : E3 → ℝ) (r : ℝ) (x y : E3) : ℝ := sInf (lenSet n r x y)

/-- The mixed second derivatives for a given function `ρ` of two variables -/
noncomputable def MkOf (ρ : E3 → E3 → ℝ) (x y : E3) : E3 →L[ℝ] E3 :=
  fderiv ℝ (fun y' => ∇ (fun x' => ρ x' y' ^ 2 / 2) x) y

/-- The kernel representation for a given function `ρ` of two variables -/
noncomputable def NgOf (n : E3 → ℝ) (r : ℝ) (ρ : E3 → E3 → ℝ) (f : E3 → ℝ) (x : E3) : ℝ :=
  (n x ^ 3)⁻¹ * ∫ y in ball (0 : E3) r, f y * (ρ x y ^ 2)⁻¹ * |(MkOf ρ x y).det|

/-- The kernel representation of Section 7 of [SU04], with `ρ` the Riemannian distance -/
noncomputable def NgD (n : E3 → ℝ) (r : ℝ) (f : E3 → ℝ) (x : E3) : ℝ := NgOf n r (distR n r) f x

lemma NgK_eq_Of (n : E3 → ℝ) (r : ℝ) (f : E3 → ℝ) (x : E3) :
    NgK n r f x = NgOf n r (rhoS n r) f x := rfl

/-- Two functions `ρ` that agree on the open ball give the same kernel representation -/
lemma NgOf_congr (n : E3 → ℝ) {r : ℝ} {ρ₁ ρ₂ : E3 → E3 → ℝ}
    (h : ∀ x y : E3, ‖x‖ < r → ‖y‖ < r → ρ₁ x y = ρ₂ x y) (f : E3 → ℝ) {x : E3} (hx : ‖x‖ < r) :
    NgOf n r ρ₁ f x = NgOf n r ρ₂ f x := by
  have hb : ∀ z : E3, ‖z‖ < r → ∀ᶠ z' in 𝓝 z, ‖z'‖ < r := fun z hz =>
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz
  unfold NgOf
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
  have hy' := mem_ball_zero_iff.1 hy
  have hM : MkOf ρ₁ x y = MkOf ρ₂ x y := by
    unfold MkOf
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hb y hy'] with y' hy''
    have hE : (fun x' => ρ₁ x' y' ^ 2 / 2) =ᶠ[𝓝 x] fun x' => ρ₂ x' y' ^ 2 / 2 := by
      filter_upwards [hb x hx] with x' hx'
      rw [h x' y' hx' hy'']
    show ∇ (fun x' => ρ₁ x' y' ^ 2 / 2) x = ∇ (fun x' => ρ₂ x' y' ^ 2 / 2) x
    unfold gradient
    rw [hE.fderiv_eq]
  show f y * (ρ₁ x y ^ 2)⁻¹ * |(MkOf ρ₁ x y).det| = f y * (ρ₂ x y ^ 2)⁻¹ * |(MkOf ρ₂ x y).det|
  rw [hM, h x y hx hy']

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {r r' : ℝ}

lemma vS_self (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x : E3} (hx : ‖x‖ ≤ r) :
    vS n r x x = 0 := by
  unfold vS
  rw [dif_neg]
  rintro ⟨v, hv, he, hseg⟩
  exact no_loop hn hs hr0 hx hv hseg he

lemma rhoS_self (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x : E3} (hx : ‖x‖ ≤ r) :
    rhoS n r x x = 0 := by
  rw [rhoS, vS_self hn hs hr0 hx, tauS]
  simp

/-- The distance functions of the smaller and the larger ball agree on the smaller ball -/
lemma rhoS_mono_r (hn : 𝒩.mem n) (hs : SimpleBall n r) (hs' : SimpleBall n r') (hr0 : 0 < r)
    (hrr : r ≤ r') {x y : E3} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    rhoS n r x y = rhoS n r' x y := by
  have hr0' : 0 < r' := hr0.trans_le hrr
  by_cases hxy : y = x
  · rw [hxy, rhoS_self hn hs hr0 hx, rhoS_self hn hs' hr0' (hx.trans hrr)]
  · obtain ⟨hv0, hev, -⟩ := vS_spec hs hx hy hxy
    have h := vS_eq hn hs' hr0' (hx.trans hrr) hv0 (by rw [hev]; exact hy.trans hrr)
    rw [hev] at h
    rw [rhoS, rhoS, h]

lemma tauS_le (hn : 𝒩.mem n) (x v : E3) : tauS n x v ≤ |𝒩.M 0| ^ 2 * ‖v‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ‖v‖)
    (C := |𝒩.M 0| ^ 2) (f := fun σ => n (traj n (x, n x • (‖v‖⁻¹ • v)) σ).1 ^ 2) (fun σ _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hn.nic.pos _).le ((hn.nic.le _).trans (le_abs_self _)) 2)
  rw [sub_zero, abs_of_nonneg (norm_nonneg v), Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- `ρ(x,y) → 0` as `y → x` -/
lemma rho_small (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x : E3} (hx : ‖x‖ ≤ r)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ y : E3, ‖y‖ ≤ r → dist y x < δ →
      rhoS n r x y ≤ ε := by
  obtain ⟨g, hgc, hg0, hgr⟩ := exp_inv0 hn x
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = |𝒩.M 0| ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKd]; positivity
  have hgs : ∀ᶠ y in 𝓝 x, ‖g y‖ < ε / (K + 1) := by
    have h1 : Tendsto g (𝓝 x) (𝓝 0) := by
      have := hgc.tendsto
      rwa [hg0] at this
    have h2 := h1.eventually (ball_mem_nhds (0:E3) (show 0 < ε / (K + 1) by positivity))
    filter_upwards [h2] with y hy
    exact mem_ball_zero_iff.1 hy
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hgr.and hgs)
  refine ⟨δ, hδ, fun y hy hd => ?_⟩
  by_cases hxy : y = x
  · rw [hxy, rhoS_self hn hs hr0 hx]; exact hε.le
  obtain ⟨h1, h2⟩ := hδ' hd
  have hb0 : g y ≠ 0 := by
    intro h3
    rw [h3, expS_zero hn] at h1
    exact hxy h1.symm
  have h4 := vS_eq hn hs hr0 hx hb0 (by rw [h1]; exact hy)
  rw [h1] at h4
  rw [rhoS, h4]
  refine (tauS_le hn x _).trans ?_
  rw [← hKd]
  have h5 : K * ‖g y‖ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left h2.le hK0
  have h6 : K * (ε / (K + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith

set_option maxHeartbeats 800000 in
/-- Upper bound: the connecting geodesic is an admissible curve, and its length is the travel time -/
lemma geo_mem (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x y : E3}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : rhoS n r x y ∈ lenSet n r x y := by
  by_cases hxy : y = x
  · refine ⟨fun _ => x, contDiff_const, rfl, hxy.symm, fun _ _ => hx, ?_⟩
    rw [hxy, rhoS_self hn hs hr0 hx]
    simp
  obtain ⟨hv0, hev, hseg⟩ := vS_spec hs hx hy hxy
  obtain ⟨v, hvd⟩ : ∃ v, v = vS n r x y := ⟨_, rfl⟩
  rw [← hvd] at hv0 hev hseg
  obtain ⟨b, hb⟩ : ∃ b, b = n x • (‖v‖⁻¹ • v) := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z, z = traj n (x, b) := ⟨_, rfl⟩
  have hz : IsTraj n z := by rw [hzd]; exact (traj_spec hn.nic (x, b)).1
  have hz0 : z 0 = (x, b) := by rw [hzd]; exact (traj_spec hn.nic (x, b)).2
  have he : ∀ σ, ‖(z σ).2‖ = n (z σ).1 :=
    hz.energy hn.nic (s := 0) (by rw [hz0, hb]; exact dir_norm hn x hv0)
  have hρ : rhoS n r x y = ∫ σ in (0:ℝ)..‖v‖, n (z σ).1 ^ 2 := by
    rw [rhoS, ← hvd, tauS, ← hb, ← hzd]
  have hX1 : ContDiff ℝ 1 fun σ => (z σ).1 := by
    refine contDiff_one_iff_deriv.2 ⟨fun σ => (hz.d1 σ).differentiableAt, ?_⟩
    have e : deriv (fun σ => (z σ).1) = fun σ => (z σ).2 := funext fun σ => (hz.d1 σ).deriv
    rw [e]
    exact hz.cont.snd
  have hm : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * ‖v‖) ‖v‖ t := fun t => by
    simpa using (hasDerivAt_id t).mul_const ‖v‖
  have hd : ∀ t : ℝ, deriv (fun t : ℝ => (z (t * ‖v‖)).1) t = ‖v‖ • (z (t * ‖v‖)).2 := fun t =>
    ((hz.d1 _).scomp t (hm t)).deriv
  refine ⟨fun t => (z (t * ‖v‖)).1, hX1.comp (contDiff_id.mul contDiff_const), ?_, ?_, ?_, ?_⟩
  · show (z (0 * ‖v‖)).1 = x
    rw [zero_mul, hz0]
  · show (z (1 * ‖v‖)).1 = y
    rw [one_mul, ← hev, expS, ← hb, ← hzd]
  · intro t ht
    have h1 := hseg t ht
    rw [expS_smul hn x v ht.1, ← hb, ← hzd] at h1
    exact h1
  · rw [hρ]
    have h1 := intervalIntegral.smul_integral_comp_mul_right (a := (0:ℝ)) (b := 1)
      (f := fun σ => n (z σ).1 ^ 2) ‖v‖
    rw [zero_mul, one_mul] at h1
    rw [← h1, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    show ‖v‖ • n (z (t * ‖v‖)).1 ^ 2 =
      n (z (t * ‖v‖)).1 * ‖deriv (fun t : ℝ => (z (t * ‖v‖)).1) t‖
    rw [hd, norm_smul, norm_norm, he, smul_eq_mul]
    ring

set_option maxHeartbeats 1600000 in
/-- Lower bound: calibration -/
lemma calib (hn : 𝒩.mem n) (hs' : SimpleBall n r') (hr0 : 0 < r) (hrr : r < r')
    {x y : E3} (hx : ‖x‖ ≤ r) {γ : ℝ → E3} (hγ : ContDiff ℝ 1 γ) (h0 : γ 0 = x) (h1 : γ 1 = y)
    (hin : ∀ t ∈ Icc (0:ℝ) 1, ‖γ t‖ ≤ r) :
    rhoS n r' x y ≤ ∫ t in (0:ℝ)..1, n (γ t) * ‖deriv γ t‖ := by
  have hr0' : 0 < r' := hr0.trans hrr
  have hx' : ‖x‖ ≤ r' := hx.trans hrr.le
  have hc : Continuous fun t => n (γ t) * ‖deriv γ t‖ :=
    (hn.nic.cont.comp hγ.continuous).mul (hγ.continuous_deriv le_rfl).norm
  have hnn : ∀ t, 0 ≤ n (γ t) * ‖deriv γ t‖ := fun t =>
    mul_nonneg (hn.nic.pos _).le (norm_nonneg _)
  by_cases hxy : y = x
  · rw [hxy, rhoS_self hn hs' hr0' hx']
    exact intervalIntegral.integral_nonneg zero_le_one fun t _ => hnn t
  obtain ⟨G, hGd⟩ : ∃ G : ℝ → ℝ, G = fun t => ∫ τ in (0:ℝ)..t, n (γ τ) * ‖deriv γ τ‖ := ⟨_, rfl⟩
  have hG : ∀ t, HasDerivAt G (n (γ t) * ‖deriv γ t‖) t := fun t => by
    rw [hGd]; exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hG0 : ∀ t, 0 ≤ t → 0 ≤ G t := fun t ht => by
    rw [hGd]; exact intervalIntegral.integral_nonneg ht fun τ _ => hnn τ
  -- the last time at `x`
  obtain ⟨A, hAd⟩ : ∃ A : Set ℝ, A = Icc (0:ℝ) 1 ∩ γ ⁻¹' {x} := ⟨_, rfl⟩
  have hAc : IsCompact A := by
    rw [hAd]; exact isCompact_Icc.inter_right (isClosed_singleton.preimage hγ.continuous)
  have hAn : A.Nonempty := ⟨0, by rw [hAd]; exact ⟨⟨le_rfl, zero_le_one⟩, h0⟩⟩
  have ht₀ := hAc.sSup_mem hAn
  obtain ⟨t₀, ht₀d⟩ : ∃ t₀ : ℝ, t₀ = sSup A := ⟨_, rfl⟩
  rw [← ht₀d, hAd] at ht₀
  obtain ⟨⟨ht0a, ht0b⟩, ht0x⟩ := ht₀
  have ht0x' : γ t₀ = x := ht0x
  have hlt : t₀ < 1 := by
    rcases ht0b.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h, h1] at ht0x'; exact hxy ht0x'
  have hafter : ∀ t, t₀ < t → t ≤ 1 → γ t ≠ x := fun t h2 h3 h4 => by
    have h5 : t ∈ A := by rw [hAd]; exact ⟨⟨by linarith, h3⟩, h4⟩
    have h6 := le_csSup hAc.bddAbove h5
    rw [← ht₀d] at h6
    linarith
  -- comparison on `(t₀, 1]`
  have key : ∀ s, t₀ < s → s ≤ 1 → rhoS n r' x y ≤ G 1 + rhoS n r' x (γ s) := by
    intro s hs0 hs1
    have hψ : ∀ t ∈ Icc s 1, ∃ d : ℝ, 0 ≤ d ∧
        HasDerivAt (fun t => G t - rhoS n r' x (γ t)) d t := by
      intro t ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      have hne := hafter t (by linarith [ht.1]) ht.2
      have hlt' : ‖γ t‖ < r' := (hin t ⟨ht0, ht.2⟩).trans_lt hrr
      have hρ := rho_fderiv_y hn hs' hr0' hx' hlt' hne
      have hφ : HasDerivAt (fun t => rhoS n r' x (γ t))
          (⟪pS n x (vS n r' x (γ t)), deriv γ t⟫) t := by
        have := hρ.comp_hasDerivAt t (hγ.differentiable one_ne_zero t).hasDerivAt
        exact this
      obtain ⟨hv0, hev, -⟩ := vS_spec hs' hx' hlt'.le hne
      have hp : ‖pS n x (vS n r' x (γ t))‖ = n (γ t) := by
        rw [pS_norm hn x hv0, hev]
      refine ⟨_, ?_, (hG t).sub hφ⟩
      have := real_inner_le_norm (pS n x (vS n r' x (γ t))) (deriv γ t)
      rw [hp] at this
      linarith
    have hmono : MonotoneOn (fun t => G t - rhoS n r' x (γ t)) (Icc s 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s 1) (fun t ht => ?_) (fun t ht => ?_)
        (fun t ht => ?_)
      · obtain ⟨d, -, hd⟩ := hψ t ht
        exact hd.continuousAt.continuousWithinAt
      · obtain ⟨d, -, hd⟩ := hψ t (interior_subset ht)
        exact hd.differentiableAt.differentiableWithinAt
      · obtain ⟨d, hd0, hd⟩ := hψ t (interior_subset ht)
        rw [hd.deriv]; exact hd0
    have h2 := hmono ⟨le_rfl, hs1⟩ ⟨hs1, le_rfl⟩ hs1
    simp only [h1] at h2
    have h3 := hG0 s (by linarith)
    linarith
  -- let `s ↓ t₀`
  have hG1 : G 1 = ∫ t in (0:ℝ)..1, n (γ t) * ‖deriv γ t‖ := by rw [hGd]
  rw [← hG1]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, hρs⟩ := rho_small hn hs' hr0' hx' hε
  have hcont := hγ.continuous.continuousAt (x := t₀)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hδ'⟩ := hcont δ₁ hδ₁
  obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = min (t₀ + δ / 2) 1 := ⟨_, rfl⟩
  have hs0 : t₀ < s := by rw [hsd]; exact lt_min (by linarith) hlt
  have hs1 : s ≤ 1 := by rw [hsd]; exact min_le_right _ _
  have hs2 : s ≤ t₀ + δ / 2 := by rw [hsd]; exact min_le_left _ _
  have hds : dist s t₀ < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have h3 := hδ' hds
  rw [ht0x'] at h3
  have h4 := hρs (γ s) ((hin s ⟨by linarith, hs1⟩).trans hrr.le) h3
  have h8 := key s hs0 hs1
  linarith

/-- **`rhoS` is the Riemannian distance** -/
theorem distR_eq (hn : 𝒩.mem n) (hs : SimpleBall n r) (hs' : SimpleBall n r') (hr0 : 0 < r)
    (hrr : r < r') {x y : E3} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    distR n r x y = rhoS n r x y := by
  have hmem := geo_mem hn hs hr0 hx hy
  have hlow : ∀ ℓ ∈ lenSet n r x y, rhoS n r x y ≤ ℓ := by
    rintro ℓ ⟨γ, hγ, h0, h1, hin, rfl⟩
    rw [rhoS_mono_r hn hs hs' hr0 hrr.le hx hy]
    exact calib hn hs' hr0 hrr hx hγ h0 h1 hin
  exact le_antisymm (csInf_le ⟨_, fun ℓ hℓ => hlow ℓ hℓ⟩ hmem) (le_csInf ⟨_, hmem⟩ hlow)

/-- The kernel representation with the Riemannian distance equals the one with `rhoS` -/
theorem NgD_eq_K (hn : 𝒩.mem n) (hs : SimpleBall n r) (hs' : SimpleBall n r') (hr0 : 0 < r)
    (hrr : r < r') (f : E3 → ℝ) {x : E3} (hx : ‖x‖ < r) :
    NgD n r f x = NgK n r f x := by
  rw [NgD, NgK_eq_Of]
  exact NgOf_congr n (fun a c ha hc => distR_eq hn hs hs' hr0 hrr ha.le hc.le) f hx

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.geo_mem
#print axioms PaperVerify.IM3.calib
#print axioms PaperVerify.IM3.distR_eq
#print axioms PaperVerify.IM3.NgD_eq_K
