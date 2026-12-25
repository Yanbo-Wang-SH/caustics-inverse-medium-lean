import PaperVerify.IM3Lift1

/-!
# Appendix C, Step 1 (T1), part 2: smoothness and derivative bounds of the phase-space data

`lift_bound`: for `n ∈ 𝒩^∞` and `u` smooth and vanishing outside `B_{r₀}`, the phase-space data
`Dph n u (x, v) = X_n u (ray through x in the direction v/|v|)` is smooth near every point of
`{|x| < (1+r₀)/2, |v| = 1}`, and at these points its derivatives up to order `K` are
`≤ C·sup_{i ≤ K} sup_{S²×S²} ‖D^i (Xt n u)‖`, where `C` depends only on the class and `K`.
This is the first estimate of (eq:lift) in the paper, in sup norms.

Method: `Dph n u = Gx n u ∘ Φ` near these points, with `Φ = PLc ∘ ψ₁ ∘ iotaL n`:
`iotaL n (x, v) = (x, −n(x) m0(v))`; `ψ₁` is the time-1 flow of the truncated vector field `WL` (backward motion
along the ray over the time `Tl`); `PLc` sends a point `(y, w)` outside the medium along the straight line to the
unit sphere (with the smoothed square root `sqc`). The implicit function theorem is not used.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## A smoothed square root -/

/-- Equal to `√t` for `t ≥ c` and to zero for `t ≤ c/2` -/
noncomputable def sqc (c t : ℝ) : ℝ := Real.sqrt t * Real.smoothTransition ((2 * t - c) / c)

lemma sqc_smooth {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (sqc c) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hs : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition ((2 * t - c) / c) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const c)
  by_cases ht : 0 < t
  · exact (Real.contDiffAt_sqrt ht.ne').mul hs.contDiffAt
  · have : sqc c =ᶠ[𝓝 t] fun _ => 0 := by
      push Not at ht
      filter_upwards [Iio_mem_nhds (show t < c / 2 by linarith)] with s hs
      rw [mem_Iio] at hs
      rw [sqc, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le), mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq this

lemma sqc_eq {c t : ℝ} (hc : 0 < c) (ht : c ≤ t) : sqc c t = Real.sqrt t := by
  rw [sqc, Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_div_iff₀ hc]
  linarith

/-! ## The map landing on the unit sphere -/

section Land

variable (𝒩 : CausticClass)

noncomputable def cL : ℝ := 1 - rL 𝒩 ^ 2

lemma cL_pos : 0 < cL 𝒩 := by
  have h1 := rL_lt 𝒩
  have h2 := rL_pos 𝒩
  unfold cL
  nlinarith

/-- `(y, w) ↦ (y − (y·w − √((y·w)² − |y|² + 1)) w, −w)`, with the smoothed square root -/
noncomputable def PL (q : E6) : E6 :=
  (q.1 - (⟪q.1, q.2⟫ - sqc (cL 𝒩) (⟪q.1, q.2⟫ ^ 2 - ‖q.1‖ ^ 2 + 1)) • q.2, -q.2)

/-- `PL` after truncation -/
noncomputable def PLc (q : E6) : E6 := cutL 𝒩 q • PL 𝒩 q

lemma PL_smooth : ContDiff ℝ ∞ (PL 𝒩) := by
  have hi : ContDiff ℝ ∞ fun q : E6 => ⟪q.1, q.2⟫ := contDiff_fst.inner ℝ contDiff_snd
  have hn : ContDiff ℝ ∞ fun q : E6 => ‖q.1‖ ^ 2 := (contDiff_norm_sq ℝ).comp contDiff_fst
  have hd : ContDiff ℝ ∞ fun q : E6 => ⟪q.1, q.2⟫ ^ 2 - ‖q.1‖ ^ 2 + 1 :=
    ((hi.pow 2).sub hn).add contDiff_const
  have hs : ContDiff ℝ ∞ fun q : E6 => sqc (cL 𝒩) (⟪q.1, q.2⟫ ^ 2 - ‖q.1‖ ^ 2 + 1) :=
    (sqc_smooth (cL_pos 𝒩)).comp hd
  exact (contDiff_fst.sub ((hi.sub hs).smul contDiff_snd)).prodMk contDiff_snd.neg

lemma PLc_smooth : ContDiff ℝ ∞ (PLc 𝒩) := (cutL 𝒩).contDiff.smul (PL_smooth 𝒩)

lemma PLc_hcs : HasCompactSupport (PLc 𝒩) := (cutL 𝒩).hasCompactSupport.smul_right

end Land

/-! ## The map of the starting point -/

/-- `(x, v) ↦ (x, −n(x) m0(v))` -/
noncomputable def iotaL (n : E3 → ℝ) (z : E6) : E6 := (z.1, -(n z.1 • m0 z.2))

lemma iotaL_smooth {𝒩 : CausticClass} {n : E3 → ℝ} (hn : 𝒩.mem n) : ContDiff ℝ ∞ (iotaL n) :=
  contDiff_fst.prodMk ((hn.1.comp contDiff_fst).smul (m0_smooth.comp contDiff_snd)).neg

lemma iotaL_bound (𝒩 : CausticClass) (K : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ n, 𝒩.mem n →
    (∀ i, 1 ≤ i → i ≤ K → ∀ z, ‖iteratedFDeriv ℝ i (iotaL n) z‖ ≤ D) ∧
    ∀ z, ‖(iotaL n z).2‖ ≤ D := by
  obtain ⟨B, hB0, hB⟩ := cs_bound m0_smooth m0_hcs K
  let L : E6 →L[ℝ] E6 := (ContinuousLinearMap.inl ℝ E3 E3).comp (ContinuousLinearMap.fst ℝ E3 E3)
  let ι₂ : E3 →L[ℝ] E6 := -(ContinuousLinearMap.inr ℝ E3 E3)
  let π₁ : E6 →L[ℝ] E3 := ContinuousLinearMap.fst ℝ E3 E3
  let π₂ : E6 →L[ℝ] E3 := ContinuousLinearMap.snd ℝ E3 E3
  have hπ₁ : ‖π₁‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ E3 E3
  have hπ₂ : ‖π₂‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ E3 E3
  have hB' : ∀ a, ‖m0 a‖ ≤ B := fun a => by
    have := hB 0 (Nat.zero_le _) a; rwa [norm_iteratedFDeriv_zero] at this
  refine ⟨1 + ‖L‖ + ‖ι₂‖ * (2 ^ K * (|𝒩.M K| * B)) + |𝒩.M 0| * B, ?_, fun n hn => ⟨fun i h1 hi z => ?_,
    fun z => ?_⟩⟩
  · have : 0 ≤ ‖L‖ + ‖ι₂‖ * (2 ^ K * (|𝒩.M K| * B)) + |𝒩.M 0| * B := by positivity
    linarith
  · have g1 : ContDiff ℝ ∞ fun z => n (π₁ z) := hn.1.comp π₁.contDiff
    have g2 : ContDiff ℝ ∞ fun z => m0 (π₂ z) := m0_smooth.comp π₂.contDiff
    have g : ContDiff ℝ ∞ fun z => n (π₁ z) • m0 (π₂ z) := g1.smul g2
    have e : iotaL n = (fun z => L z) + fun z => ι₂ (n (π₁ z) • m0 (π₂ z)) := by
      funext z
      simp [iotaL, L, ι₂, π₁, π₂]
    have sL : ContDiff ℝ ∞ fun z => L z := L.contDiff
    have s2 : ContDiff ℝ ∞ fun z => ι₂ (n (π₁ z) • m0 (π₂ z)) := ι₂.contDiff.comp g
    have t : ∀ {f : E6 → E6}, ContDiff ℝ ∞ f → ContDiffAt ℝ i f z := fun hf =>
      hf.contDiffAt.of_le (by exact_mod_cast le_top)
    rw [e, iteratedFDeriv_add_apply (t sL) (t s2)]
    have b1 : ‖iteratedFDeriv ℝ i (fun z => L z) z‖ ≤ ‖L‖ := by
      rcases Nat.lt_or_ge i 2 with h2 | h2
      · obtain rfl : i = 1 := by omega
        rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
      · rw [show (fun z => L z) = (L : E6 → E6) from rfl, ODE.iteratedFDeriv_clm_eq_zero L z h2,
          norm_zero]
        exact norm_nonneg _
    have b0 : ∀ j ≤ K, ‖iteratedFDeriv ℝ j (fun z => n (π₁ z)) z‖ ≤ |𝒩.M K| := fun j hj =>
      ((ODE.norm_iteratedFDeriv_comp_contraction hn.1 π₁ hπ₁ z (by exact_mod_cast le_top)).trans
        (hn.2.2.2.1 K j hj _)).trans (le_abs_self _)
    have b0' : ∀ j ≤ K, ‖iteratedFDeriv ℝ j (fun z => m0 (π₂ z)) z‖ ≤ B := fun j hj =>
      (ODE.norm_iteratedFDeriv_comp_contraction m0_smooth π₂ hπ₂ z (by exact_mod_cast le_top)).trans
        (hB j hj _)
    have b2 : ‖iteratedFDeriv ℝ i (fun z => ι₂ (n (π₁ z) • m0 (π₂ z))) z‖ ≤
        ‖ι₂‖ * (2 ^ K * (|𝒩.M K| * B)) :=
      (iter_clm ι₂ g i z).trans (mul_le_mul_of_nonneg_left (iter_smul g1 g2 b0 b0' hi)
        (norm_nonneg _))
    have b4 : 0 ≤ |𝒩.M 0| * B := by positivity
    calc _ ≤ ‖L‖ + ‖ι₂‖ * (2 ^ K * (|𝒩.M K| * B)) := (norm_add_le _ _).trans (add_le_add b1 b2)
      _ ≤ _ := by linarith
  · show ‖-(n z.1 • m0 z.2)‖ ≤ _
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (hn.nic.pos _)]
    have b5 : n z.1 * ‖m0 z.2‖ ≤ |𝒩.M 0| * B :=
      mul_le_mul ((hn.nic.le _).trans (le_abs_self _)) (hB' _) (norm_nonneg _) (abs_nonneg _)
    have b7 : 0 ≤ ‖L‖ + ‖ι₂‖ * (2 ^ K * (|𝒩.M K| * B)) := by positivity
    linarith

/-! ## The main statement -/

/-- **T1: smoothness and lift of the phase-space data (the first estimate of (eq:lift) in the paper, in
sup norms)** -/
theorem lift_bound (𝒩 : CausticClass) (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → ∀ u : E3 → ℝ,
    ContDiff ℝ ∞ u → (∀ x, 𝒩.r₀ ≤ ‖x‖ → u x = 0) →
    (∀ z : E6, ‖z.1‖ < rL 𝒩 → ‖z.2‖ = 1 → ContDiffAt ℝ ∞ (Dph n u) z) ∧
    ∀ A : ℝ, (∀ i ≤ K, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 → ‖iteratedFDeriv ℝ i (Xt n u) q‖ ≤ A) →
      ∀ i ≤ K, ∀ z : E6, ‖z.1‖ < rL 𝒩 → ‖z.2‖ = 1 →
        ‖iteratedFDeriv ℝ i (Dph n u) z‖ ≤ C * A := by
  obtain ⟨B, hB0, hB⟩ := WL_bound 𝒩 (K + 1)
  obtain ⟨C₁, hC₁⟩ := ODE.flow_bound K (E := E6) B
  obtain ⟨D, hD1, hD⟩ := iotaL_bound 𝒩 K
  obtain ⟨BP, hBP0, hBP⟩ := cs_bound (PLc_smooth 𝒩) (PLc_hcs 𝒩) K
  obtain ⟨Kg, -, HKg⟩ := Gx_bound 𝒩 0
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = max (|C₁|) (1 + D + B) := ⟨_, rfl⟩
  obtain ⟨D₂, hD₂⟩ : ∃ D₂ : ℝ, D₂ = max 1 (K.factorial * C₂ * D ^ K) := ⟨_, rfl⟩
  obtain ⟨D₃, hD₃⟩ : ∃ D₃ : ℝ, D₃ = max 1 (K.factorial * BP * D₂ ^ K) := ⟨_, rfl⟩
  have hD₂1 : 1 ≤ D₂ := by rw [hD₂]; exact le_max_left _ _
  have hD₃1 : 1 ≤ D₃ := by rw [hD₃]; exact le_max_left _ _
  refine ⟨K.factorial * D₃ ^ K, by positivity, fun n hn u hu u0 => ?_⟩
  obtain ⟨ψ, h0, hd⟩ := flowL_exists hn
  have hsm : ContDiff ℝ ∞ (ψ 1) := contDiff_infty.2 fun k =>
    ODE.flow_contDiff k ((WL_smooth hn).of_le (by exact_mod_cast le_top)) (WL_hcs n) zero_le_one h0
      (fun q => continuous_iff_continuousAt.2 fun t => (hd q t).continuousAt)
      (fun q t _ => (hd q t).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have f1 := hC₁ ((WL_smooth hn).of_le (by exact_mod_cast le_top)) (WL_hcs n)
    (fun i hi z => hB n hn i hi z) h0
    (fun q => continuous_iff_continuousAt.2 fun t => (hd q t).continuousAt)
    (fun q t _ => (hd q t).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have f2 : ∀ q, ‖ψ 1 q - q‖ ≤ B := fun q => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => ψ t q) (a := 0) (b := 1)
      (C := B) (fun t _ => (hd q t).hasDerivWithinAt) (fun t _ => by
        have := hB n hn 0 (Nat.zero_le _) (ψ t q); rwa [norm_iteratedFDeriv_zero] at this)
      1 ⟨zero_le_one, le_rfl⟩
    simpa [h0] using this
  have hιs := iotaL_smooth hn
  have hψι : ContDiff ℝ ∞ fun z => ψ 1 (iotaL n z) := hsm.comp hιs
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : E6 → E6, Φ = fun z => PLc 𝒩 (ψ 1 (iotaL n z)) := ⟨_, rfl⟩
  have hΦx : ∀ z, Φ z = PLc 𝒩 (ψ 1 (iotaL n z)) := fun z => by rw [hΦd]
  have hΦs : ContDiff ℝ ∞ Φ := by rw [hΦd]; exact (PLc_smooth 𝒩).comp hψι
  have hGs : ContDiff ℝ ∞ (Gx n u) := (HKg n hn u hu u0).1
  -- pointwise: `Φ z ∈ S² × S²` and `Dph = Gx ∘ Φ`
  have key : ∀ z : E6, ‖z.1‖ < rL 𝒩 → 3 / 4 < ‖z.2‖ ^ 2 → ‖z.2‖ ^ 2 < 5 / 4 →
      ‖(Φ z).1‖ = 1 ∧ ‖(Φ z).2‖ = 1 ∧ Dph n u z = Gx n u (Φ z) := by
    intro z hx hv1 hv2
    have hv : chS z.2 ≠ 0 := by rw [chS_one hv1.le hv2.le]; exact one_ne_zero
    obtain ⟨y, w, e1, e2, e3, e4, e5, e6⟩ := lift_point hn hx hv
    have hx1 : ‖z.1‖ ≤ 1 := hx.le.trans (rL_lt 𝒩).le
    have hp : ‖-(n z.1 • m0 z.2)‖ = n z.1 := by
      rw [(m0_eq hv).1, norm_neg, norm_smul, (m0_eq hv).2, mul_one, Real.norm_eq_abs,
        abs_of_pos (hn.nic.pos _)]
    have hψ : ψ 1 (iotaL n z) = (y, w) := by
      rw [show iotaL n z = (z.1, -(n z.1 • m0 z.2)) from rfl, flowL_eq hn h0 hd hx1 hp, e1]
    have hcut : cutL 𝒩 ((y, w) : E6) = 1 :=
      (cutL 𝒩).one_of_mem_closedBall (mem_closedBall_zero_iff.2 e2)
    have hsq : sqc (cL 𝒩) (⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1) = Real.sqrt (⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1) :=
      sqc_eq (cL_pos 𝒩) e4
    obtain ⟨a, had⟩ : ∃ a, a = y - (⟪y, w⟫ - Real.sqrt (⟪y, w⟫ ^ 2 - ‖y‖ ^ 2 + 1)) • w :=
      ⟨_, rfl⟩
    rw [← had] at e5 e6
    have hΦ : Φ z = (a, -w) := by
      rw [hΦx, hψ, PLc, hcut, one_smul, had, ← hsq]
      rfl
    have ha2 : (3 : ℝ) / 4 ≤ ‖a‖ ^ 2 ∧ ‖a‖ ^ 2 ≤ 5 / 4 := by rw [e5]; norm_num
    have hw2 : (3 : ℝ) / 4 ≤ ‖-w‖ ^ 2 ∧ ‖-w‖ ^ 2 ≤ 5 / 4 := by rw [norm_neg, e3]; norm_num
    refine ⟨by rw [hΦ]; exact e5, by rw [hΦ]; show ‖-w‖ = 1; rw [norm_neg, e3], ?_⟩
    rw [hΦ]
    show Xr n u z.1 (n z.1 • (‖z.2‖⁻¹ • z.2)) =
      chS a * chS (-w) * Xr n u (‖a‖⁻¹ • a) (‖-w‖⁻¹ • -w)
    rw [chS_one ha2.1 ha2.2, chS_one hw2.1 hw2.2, one_mul, one_mul, e5, norm_neg, e3, inv_one,
      one_smul, one_smul]
    exact (e6 u).symm
  have o1 : IsOpen {z : E6 | ‖z.1‖ < rL 𝒩} := isOpen_lt (by fun_prop) continuous_const
  have o2 : IsOpen {z : E6 | 3 / 4 < ‖z.2‖ ^ 2 ∧ ‖z.2‖ ^ 2 < 5 / 4} := by
    have hc : Continuous fun z : E6 => ‖z.2‖ ^ 2 := by fun_prop
    exact isOpen_Ioo.preimage hc
  have hev : ∀ z : E6, ‖z.1‖ < rL 𝒩 → ‖z.2‖ = 1 → Dph n u =ᶠ[𝓝 z] fun z => Gx n u (Φ z) := by
    intro z hz1 hz2
    filter_upwards [o1.mem_nhds hz1, o2.mem_nhds (by rw [mem_setOf_eq, hz2]; norm_num)]
      with z' h1 h2
    exact (key z' h1 h2.1 h2.2).2.2
  refine ⟨fun z hz1 hz2 => ((hGs.comp hΦs).contDiffAt).congr_of_eventuallyEq (hev z hz1 hz2), ?_⟩
  intro A hA i hi z hz1 hz2
  obtain ⟨k1, k2, -⟩ := key z hz1 (by rw [hz2]; norm_num) (by rw [hz2]; norm_num)
  have hx1 : ‖z.1‖ ≤ 1 := hz1.le.trans (rL_lt 𝒩).le
  obtain ⟨hDi, hDv⟩ := hD n hn
  have f3 : ∀ j ≤ K, ‖iteratedFDeriv ℝ j (ψ 1) (iotaL n z)‖ ≤ C₂ := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero, hC₂]
      refine le_trans ?_ (le_max_right _ _)
      have h1 := f2 (iotaL n z)
      have h2 : ‖iotaL n z‖ ≤ 1 + D := by
        rw [Prod.norm_def]
        exact max_le (by show ‖z.1‖ ≤ 1 + D; linarith) (by linarith [hDv z])
      have h3 := norm_le_norm_add_norm_sub' (ψ 1 (iotaL n z)) (iotaL n z)
      linarith
    · rw [hC₂]
      exact ((f1 j hj0 hj _).trans (le_abs_self _)).trans (le_max_left _ _)
  have f4 : ∀ j, 1 ≤ j → j ≤ K → ‖iteratedFDeriv ℝ j (fun z => ψ 1 (iotaL n z)) z‖ ≤ D₂ :=
    fun j _ hj => by
      rw [hD₂]
      exact (iter_comp hsm hιs hD1 f3 (fun j h1 h2 => hDi j h1 h2 z) hj).trans (le_max_right _ _)
  have f5 : ∀ j, 1 ≤ j → j ≤ K → ‖iteratedFDeriv ℝ j Φ z‖ ≤ D₃ := fun j _ hj => by
    rw [hD₃, hΦd]
    exact (iter_comp (PLc_smooth 𝒩) hψι hD₂1 (fun l hl => hBP l hl _) f4 hj).trans
      (le_max_right _ _)
  have f6 : ∀ j ≤ K, ‖iteratedFDeriv ℝ j (Gx n u) (Φ z)‖ ≤ A := fun j hj => by
    rw [← Xt_Gx_iter n u j k1 k2]
    exact hA j hj _ k1 k2
  rw [((hev z hz1 hz2).iteratedFDeriv ℝ i).eq_of_nhds]
  refine (iter_comp hGs hΦs hD₃1 f6 f5 hi).trans (le_of_eq ?_)
  ring

end PaperVerify.IM3

#print axioms PaperVerify.IM3.lift_bound
