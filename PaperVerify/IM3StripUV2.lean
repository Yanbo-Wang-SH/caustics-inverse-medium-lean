import PaperVerify.IM3Sob1
import PaperVerify.IM3StripUV

/-!
# Appendix C, Step 2: the local estimate of [UV] in the weighted Sobolev form of the original

* `wtU xt c z y`: the weight `e^{−z/𝗑}`, `𝗑 = x̃ + c`, equal to zero for `𝗑 ≤ 0` (smooth everywhere).
* `UVSobAt 𝒩 n₀ q₀`, `UVSob 𝒩`: the main theorem of [UV] and the remarks after it (**published result,
  hypothesis**). At `q₀` there are a smooth `x̃` with `x̃(q₀) = 0`, `∇x̃(q₀) = q₀/|q₀|`, and `c, z > 0`, such that for
  `ρ` close to `|q₀|` and `u` smooth with support in `|x| ≤ ρ`, on the lens `O = {𝗑 > 0, |x| ≤ ρ}`
  `‖e^{−z/𝗑}u/n‖²_{H^s(O)} ≤ C_s ‖I_g(u/n)‖²_{H^{s+1}}`,
  uniformly on a `C^N` neighbourhood of `n₀` and for nearby layers.
  The norm of the data on the right is written on the unit sphere bundle: the `L²` norm, with respect to `dx dσ`,
  of all derivatives of `Dph n u` (derivatives in `ℝ⁶` of the extension homogeneous of degree zero) on
  `{|x − q₀| < c₂, |x| < r₀'} × S²`.
* **`uvAt_of_sob : UVSobAt 𝒩 n₀ q₀ → UVAt 𝒩 n₀ q₀`**: the arguments of Appendix C, Step 2, of the paper: a sup bound
  of the data gives an `L²` bound (bounded volume); the Sobolev embedding (`sob_iter`, here `H^{s+2} ⊂ C^s`); and
  the removal of the weight by multiplication with `n e^{z/𝗑}` on the set `𝗑 ≥ c/2` (smooth everywhere after
  truncation).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The weight `e^{−z/(x̃+c)}`, equal to zero for `x̃ + c ≤ 0` -/
noncomputable def wtU (xt : E3 → ℝ) (c z : ℝ) (y : E3) : ℝ := expNegInvGlue ((xt y + c) / z)

/-- The main theorem of [UV] and the remarks after it, in weighted Sobolev form (published result, hypothesis) -/
def UVSobAt (𝒩 : CausticClass) (n₀ : E3 → ℝ) (q₀ : E3) : Prop :=
  ∃ (xt : E3 → ℝ) (c z c₂ κ ε : ℝ) (N : ℕ), ContDiff ℝ ∞ xt ∧ xt q₀ = 0 ∧
    ∇ xt q₀ = ‖q₀‖⁻¹ • q₀ ∧ 0 < c ∧ 0 < z ∧ 0 < c₂ ∧ 0 < κ ∧ 0 < ε ∧ ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, 𝒩.mem n → CjBound N (n - n₀) ε → ∀ ρ : ℝ, |ρ - ‖q₀‖| < κ → ρ ≤ 𝒩.r₀ →
    ∀ u : E3 → ℝ, ContDiff ℝ ∞ u → (∀ x, ρ ≤ ‖x‖ → u x = 0) →
    IntegrableOn (fun p : E3 × S2 => ∑ j ∈ Finset.range (s + 2),
        ‖iteratedFDeriv ℝ j (Dph n u) (p.1, (p.2 : E3))‖ ^ 2)
      {p : E3 × S2 | ‖p.1 - q₀‖ < c₂ ∧ ‖p.1‖ < rL 𝒩} ((volume : Measure E3).prod sigma2) →
    ∫ y in {y : E3 | 0 < xt y + c ∧ ‖y‖ ≤ ρ}, ∑ j ∈ Finset.range (s + 1),
        ‖iteratedFDeriv ℝ j (fun y => wtU xt c z y * (u y / n y)) y‖ ^ 2 ≤
      C * ∫ p in {p : E3 × S2 | ‖p.1 - q₀‖ < c₂ ∧ ‖p.1‖ < rL 𝒩},
        ∑ j ∈ Finset.range (s + 2), ‖iteratedFDeriv ℝ j (Dph n u) (p.1, (p.2 : E3))‖ ^ 2
        ∂((volume : Measure E3).prod sigma2)

/-- [UV]: at every `0 < |q₀| ≤ r₀` for every `n₀ ∈ 𝒩^∞` (published result, hypothesis) -/
def UVSob (𝒩 : CausticClass) : Prop :=
  ∀ n₀, 𝒩.mem n₀ → ∀ q₀ : E3, 0 < ‖q₀‖ → ‖q₀‖ ≤ 𝒩.r₀ → UVSobAt 𝒩 n₀ q₀

set_option maxHeartbeats 3200000 in
/-- **The estimate of [UV] in weighted Sobolev form implies the sup-norm form** -/
theorem uvAt_of_sob (𝒩 : CausticClass) {n₀ : E3 → ℝ} {q₀ : E3} (hq0 : 0 < ‖q₀‖)
    (hq1 : ‖q₀‖ ≤ 𝒩.r₀) (H : UVSobAt 𝒩 n₀ q₀) : UVAt 𝒩 n₀ q₀ := by
  obtain ⟨xt, c, z, c₂, κ, ε, N, hxs, hx0, -, hc, hz, hc₂, hκ, hε, H⟩ := H
  obtain ⟨d, hd, hdx⟩ := Metric.continuousAt_iff.1 (hxs.continuous.continuousAt (x := q₀))
    (c / 2) (by positivity)
  have hpos : ∀ y : E3, dist y q₀ < d → c / 2 < xt y + c := fun y hy => by
    have h1 := hdx hy
    rw [hx0, Real.dist_eq, sub_zero, abs_lt] at h1
    linarith [h1.1]
  obtain ⟨c₁, hc₁d⟩ : ∃ c₁ : ℝ, c₁ = min (d / 8) (min κ (‖q₀‖ / 2)) := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := by rw [hc₁d]; exact lt_min (by positivity) (lt_min hκ (by positivity))
  have hc₁a : c₁ ≤ d / 8 := by rw [hc₁d]; exact min_le_left _ _
  have hc₁b : c₁ ≤ κ := by rw [hc₁d]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc₁c : c₁ ≤ ‖q₀‖ / 2 := by rw [hc₁d]; exact (min_le_right _ _).trans (min_le_right _ _)
  -- `e^{z/𝗑}` after truncation
  obtain ⟨b, hbd⟩ : ∃ b : ContDiffBump q₀, b = ⟨d / 4, d / 2, by positivity, by linarith⟩ :=
    ⟨_, rfl⟩
  have hbO : b.rOut = d / 2 := by rw [hbd]
  have hbI : b.rIn = d / 4 := by rw [hbd]
  obtain ⟨E, hEd⟩ : ∃ E : E3 → ℝ, E = fun y => b y * Real.exp (z / (xt y + c)) := ⟨_, rfl⟩
  have hEx : ∀ y, E y = b y * Real.exp (z / (xt y + c)) := fun y => by rw [hEd]
  have hEs : ContDiff ℝ ∞ E := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : dist y q₀ < d
    · rw [hEd]
      have hne : xt y + c ≠ 0 := by have := hpos y hy; linarith
      exact b.contDiffAt.mul ((contDiffAt_const.div (hxs.contDiffAt.add contDiffAt_const) hne).exp)
    · have hev : E =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        have ho : IsOpen {y' : E3 | d / 2 < dist y' q₀} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [ho.mem_nhds (show d / 2 < dist y q₀ by rw [not_lt] at hy; linarith)]
          with y' hy'
        rw [hEx, b.zero_of_le_dist (by rw [hbO]; exact le_of_lt hy'), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hEcs : HasCompactSupport E := by
    rw [hEd]; exact b.hasCompactSupport.mul_right
  obtain ⟨μW, hμWd⟩ : ∃ μW : Measure (E3 × S2), μW = (volume : Measure E3).prod sigma2 :=
    ⟨_, rfl⟩
  obtain ⟨Ws, hWsd⟩ : ∃ Ws : Set (E3 × S2), Ws = {p | ‖p.1 - q₀‖ < c₂ ∧ ‖p.1‖ < rL 𝒩} :=
    ⟨_, rfl⟩
  have hWo : IsOpen Ws := by
    rw [hWsd]
    exact (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
      (isOpen_lt continuous_fst.norm continuous_const)
  have hWfin : μW Ws ≠ ⊤ := by
    have hsub : Ws ⊆ ball q₀ c₂ ×ˢ (univ : Set S2) := fun p hp => by
      rw [hWsd] at hp
      exact ⟨by rw [mem_ball, dist_eq_norm]; exact hp.1, mem_univ _⟩
    refine ((measure_mono hsub).trans_lt ?_).ne
    rw [hμWd, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_ball_lt_top (measure_lt_top _ _)
  obtain ⟨W, hWd⟩ : ∃ W : ℝ, W = μW.real Ws := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hWd]; exact measureReal_nonneg
  obtain ⟨HT0, -, HTs⟩ := lift_bound 𝒩 0
  refine ⟨c₁, c₂, ε, N, hc₁, hc₂, hε, fun s => ?_⟩
  obtain ⟨C, hC0, HC⟩ := H (s + 2)
  obtain ⟨BE, hBE0, hBE⟩ := cs_bound hEs hEcs s
  obtain ⟨Ks, hKs0, HKs⟩ := sob_iter (R := d / 8) (by positivity)
  obtain ⟨cd, hcdd⟩ : ∃ cd : ℝ, cd = ((s + 2 + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hcd0 : 0 ≤ cd := by rw [hcdd]; exact Nat.cast_nonneg _
  obtain ⟨T, hTd⟩ : ∃ T : ℝ, T = Ks * Real.sqrt (3 * (C * (cd * W))) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hTd]; positivity
  refine ⟨2 ^ s * (|𝒩.M s| * (2 ^ s * (BE * T))), by positivity, ?_⟩
  intro n hn hnn ρ hρ1 hρ2 u hu u0 A hA i hi x hx
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E3 (zero_le_one' ℝ)
  have hrL := rL_gt 𝒩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _) (q₀, e₀)
    (by show ‖q₀ - q₀‖ < c₂; rw [sub_self, norm_zero]; exact hc₂)
    (by show ‖q₀‖ < rL 𝒩; linarith) he₀)
  have hρ0 : 0 < ρ := by
    rw [abs_lt] at hρ1; linarith [hρ1.1]
  have u0r : ∀ x, 𝒩.r₀ ≤ ‖x‖ → u x = 0 := fun x hx => u0 x (hρ2.trans hx)
  have hsm := (HTs n hn u hu u0r).1
  -- the `L²` bound of the data
  obtain ⟨gd, hgdd⟩ : ∃ gd : E3 × S2 → ℝ, gd = fun p => ∑ j ∈ Finset.range (s + 2 + 2),
      ‖iteratedFDeriv ℝ j (Dph n u) (p.1, (p.2 : E3))‖ ^ 2 := ⟨_, rfl⟩
  have hgb : ∀ p ∈ Ws, gd p ≤ cd * A ^ 2 := fun p hp => by
    rw [hWsd] at hp
    rw [hgdd, hcdd]
    have h1 : ∀ j ∈ Finset.range (s + 2 + 2),
        ‖iteratedFDeriv ℝ j (Dph n u) (p.1, (p.2 : E3))‖ ^ 2 ≤ A ^ 2 := fun j hj =>
      pow_le_pow_left₀ (norm_nonneg _) (hA j (by have := Finset.mem_range.1 hj; omega)
        (p.1, (p.2 : E3)) hp.1 hp.2 (mem_sphere_zero_iff_norm.1 p.2.2)) 2
    have h2 := Finset.sum_le_card_nsmul _ _ _ h1
    rw [Finset.card_range, nsmul_eq_mul] at h2
    exact h2
  have hg0 : ∀ p, 0 ≤ gd p := fun p => by
    rw [hgdd]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hgc : ContinuousOn gd Ws := by
    rw [hgdd]
    refine continuousOn_finsetSum _ fun j _ => ?_
    intro p hp
    rw [hWsd] at hp
    have h1 : ContinuousAt (iteratedFDeriv ℝ j (Dph n u)) (p.1, (p.2 : E3)) :=
      (hsm (p.1, (p.2 : E3)) hp.2 (mem_sphere_zero_iff_norm.1 p.2.2)).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_top)
    have h2 : Continuous fun p : E3 × S2 => ((p.1, (p.2 : E3)) : E6) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have h3 : ContinuousAt (fun p : E3 × S2 => iteratedFDeriv ℝ j (Dph n u) (p.1, (p.2 : E3))) p :=
      ContinuousAt.comp (g := iteratedFDeriv ℝ j (Dph n u)) h1 h2.continuousAt
    exact (h3.norm.pow 2).continuousWithinAt
  have hci : IntegrableOn (fun _ : E3 × S2 => cd * A ^ 2) Ws μW :=
    Measure.integrableOn_of_bounded hWfin aestronglyMeasurable_const
      (Eventually.of_forall fun _ => le_of_eq rfl)
  have hgi : IntegrableOn gd Ws μW :=
    Integrable.mono' hci (hgc.aestronglyMeasurable hWo.measurableSet)
      ((ae_restrict_mem hWo.measurableSet).mono fun p hp => by
        rw [Real.norm_of_nonneg (hg0 p)]; exact hgb p hp)
  have hgI : ∫ p in Ws, gd p ∂μW ≤ cd * A ^ 2 * W := by
    have h1 := setIntegral_mono_on hgi hci hWo.measurableSet hgb
    rw [setIntegral_const, smul_eq_mul, ← hWd] at h1
    linarith
  -- the weighted function
  obtain ⟨w, hwd⟩ : ∃ w : E3 → ℝ, w = fun y => wtU xt c z y * (u y / n y) := ⟨_, rfl⟩
  have hwx : ∀ y, w y = wtU xt c z y * (u y / n y) := fun y => by rw [hwd]
  have hws : ContDiff ℝ ∞ w := by
    rw [hwd]
    have h1 : ContDiff ℝ ∞ (wtU xt c z) :=
      (expNegInvGlue.contDiff (n := ⊤)).comp ((hxs.add contDiff_const).div_const z)
    exact h1.mul (hu.div hn.1 fun y => (hn.nic.pos y).ne')
  have hw0 : ∀ y, ρ ≤ ‖y‖ → w y = 0 := fun y hy => by
    rw [hwx, u0 y hy, zero_div, mul_zero]
  obtain ⟨Sw, hSwd⟩ : ∃ Sw : E3 → ℝ, Sw = fun y => ∑ j ∈ Finset.range (s + 2 + 1),
      ‖iteratedFDeriv ℝ j w y‖ ^ 2 := ⟨_, rfl⟩
  have hSwc : Continuous Sw := by
    rw [hSwd]; exact continuous_finsetSum _ fun j _ => (iter_cont hws j).pow 2
  have hSw0 : ∀ y, 0 ≤ Sw y := fun y => by
    rw [hSwd]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSwz : ∀ y, ρ < ‖y‖ → Sw y = 0 := fun y hy => by
    rw [hSwd]
    exact Finset.sum_eq_zero fun j _ => by
      rw [iter_zero_of_ge hws hρ0 hw0 j hy.le, norm_zero]; norm_num
  obtain ⟨O, hOd⟩ : ∃ O : Set E3, O = {y | 0 < xt y + c ∧ ‖y‖ ≤ ρ} := ⟨_, rfl⟩
  have hmain : ∫ y in O, Sw y ≤ C * (cd * A ^ 2 * W) := by
    have h1 := HC n hn hnn ρ (hρ1.trans_le hc₁b) hρ2 u hu u0 (by
      rw [← hgdd, ← hWsd, ← hμWd]; exact hgi)
    rw [← hgdd, ← hWsd, ← hμWd, ← hwd, ← hOd] at h1
    have h2 : ∫ y in O, Sw y = ∫ y in O, ∑ j ∈ Finset.range (s + 2 + 1),
        ‖iteratedFDeriv ℝ j w y‖ ^ 2 := by rw [hSwd]
    rw [h2]
    exact h1.trans (mul_le_mul_of_nonneg_left hgI hC0)
  have hOi : IntegrableOn Sw O :=
    (hSwc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) ρ)).mono_set
      fun y hy => by rw [hOd] at hy; exact mem_closedBall_zero_iff.2 hy.2
  -- the Sobolev embedding
  have hxd : dist x q₀ < d / 8 := by rw [dist_eq_norm]; linarith
  obtain ⟨Mw, hMwd⟩ : ∃ Mw : ℝ, Mw = Real.sqrt (3 * (C * (cd * W))) * A := ⟨_, rfl⟩
  have hMw0 : 0 ≤ Mw := by rw [hMwd]; positivity
  have hMw2 : Mw ^ 2 = 3 * (C * (cd * A ^ 2 * W)) := by
    rw [hMwd, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hwb : ∀ j ≤ s, ‖iteratedFDeriv ℝ j w x‖ ≤ T * A := by
    intro j hj
    have hsub : ball x (d / 8) ∩ closedBall (0 : E3) ρ ⊆ O := fun y hy => by
      rw [hOd]
      have h1 : dist y q₀ < d := by
        have := dist_triangle y x q₀
        have := mem_ball.1 hy.1
        linarith
      exact ⟨by have := hpos y h1; linarith, mem_closedBall_zero_iff.1 hy.2⟩
    have h1 : ∫ y in ball x (d / 8), Sw y ≤ ∫ y in O, Sw y := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
        (s := ball x (d / 8) ∩ closedBall (0 : E3) ρ) inter_subset_left (fun y hy => by
          refine hSwz y ?_
          by_contra hc'
          exact hy.2 ⟨hy.1, mem_closedBall_zero_iff.2 (not_lt.1 hc')⟩)]
      exact setIntegral_mono_set hOi (Eventually.of_forall hSw0)
        (Eventually.of_forall fun y hy => hsub hy)
    have hc3 : Continuous fun y => ∑ k ∈ Finset.range 3, ‖iteratedFDeriv ℝ (j + k) w y‖ ^ 2 :=
      continuous_finsetSum _ fun k _ => (iter_cont hws (j + k)).pow 2
    have hc4 : Continuous fun y => 3 * Sw y := continuous_const.mul hSwc
    have h2 := setIntegral_mono_on (cont_int hc3 x (d / 8)) (cont_int hc4 x (d / 8))
      measurableSet_ball (fun y _ => by
        have h3 : ∀ k ∈ Finset.range 3, ‖iteratedFDeriv ℝ (j + k) w y‖ ^ 2 ≤ Sw y := fun k hk => by
          rw [hSwd]
          exact Finset.single_le_sum (f := fun m => ‖iteratedFDeriv ℝ m w y‖ ^ 2)
            (fun m _ => sq_nonneg _)
            (Finset.mem_range.2 (by have := Finset.mem_range.1 hk; omega))
        have h4 := Finset.sum_le_card_nsmul _ _ _ h3
        rw [Finset.card_range, nsmul_eq_mul] at h4
        exact_mod_cast h4)
    rw [integral_const_mul] at h2
    have h5 := HKs j ℝ w hws x Mw hMw0 (by rw [hMw2]; linarith)
    refine h5.trans (le_of_eq ?_)
    rw [hTd, hMwd]; ring
  -- removal of the weight
  have hev : u =ᶠ[𝓝 x] fun y => n y • (E y • w y) := by
    filter_upwards [ball_mem_nhds x (show (0 : ℝ) < d / 8 by positivity)] with y hy
    have h1 : dist y q₀ < d / 4 := by
      have := dist_triangle y x q₀
      have := mem_ball.1 hy
      linarith
    have hp := hpos y (by linarith)
    have hp0 : 0 < xt y + c := by linarith
    have hb1 : b y = 1 := b.one_of_mem_closedBall (by rw [hbI]; exact mem_closedBall.2 h1.le)
    have ht : 0 < (xt y + c) / z := div_pos hp0 hz
    have hwt : wtU xt c z y = Real.exp (-(z / (xt y + c))) := by
      rw [wtU, expNegInvGlue, if_neg (not_le.2 ht), inv_div]
    have hny := (hn.nic.pos y).ne'
    show u y = n y * (E y * w y)
    rw [hEx, hwx, hb1, hwt, one_mul]
    have he : Real.exp (z / (xt y + c)) * Real.exp (-(z / (xt y + c))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc u y = n y * (1 * (u y / n y)) := by field_simp
      _ = n y * (Real.exp (z / (xt y + c)) * Real.exp (-(z / (xt y + c))) * (u y / n y)) := by
          rw [he]
      _ = _ := by ring
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
  have hEw : ∀ j ≤ s, ‖iteratedFDeriv ℝ j (fun y => E y • w y) x‖ ≤ 2 ^ s * (BE * (T * A)) :=
    fun j hj => iter_smul hEs hws (K := s) (x := x) (fun k hk => hBE k hk x) hwb hj
  have hfin := iter_smul hn.1 (hEs.smul hws) (K := s) (x := x) (A := |𝒩.M s|)
    (fun k hk => (hn.2.2.2.1 s k hk x).trans (le_abs_self _)) hEw hi
  refine hfin.trans (le_of_eq ?_)
  ring

/-- `UVSob ⇒ UVLocal` -/
theorem uvLocal_of_sob (𝒩 : CausticClass) (H : UVSob 𝒩) : UVLocal 𝒩 :=
  fun n₀ hn₀ q₀ h0 h1 => uvAt_of_sob 𝒩 h0 h1 (H n₀ hn₀ q₀ h0 h1)

end PaperVerify.IM3

#print axioms PaperVerify.IM3.uvAt_of_sob
#print axioms PaperVerify.IM3.uvLocal_of_sob
