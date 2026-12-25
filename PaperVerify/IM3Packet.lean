import PaperVerify.IM3Ray
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Boundary wave packets (Section 4.2) and the scattering relation `Σ`

* `pkt k (y,ζ)`: `φ_{y,ζ}(η) = e^{ikζ·(η−y)} e^{−k|η−y|²/2}` (the same formula for incoming and outgoing packets);
* `pkt_sq`: `∫_{S²} |φ_{y,ζ}|² dσ ≤ C/k` with an absolute constant `C`; hence `‖φ^in‖‖φ^out‖ ≤ C/k`;
* `IsExit n β ς`: `ς = Σ_n(β)`, that is, the position and the tangential momentum when the ray entering from
  `β ∈ 𝒫` first returns to `∂Ω`; `exists_exit`: existence.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff ENNReal

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The wave packet -/
noncomputable def pkt (k : ℝ) (β : E3 × E3) (η : E3) : ℂ :=
  Complex.exp (Complex.I * ((k * ⟪β.2, η - β.1⟫ : ℝ) : ℂ)) *
    ((Real.exp (-(k * ‖η - β.1‖ ^ 2 / 2)) : ℝ) : ℂ)

lemma pkt_cont (k : ℝ) (β : E3 × E3) : Continuous (pkt k β) := by
  unfold pkt; fun_prop

lemma pkt_norm (k : ℝ) (β : E3 × E3) (η : E3) :
    ‖pkt k β η‖ ^ 2 = Real.exp (-(k * ‖η - β.1‖ ^ 2)) := by
  rw [pkt, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 1; push_cast; ring

lemma finE3' : Module.finrank ℝ E3 = 3 := by simp

/-- The bound `∫⁻_{S²} e^{−2k|η−y|²} ≤ e(π/k)^{3/2}√k` in integral form -/
lemma gauss_sphere {k : ℝ} (hk1 : 1 ≤ k) {y : E3} (hy : ‖y‖ = 1) :
    ∫⁻ η : S2, ENNReal.ofReal (Real.exp (-(2 * k * ‖(η : E3) - y‖ ^ 2))) ∂sigma2 ≤
      ENNReal.ofReal (Real.exp 1 * (Real.pi / k) ^ ((3 : ℝ) / 2) * Real.sqrt k) := by
  have hk : 0 < k := by linarith
  set s := (Real.sqrt k)⁻¹ with hs
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hs0 : 0 < s := inv_pos.2 hsk
  have hks : k * s ^ 2 = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt hk.le, mul_inv_cancel₀ hk.ne']
  set F : E3 → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(k * ‖x - y‖ ^ 2))) with hF
  have hFm : Measurable F := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_); fun_prop
  set I := ∫⁻ η : S2, ENNReal.ofReal (Real.exp (-(2 * k * ‖(η : E3) - y‖ ^ 2))) ∂sigma2 with hI
  -- the Gaussian integral over the whole space
  have hG : ∫⁻ x : E3, F x = ENNReal.ofReal ((Real.pi / k) ^ ((3 : ℝ) / 2)) := by
    have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E3) hk
    rw [finE3'] at h1
    have h2 : ∫ x : E3, Real.exp (-(k * ‖x - y‖ ^ 2)) = (Real.pi / k) ^ ((3 : ℝ) / 2) := by
      rw [integral_sub_right_eq_self (fun x : E3 => Real.exp (-(k * ‖x‖ ^ 2))) y]
      simpa [neg_mul] using h1
    have h3 : Integrable fun x : E3 => Real.exp (-(k * ‖x - y‖ ^ 2)) := by
      by_contra hc
      rw [integral_undef hc] at h2
      have : 0 < (Real.pi / k) ^ ((3 : ℝ) / 2) := by positivity
      linarith
    rw [← h2, ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun x => (Real.exp_pos _).le)]
  -- polar coordinates
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hpol : ∫⁻ q : S2 × Ioi (0 : ℝ), F ((q.2 : ℝ) • (q.1 : E3))
      ∂(sigma2.prod (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) = ∫⁻ x : E3, F x := by
    have hm : Measurable fun q : S2 × Ioi (0 : ℝ) => F ((q.2 : ℝ) • (q.1 : E3)) :=
      hFm.comp (((measurable_subtype_coe.comp measurable_snd)).smul
        (measurable_subtype_coe.comp measurable_fst))
    have h1 := hmp.lintegral_comp hm
    have h4 : ∫⁻ a : ({0}ᶜ : Set E3), F (a : E3) ∂((volume : Measure E3).comap (↑)) = ∫⁻ x : E3, F x := by
      rw [lintegral_subtype_comap (MeasurableSet.singleton (0 : E3)).compl F, restrict_compl_singleton]
    rw [← h4]
    refine h1.symm.trans (lintegral_congr fun a => ?_)
    have h5 : ((homeomorphUnitSphereProd E3 a).2 : ℝ) • ((homeomorphUnitSphereProd E3 a).1 : E3) = a := by
      rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 a.2), one_smul]
    exact congrArg F h5
  -- the radial interval `[1, 1+s)`
  set ν := Measure.volumeIoiPow (Module.finrank ℝ E3 - 1) with hν
  let one' : Ioi (0 : ℝ) := ⟨1, mem_Ioi.2 one_pos⟩
  let e' : Ioi (0 : ℝ) := ⟨1 + s, mem_Ioi.2 (by linarith)⟩
  set J : Set (Ioi (0 : ℝ)) := Iio e' \ Iio one' with hJ
  have hJm : MeasurableSet J := measurableSet_Iio.diff measurableSet_Iio
  have hνJ : ENNReal.ofReal s ≤ ν J := by
    have hsub : Iio one' ⊆ Iio e' := Iio_subset_Iio (Subtype.mk_le_mk.2 (by linarith))
    have a1 : ν (Iio one') = ENNReal.ofReal (1 / 3) := by
      rw [hν, finE3', Measure.volumeIoiPow_apply_Iio]; norm_num [one']
    have a2 : ν (Iio e') = ENNReal.ofReal ((1 + s) ^ 3 / 3) := by
      rw [hν, finE3', Measure.volumeIoiPow_apply_Iio]; norm_num [e']
    rw [hJ, measure_sdiff hsub measurableSet_Iio.nullMeasurableSet (by rw [a1]; exact ENNReal.ofReal_ne_top),
      a1, a2, ← ENNReal.ofReal_sub _ (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg s, pow_pos hs0 3]
  have hpt : ∀ (η : S2) (r : Ioi (0 : ℝ)), r ∈ J →
      ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal (Real.exp (-(2 * k * ‖(η : E3) - y‖ ^ 2))) ≤
        F ((r : ℝ) • (η : E3)) := by
    intro η r hr
    have r1 : 1 ≤ (r : ℝ) := by
      have := hr.2; rw [mem_Iio, not_lt] at this; exact this
    have r2 : (r : ℝ) < 1 + s := hr.1
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hη : ‖(η : E3)‖ = 1 := by simpa using η.2
    have c1 : ‖(η : E3) - y‖ ^ 2 = 2 - 2 * ⟪(η : E3), y⟫ := by
      rw [norm_sub_sq_real, hη, hy]; ring
    have c2 : ‖(r : ℝ) • (η : E3) - y‖ ^ 2 = (r : ℝ) ^ 2 - 2 * r * ⟪(η : E3), y⟫ + 1 := by
      rw [norm_sub_sq_real, norm_smul, hη, hy, inner_smul_left, Real.norm_eq_abs, mul_one, sq_abs]
      simp; ring
    have s1 : s ≤ 1 := by
      rw [hs]; exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hk1)
    have c3 : 0 ≤ 1 - ⟪(η : E3), y⟫ := by
      have := real_inner_le_norm (η : E3) y; rw [hη, hy] at this; linarith
    have c4 : k * ((r : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [← hks]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hk.le
    have c5 : ‖(r : ℝ) • (η : E3) - y‖ ^ 2 = ((r : ℝ) - 1) ^ 2 + r * ‖(η : E3) - y‖ ^ 2 := by
      rw [c1, c2]; ring
    have c6 : k * (r * ‖(η : E3) - y‖ ^ 2) ≤ k * (2 * ‖(η : E3) - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hk.le
    rw [c5, mul_add]
    linarith
  have hm2 : Measurable fun q : S2 × Ioi (0 : ℝ) => F ((q.2 : ℝ) • (q.1 : E3)) :=
    hFm.comp ((measurable_subtype_coe.comp measurable_snd).smul
      (measurable_subtype_coe.comp measurable_fst))
  have hlow : ENNReal.ofReal (Real.exp (-1)) * I * ENNReal.ofReal s ≤
      ENNReal.ofReal ((Real.pi / k) ^ ((3 : ℝ) / 2)) := by
    rw [← hG, ← hpol, lintegral_prod _ hm2.aemeasurable, hI,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun η => ?_
    calc _ ≤ ENNReal.ofReal (Real.exp (-1)) *
          ENNReal.ofReal (Real.exp (-(2 * k * ‖(η : E3) - y‖ ^ 2))) * ν J := by gcongr
      _ = ∫⁻ _r in J, ENNReal.ofReal (Real.exp (-1)) *
          ENNReal.ofReal (Real.exp (-(2 * k * ‖(η : E3) - y‖ ^ 2))) ∂ν := by rw [setLIntegral_const]
      _ ≤ ∫⁻ r in J, F ((r : ℝ) • (η : E3)) ∂ν :=
          setLIntegral_mono' hJm fun r hr => hpt η r hr
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have e1 : ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-1)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  have e2 : ENNReal.ofReal (Real.sqrt k) * ENNReal.ofReal s = 1 := by
    rw [← ENNReal.ofReal_mul hsk.le, hs, mul_inv_cancel₀ hsk.ne', ENNReal.ofReal_one]
  calc I = (ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.exp (-1))) *
        (ENNReal.ofReal (Real.sqrt k) * ENNReal.ofReal s) * I := by rw [e1, e2, one_mul, one_mul]
    _ = ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.sqrt k) *
        (ENNReal.ofReal (Real.exp (-1)) * I * ENNReal.ofReal s) := by ring
    _ ≤ ENNReal.ofReal (Real.exp 1) * ENNReal.ofReal (Real.sqrt k) *
        ENNReal.ofReal ((Real.pi / k) ^ ((3 : ℝ) / 2)) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- The squared `L²(∂Ω)` norm of the wave packet is `≤ C/k` -/
lemma pkt_sq : ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 2 ≤ k → ∀ β : E3 × E3, ‖β.1‖ = 1 →
    ∫ η : S2, ‖pkt k β η‖ ^ 2 ∂sigma2 ≤ C / k := by
  refine ⟨Real.exp 1 * Real.pi ^ ((3 : ℝ) / 2) * 2, by positivity, fun k hk β hβ => ?_⟩
  have hk0 : 0 < k / 2 := by linarith
  have h := gauss_sphere (k := k / 2) (by linarith) hβ
  simp_rw [pkt_norm]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun η => (Real.exp_pos _).le)
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have e : 2 * (k / 2) = k := by ring
  rw [e] at h
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans (ENNReal.ofReal_le_ofReal ?_))
  have h1 : (Real.pi / (k / 2)) ^ ((3 : ℝ) / 2) * Real.sqrt (k / 2) =
      Real.pi ^ ((3 : ℝ) / 2) * (k / 2)⁻¹ := by
    rw [Real.div_rpow Real.pi_pos.le hk0.le, Real.sqrt_eq_rpow, div_mul_eq_mul_div, mul_div_assoc,
      ← Real.rpow_sub hk0, ← Real.rpow_neg_one]
    norm_num
  rw [mul_assoc, h1]
  refine le_of_eq ?_
  field_simp

/-! ## The scattering relation -/

/-- `ς = Σ_n(β)`: the position `y₁` and the tangential momentum `ζ₁` when the ray entering from `β` first returns
to `∂Ω` -/
def IsExit (n : E3 → ℝ) (β ς : E3 × E3) : Prop :=
  ∃ S : ℝ, 0 < S ∧ ‖(traj n (β.1, wm β) S).1‖ = 1 ∧
    (∀ σ ∈ Ioo 0 S, ‖(traj n (β.1, wm β) σ).1‖ < 1) ∧
    ς = ((traj n (β.1, wm β) S).1, (traj n (β.1, wm β) S).2 -
      ⟪(traj n (β.1, wm β) S).1, (traj n (β.1, wm β) S).2⟫ • (traj n (β.1, wm β) S).1)

lemma Pset_wm {r₀ : ℝ} (hr : r₀ < 1) {β : E3 × E3} (h : β ∈ Pset r₀) : ‖wm β‖ = 1 :=
  IM3.wm_norm h.1 h.2.1 (h.2.2.trans (by linarith))

theorem exists_exit {r₀ μ M : ℝ} {n : E3 → ℝ} (hn : Nic r₀ μ M n) (hμ : 0 < μ) (hr0 : 0 ≤ r₀)
    (hr : r₀ < 1) {β : E3 × E3} (hβ : β ∈ Pset r₀) : ∃ ς, IsExit n β ς ∧ ‖ς.1‖ = 1 := by
  have hb := Pset_wm hr hβ
  obtain ⟨hT, h0⟩ := traj_spec hn (β.1, wm β)
  set z := traj n (β.1, wm β) with hz
  have hc1 : Continuous fun σ => ‖(z σ).1‖ := hT.cont.fst.norm
  have hq0 : ⟪(z 0).1, (z 0).2⟫ < 0 := by
    rw [h0]
    show ⟪β.1, β.2 - Real.sqrt (1 - ‖β.2‖ ^ 2) • β.1⟫ < 0
    rw [inner_sub_right, inner_smul_right, hβ.2.1, real_inner_self_eq_norm_sq, hβ.1]
    have h1 : ‖β.2‖ < 1 := hβ.2.2.trans_lt (by linarith)
    have : 0 < Real.sqrt (1 - ‖β.2‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg β.2])
    linarith
  have hqc : Continuous fun σ => ⟪(z σ).1, (z σ).2⟫ := hT.cont.fst.inner hT.cont.snd
  obtain ⟨ε, hε, hq⟩ := Metric.eventually_nhds_iff.1 (hqc.continuousAt.eventually_lt_const hq0)
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hanti : StrictAntiOn (fun σ => ‖(z σ).1‖ ^ 2) (Icc 0 δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc1.pow 2).continuousOn fun σ hσ => ?_
    rw [interior_Icc] at hσ
    rw [(hT.dsq σ).deriv]
    have := hq (y := σ) (by rw [Real.dist_eq, sub_zero, abs_of_pos hσ.1]; linarith [hσ.2])
    linarith
  have hlt : ∀ σ ∈ Ioc 0 δ, ‖(z σ).1‖ < 1 := fun σ hσ => by
    have h1 := hanti (left_mem_Icc.2 hδ0.le) ⟨hσ.1.le, hσ.2⟩ hσ.1
    simp only [h0, hβ.1] at h1
    nlinarith [norm_nonneg (z σ).1]
  have hS0 : 0 < 4 / μ := by positivity
  set A := {σ ∈ Icc δ (4 / μ + δ) | 1 ≤ ‖(z σ).1‖} with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_le continuous_const hc1)
  have hAn : A.Nonempty := ⟨4 / μ + δ, ⟨by linarith, le_rfl⟩,
    escape hn hμ hr hβ.1 hb (by rw [abs_of_pos (by linarith)]; linarith)⟩
  obtain ⟨τ, hτ, hmin⟩ := hAc.exists_isMinOn hAn continuousOn_id
  have hτ0 : 0 < τ := hδ0.trans_le hτ.1.1
  have hin : ∀ σ ∈ Ioo 0 τ, ‖(z σ).1‖ < 1 := fun σ hσ => by
    rcases le_or_gt σ δ with h | h
    · exact hlt σ ⟨hσ.1, h⟩
    · by_contra hc
      push Not at hc
      have h9 : τ ≤ σ := hmin (show σ ∈ A from ⟨⟨h.le, hσ.2.le.trans hτ.1.2⟩, hc⟩)
      exact absurd hσ.2 (not_lt.2 h9)
  have hτ1 : ‖(z τ).1‖ = 1 := by
    refine le_antisymm ?_ hτ.2
    have hcl : τ ∈ closure (Ioo 0 τ) := by
      rw [closure_Ioo hτ0.ne]; exact right_mem_Icc.2 hτ0.le
    exact closure_minimal (fun σ hσ => (hin σ hσ).le) (isClosed_le hc1 continuous_const) hcl
  exact ⟨_, ⟨τ, hτ0, hτ1, hin, rfl⟩, hτ1⟩

end PaperVerify.IM3

#print axioms PaperVerify.IM3.pkt_sq
#print axioms PaperVerify.IM3.exists_exit
