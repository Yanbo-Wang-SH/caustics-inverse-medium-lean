import PaperVerify.IM3Simp1

/-!
# The metric is simple on small balls, part 2: quadratic perturbations of linear maps, and smooth
representatives of `expS`

* `quad_*`: let `G` be smooth with `|G v − x₀ − a v| ≤ c₀|v|²` (`|v| ≤ 1`) and `‖D²G‖ ≤ C₂`. Then `DG(0) = a·id` and
  `‖DG(v) − a·id‖ ≤ C₂|v|`; on `|v| ≤ ρ` (`C₂ρ < a`) the map `G` is injective, `DG(v)` is injective, and the image
  contains `B̄(x₀, (a − C₂ρ)ρ)`.
* `FS_exists`: for `n ∈ 𝒩^∞` and `|x| ≤ 1` there is a smooth `G` equal to `expS n x` on `|v| ≤ 1`, with
  `‖D²G‖ ≤ C₂`, where `C₂` depends only on the class.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

section Affine

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Composition with an affine map -/
lemma iter_affine {f : G → H} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] G) (c : G) (i : ℕ) (v : E) :
    ‖iteratedFDeriv ℝ i (fun v => f (L v + c)) v‖ ≤
      ‖iteratedFDeriv ℝ i f (L v + c)‖ * ‖L‖ ^ i := by
  have hg : ContDiff ℝ ∞ fun y => f (y + c) := hf.comp (contDiff_id.add contDiff_const)
  rw [show (fun v => f (L v + c)) = (fun y => f (y + c)) ∘ L from rfl,
    L.iteratedFDeriv_comp_right hg v (by exact_mod_cast le_top), iteratedFDeriv_comp_add_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Affine

section Quad

variable {G : E3 → E3} {a c₀ C₂ : ℝ} {x₀ : E3}

lemma quad_zero (h0 : ∀ v, ‖v‖ ≤ 1 → ‖G v - x₀ - a • v‖ ≤ c₀ * ‖v‖ ^ 2) : G 0 = x₀ := by
  have h := h0 0 (by simp)
  have h' : ‖G 0 - x₀‖ ≤ 0 := by simpa using h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h')

lemma quad_fderiv0 (hG : ContDiff ℝ ∞ G) (hc₀ : 0 ≤ c₀)
    (h0 : ∀ v, ‖v‖ ≤ 1 → ‖G v - x₀ - a • v‖ ≤ c₀ * ‖v‖ ^ 2) :
    fderiv ℝ G 0 = a • ContinuousLinearMap.id ℝ E3 := by
  have hG0 := quad_zero h0
  have hd : HasFDerivAt G (a • ContinuousLinearMap.id ℝ E3) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hpos : 0 < min 1 (c / (c₀ + 1)) := lt_min one_pos (div_pos hc (by linarith))
    filter_upwards [ball_mem_nhds (0 : E3) hpos] with h hh
    rw [mem_ball_zero_iff] at hh
    have h1 : ‖h‖ ≤ 1 := (hh.trans_le (min_le_left _ _)).le
    have h2 : ‖h‖ * (c₀ + 1) < c := by
      rw [← lt_div_iff₀ (by linarith)]; exact hh.trans_le (min_le_right _ _)
    have h3 := h0 h h1
    have e : G (0 + h) - G 0 - (a • ContinuousLinearMap.id ℝ E3) h = G h - x₀ - a • h := by
      rw [zero_add, hG0]; rfl
    rw [e]
    have hn := norm_nonneg h
    have h4 : c₀ * ‖h‖ ≤ c := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 hn
    calc ‖G h - x₀ - a • h‖ ≤ c₀ * ‖h‖ ^ 2 := h3
      _ = c₀ * ‖h‖ * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := h5
  exact hd.fderiv

lemma quad_fderiv (hG : ContDiff ℝ ∞ G) (hc₀ : 0 ≤ c₀)
    (h0 : ∀ v, ‖v‖ ≤ 1 → ‖G v - x₀ - a • v‖ ≤ c₀ * ‖v‖ ^ 2)
    (h2 : ∀ v, ‖iteratedFDeriv ℝ 2 G v‖ ≤ C₂) (v : E3) :
    ‖fderiv ℝ G v - a • ContinuousLinearMap.id ℝ E3‖ ≤ C₂ * ‖v‖ := by
  rw [← quad_fderiv0 hG hc₀ h0]
  have hdG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by exact_mod_cast le_top)
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ G) (C := C₂)
    (fun z _ => (hdG.differentiable (by simp)).differentiableAt)
    (fun z _ => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact h2 z)
    (mem_univ (0 : E3)) (mem_univ v)
  simpa using h

lemma quad_lip (hG : ContDiff ℝ ∞ G) (hc₀ : 0 ≤ c₀)
    (h0 : ∀ v, ‖v‖ ≤ 1 → ‖G v - x₀ - a • v‖ ≤ c₀ * ‖v‖ ^ 2)
    (h2 : ∀ v, ‖iteratedFDeriv ℝ 2 G v‖ ≤ C₂) {ρ : ℝ} (v w : E3) (hv : ‖v‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) : ‖G v - G w - a • (v - w)‖ ≤ C₂ * ρ * ‖v - w‖ := by
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans (h2 0)
  have hH : ∀ z, HasFDerivAt (fun v => G v - a • v)
      (fderiv ℝ G z - a • ContinuousLinearMap.id ℝ E3) z := fun z =>
    ((hG.differentiable (by simp)) z).hasFDerivAt.sub ((hasFDerivAt_id z).const_smul a)
  have h := (convex_closedBall (0 : E3) ρ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun v => G v - a • v) (C := C₂ * ρ) (fun z _ => (hH z).differentiableAt)
    (fun z hz => by
      rw [(hH z).fderiv]
      exact (quad_fderiv hG hc₀ h0 h2 z).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hC₂))
    (mem_closedBall_zero_iff.2 hw) (mem_closedBall_zero_iff.2 hv)
  have e : G v - G w - a • (v - w) = (G v - a • v) - (G w - a • w) := by
    rw [smul_sub]; abel
  rw [e]
  exact h

lemma quad_inj (hG : ContDiff ℝ ∞ G) (hc₀ : 0 ≤ c₀)
    (h0 : ∀ v, ‖v‖ ≤ 1 → ‖G v - x₀ - a • v‖ ≤ c₀ * ‖v‖ ^ 2)
    (h2 : ∀ v, ‖iteratedFDeriv ℝ 2 G v‖ ≤ C₂) {ρ : ℝ} (ha : 0 < a) (hρ : C₂ * ρ < a)
    {v w : E3} (hv : ‖v‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) (hvw : G v = G w) : v = w := by
  have h := quad_lip hG hc₀ h0 h2 v w hv hw
  rw [hvw, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h
  have h1 : ‖v - w‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖v - w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos (sub_pos.2 hρ) hp]
  exact sub_eq_zero.1 (norm_eq_zero.1 h1)

lemma quad_dinj (hG : ContDiff ℝ ∞ G) (hc₀ : 0 ≤ c₀)
    (h0 : ∀ v, ‖v‖ ≤ 1 → ‖G v - x₀ - a • v‖ ≤ c₀ * ‖v‖ ^ 2)
    (h2 : ∀ v, ‖iteratedFDeriv ℝ 2 G v‖ ≤ C₂) {ρ : ℝ} (ha : 0 < a) (hρ : C₂ * ρ < a)
    {v : E3} (hv : ‖v‖ ≤ ρ) : Function.Injective (fderiv ℝ G v) := by
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans (h2 0)
  refine (injective_iff_map_eq_zero (fderiv ℝ G v)).2 fun w hw => ?_
  have h1 := (fderiv ℝ G v - a • ContinuousLinearMap.id ℝ E3).le_opNorm w
  have e : (fderiv ℝ G v - a • ContinuousLinearMap.id ℝ E3) w = -(a • w) := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, hw, zero_sub]
  rw [e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at h1
  have h3 := mul_le_mul_of_nonneg_right (quad_fderiv hG hc₀ h0 h2 v) (norm_nonneg w)
  have h4 : C₂ * ‖v‖ ≤ C₂ * ρ := mul_le_mul_of_nonneg_left hv hC₂
  have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg w)
  have h6 : ‖w‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    nlinarith [mul_pos (sub_pos.2 hρ) hp]
  exact norm_eq_zero.1 h6

lemma quad_surj (hG : ContDiff ℝ ∞ G) (hc₀ : 0 ≤ c₀)
    (h0 : ∀ v, ‖v‖ ≤ 1 → ‖G v - x₀ - a • v‖ ≤ c₀ * ‖v‖ ^ 2)
    (h2 : ∀ v, ‖iteratedFDeriv ℝ 2 G v‖ ≤ C₂) {ρ : ℝ} (ha : 0 < a) (hρ0 : 0 ≤ ρ) {y : E3}
    (hy : ‖y - x₀‖ ≤ (a - C₂ * ρ) * ρ) : ∃ v, ‖v‖ ≤ ρ ∧ G v = y := by
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans (h2 0)
  have hG0 := quad_zero h0
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = C₂ * ρ := ⟨⟨C₂ * ρ, mul_nonneg hC₂ hρ0⟩, rfl⟩
  obtain ⟨ai, hai⟩ : ∃ ai : ℝ≥0, (ai : ℝ) = a⁻¹ := ⟨⟨a⁻¹, inv_nonneg.2 ha.le⟩, rfl⟩
  have hA : ApproximatesLinearOn G (a • ContinuousLinearMap.id ℝ E3) (closedBall (0 : E3) ρ) c := by
    intro v hv w hw
    have h := quad_lip hG hc₀ h0 h2 v w (mem_closedBall_zero_iff.1 hv)
      (mem_closedBall_zero_iff.1 hw)
    rw [hc]
    exact h
  let fs : (a • ContinuousLinearMap.id ℝ E3).NonlinearRightInverse :=
    { toFun := fun y => a⁻¹ • y
      nnNorm := ai
      bound' := fun y => by
        rw [hai, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 ha.le)]
      right_inv' := fun y => by
        show a • (a⁻¹ • y) = y
        rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul] }
  have hs := hA.surjOn_closedBall_of_nonlinearRightInverse fs (ε := ρ) (b := 0) hρ0 subset_rfl
  have hy' : y ∈ closedBall (G 0) ((((fs.nnNorm : ℝ≥0) : ℝ)⁻¹ - c) * ρ) := by
    rw [mem_closedBall, dist_eq_norm, hG0]
    show ‖y - x₀‖ ≤ (((ai : ℝ))⁻¹ - c) * ρ
    rw [hai, inv_inv, hc]
    exact hy
  obtain ⟨v, hv, hGv⟩ := hs hy'
  exact ⟨v, mem_closedBall_zero_iff.1 hv, hGv⟩

end Quad

/-- A smooth representative of `expS n x` on `|v| ≤ 1`, with second-derivative bounds uniform on the class -/
theorem FS_exists (𝒩 : CausticClass) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ n, 𝒩.mem n → ∀ x : E3, ‖x‖ ≤ 1 →
    ∃ G : E3 → E3, ContDiff ℝ ∞ G ∧ (∀ v, ‖iteratedFDeriv ℝ 2 G v‖ ≤ C₂) ∧
      ∀ v, ‖v‖ ≤ 1 → G v = expS n x v := by
  obtain ⟨B, hB0, hB⟩ := VS_bound 𝒩 3
  obtain ⟨C₁, hC₁⟩ := ODE.flow_bound 2 (E := E9) B
  refine ⟨|C₁| * (1 + |𝒩.M 0|) ^ 2, by positivity, fun n hn x hx => ?_⟩
  obtain ⟨ψ, h0, hd⟩ := flowS_exists hn
  have hsm : ContDiff ℝ ∞ (ψ 1) := contDiff_infty.2 fun k =>
    ODE.flow_contDiff k ((VS_smooth hn).of_le (by exact_mod_cast le_top)) (VS_hcs n) zero_le_one h0
      (fun q => continuous_iff_continuousAt.2 fun t => (hd q t).continuousAt)
      (fun q t _ => (hd q t).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  have gen : ∀ K : ℕ, ContDiff ℝ ((K : WithTop ℕ∞) + 1) (VS 𝒩 n) := fun K =>
    (VS_smooth hn).of_le (by exact_mod_cast le_top)
  have f1 := hC₁ (gen 2) (VS_hcs n)
    (fun i hi z => hB n hn i hi z) h0
    (fun q => continuous_iff_continuousAt.2 fun t => (hd q t).continuousAt)
    (fun q t _ => (hd q t).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  let L : E3 →L[ℝ] E9 := (ContinuousLinearMap.id ℝ E3).prod
    ((0 : E3 →L[ℝ] E3).prod (n x • ContinuousLinearMap.id ℝ E3))
  let c : E9 := ((0 : E3), (x, (0 : E3)))
  let π : E9 →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ E3 E3).comp (ContinuousLinearMap.snd ℝ E3 E6)
  have hπ : ‖π‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_fst_le ℝ E3 E3) (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ E3 E6))
  have hLc : ∀ v, L v + c = ((v, (x, n x • v)) : E9) := fun v => by simp [L, c]
  have hm := abs_nonneg (𝒩.M 0)
  have hnx : n x ≤ |𝒩.M 0| := (hn.nic.le x).trans (le_abs_self _)
  have hLn : ‖L‖ ≤ 1 + |𝒩.M 0| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    show ‖((v, ((0 : E3), n x • v)) : E9)‖ ≤ (1 + |𝒩.M 0|) * ‖v‖
    rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hn.nic.pos x)]
    have hv := norm_nonneg v
    have h1 : n x * ‖v‖ ≤ |𝒩.M 0| * ‖v‖ := mul_le_mul_of_nonneg_right hnx hv
    have h2 : 0 ≤ |𝒩.M 0| * ‖v‖ := mul_nonneg hm hv
    exact max_le (by nlinarith) (max_le (by nlinarith) (by nlinarith))
  have hcomp : ContDiff ℝ ∞ fun v => ψ 1 (L v + c) := hsm.comp (L.contDiff.add contDiff_const)
  refine ⟨fun v => π (ψ 1 (L v + c)), π.contDiff.comp hcomp, fun v => ?_, fun v hv => ?_⟩
  · refine (iter_clm π hcomp 2 v).trans ?_
    have h3 := iter_affine hsm L c 2 v
    have h4 : ‖iteratedFDeriv ℝ 2 (ψ 1) (L v + c)‖ ≤ |C₁| :=
      (f1 2 (by norm_num) le_rfl _).trans (le_abs_self _)
    have h5 : ‖L‖ ^ 2 ≤ (1 + |𝒩.M 0|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hLn 2
    have h6 : ‖iteratedFDeriv ℝ 2 (fun v => ψ 1 (L v + c)) v‖ ≤ |C₁| * (1 + |𝒩.M 0|) ^ 2 :=
      h3.trans (mul_le_mul h4 h5 (by positivity) (abs_nonneg _))
    calc ‖π‖ * ‖iteratedFDeriv ℝ 2 (fun v => ψ 1 (L v + c)) v‖
        ≤ 1 * (|C₁| * (1 + |𝒩.M 0|) ^ 2) := mul_le_mul hπ h6 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  · show (ψ 1 (L v + c)).2.1 = expS n x v
    rw [hLc]
    exact flowS_eq hn h0 hd hx hv

end PaperVerify.IM3

#print axioms PaperVerify.IM3.quad_surj
#print axioms PaperVerify.IM3.FS_exists
