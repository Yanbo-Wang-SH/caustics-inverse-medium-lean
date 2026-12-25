import PaperVerify.IM3Tail
import PaperVerify.IM3Src

/-!
# Rays starting from `|a| = 3/2`

After time `T = Tb 𝒩` the ray stays in `|x| ≥ 8`; `gauss_time`: `∫₀^T e^{−ck|x−x(σ)|²}dσ ≤ C k^{−1/2}`;
`gauss_L2`: the squared `L²` norm of the left-hand side is `≤ C k^{−2}`; `exit_line`: the final point lies on a
straight line coming out of `B̄_{3/2}`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a b : E3}

/-- The uniform time length -/
noncomputable def Tb (𝒩 : CausticClass) : ℝ := 8 / 𝒩.μ + 64

lemma Tb_pos (𝒩 : CausticClass) : 64 ≤ Tb 𝒩 := by
  have := 𝒩.μ_pos
  unfold Tb
  have : 0 < 8 / 𝒩.μ := by positivity
  linarith

/-- Conditions on the starting data -/
structure St (a b : E3) : Prop where
  a1 : ‖a‖ = 3 / 2
  b1 : ‖b‖ = 1

lemma St.zero (hn : 𝒩.mem n) : (traj n (a, b) 0).1 = a ∧ (traj n (a, b) 0).2 = b := by
  rw [(traj_spec hn.nic (a, b)).2]; exact ⟨rfl, rfl⟩

lemma St.energy (h : St a b) (hn : 𝒩.mem n) (σ : ℝ) :
    ‖(traj n (a, b) σ).2‖ = n (traj n (a, b) σ).1 := by
  refine (traj_spec hn.nic (a, b)).1.energy hn.nic (s := 0) ?_ σ
  rw [(St.zero hn).1, (St.zero hn).2, h.b1, hn.nic.one a (by rw [h.a1]; linarith [𝒩.r₀_lt])]

lemma St.p_bd (h : St a b) (hn : 𝒩.mem n) (σ : ℝ) :
    𝒩.nm ≤ ‖(traj n (a, b) σ).2‖ ∧ ‖(traj n (a, b) σ).2‖ ≤ 𝒩.M 0 := by
  rw [h.energy hn]; exact ⟨hn.2.1 _, hn.nic.le _⟩

lemma M0_ge (hn : 𝒩.mem n) : 1 ≤ 𝒩.M 0 := by
  have h1 := hn.nic.one (EuclideanSpace.single 0 1) (by
    rw [norm_sgl, norm_one]; exact 𝒩.r₀_lt.le)
  rw [← h1]; exact hn.nic.le _

lemma St.far (h : St a b) (hn : 𝒩.mem n) {σ : ℝ} (hσ : Tb 𝒩 ≤ σ) : 8 ≤ ‖(traj n (a, b) σ).1‖ := by
  have hμ := 𝒩.μ_pos
  have h0 : 0 ≤ σ := by linarith [Tb_pos 𝒩]
  have h1 := ((traj_spec hn.nic (a, b)).1.conv hn.nic (h.energy hn) h0).2
  rw [(St.zero hn).1, (St.zero hn).2, h.a1] at h1
  have h2 : -(3 / 2) ≤ ⟪a, b⟫ := by
    have := abs_real_inner_le_norm a b
    rw [h.a1, h.b1] at this
    linarith [(abs_le.1 this).1]
  have h3 : 8 ≤ 𝒩.μ * σ := by
    have h4 : 8 / 𝒩.μ ≤ σ := by have : 8 / 𝒩.μ ≤ Tb 𝒩 := by unfold Tb; linarith
                                linarith
    rw [div_le_iff₀ hμ] at h4; linarith
  have h5 : 64 ≤ σ := by linarith [Tb_pos 𝒩]
  have h6 : (8 : ℝ) ^ 2 ≤ ‖(traj n (a, b) σ).1‖ ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_left h2 h0
    have h8 := mul_le_mul_of_nonneg_left h3 h0
    nlinarith
  exact le_of_sq_le_sq h6 (norm_nonneg _)

lemma GF_norm (hn : 𝒩.mem n) (x : E3) : ‖GF n x‖ ≤ cG 𝒩 0 := by
  have := GF_bound hn 0 le_rfl x
  rwa [norm_iteratedFDeriv_zero] at this

lemma St.x_lip (h : St a b) (hn : 𝒩.mem n) (σ σ' : ℝ) :
    ‖(traj n (a, b) σ).1 - (traj n (a, b) σ').1‖ ≤ 𝒩.M 0 * |σ - σ'| := by
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => ((traj_spec hn.nic (a, b)).1.d1 s).hasDerivWithinAt) (fun s _ => (h.p_bd hn s).2)
    (mem_univ σ') (mem_univ σ)

lemma St.p_lip (hn : 𝒩.mem n) (σ σ' : ℝ) :
    ‖(traj n (a, b) σ).2 - (traj n (a, b) σ').2‖ ≤ cG 𝒩 0 * |σ - σ'| := by
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => ((traj_spec hn.nic (a, b)).1.d2 s).hasDerivWithinAt) (fun s _ => GF_norm hn _)
    (mem_univ σ') (mem_univ σ)

lemma St.x_bd (h : St a b) (hn : 𝒩.mem n) {σ : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ Tb 𝒩) :
    ‖(traj n (a, b) σ).1‖ ≤ 3 / 2 + 𝒩.M 0 * Tb 𝒩 := by
  have h1 := h.x_lip hn σ 0
  rw [(St.zero hn).1, sub_zero, abs_of_nonneg h0] at h1
  have h2 := norm_le_norm_add_norm_sub a (traj n (a, b) σ).1
  rw [h.a1, norm_sub_rev] at h2
  have h3 := mul_le_mul_of_nonneg_left hσ (by linarith [M0_ge hn] : 0 ≤ 𝒩.M 0)
  rw [norm_sub_rev] at h1
  have h4 := norm_sub_rev a (traj n (a, b) σ).1
  linarith

/-- No local self-intersection -/
lemma St.sep (h : St a b) (hn : 𝒩.mem n) {σ σ' : ℝ} (hs : |σ - σ'| * (2 * (cG 𝒩 0 + 1)) ≤ 𝒩.nm) :
    𝒩.nm / 2 * |σ - σ'| ≤ ‖(traj n (a, b) σ).1 - (traj n (a, b) σ').1‖ := by
  set z := traj n (a, b) with hz
  have hc := cG_nonneg 𝒩 0
  have hd : ∀ s, HasDerivAt (fun s => (z s).1 - s • (z σ').2) ((z s).2 - (z σ').2) s := fun s => by
    have h1 : HasDerivAt (fun s => (z s).1 - s • (z σ').2) ((z s).2 - (1 : ℝ) • (z σ').2) s :=
      ((traj_spec hn.nic (a, b)).1.d1 s).sub ((hasDerivAt_id s).smul_const (z σ').2)
    exact h1.congr_deriv (by rw [one_smul])
  have h1 := (convex_uIcc σ' σ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 𝒩.nm / 2)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s hs' => by
      refine (St.p_lip hn s σ').trans ?_
      have h2 : |s - σ'| ≤ |σ - σ'| := by
        exact abs_sub_left_of_mem_uIcc hs'
      have h3 := mul_le_mul_of_nonneg_left h2 hc
      nlinarith [abs_nonneg (σ - σ')]) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs] at h1
  have e : (z σ).1 - σ • (z σ').2 - ((z σ').1 - σ' • (z σ').2) =
      ((z σ).1 - (z σ').1) - (σ - σ') • (z σ').2 := by rw [sub_smul]; abel
  rw [e] at h1
  have h4 : ‖(σ - σ') • (z σ').2‖ ≤ ‖(z σ).1 - (z σ').1‖ + ‖((z σ).1 - (z σ').1) - (σ - σ') • (z σ').2‖ := by
    have := norm_sub_le ((z σ).1 - (z σ').1) (((z σ).1 - (z σ').1) - (σ - σ') • (z σ').2)
    rwa [sub_sub_cancel] at this
  rw [norm_smul, Real.norm_eq_abs] at h4
  have h5 := mul_le_mul_of_nonneg_left (h.p_bd hn σ').1 (abs_nonneg (σ - σ'))
  linarith

/-! ## Time integrals of Gaussian weights -/

/-- The Gaussian weight along the ray -/
noncomputable def gt (n : E3 → ℝ) (a b : E3) (c : ℝ) (σ : ℝ) (x : E3) : ℝ :=
  Real.exp (-(c * ‖x - (traj n (a, b) σ).1‖ ^ 2))

lemma gt_eq (n : E3 → ℝ) (a b : E3) (c σ : ℝ) (x : E3) :
    gt n a b c σ x = Real.exp (-(c * ‖x - (traj n (a, b) σ).1‖ ^ 2)) := rfl

lemma gt_cont (hn : 𝒩.mem n) (a b : E3) (c : ℝ) : Continuous fun q : ℝ × E3 => gt n a b c q.1 q.2 := by
  have := (traj_spec hn.nic (a, b)).1.cont
  unfold gt; fun_prop

lemma gt_pos (c σ : ℝ) (x : E3) : 0 < gt n a b c σ x := Real.exp_pos _

attribute [irreducible] gt

lemma gt_cσ (hn : 𝒩.mem n) (a b : E3) (c : ℝ) (x : E3) : Continuous fun σ => gt n a b c σ x := by
  have h1 := gt_cont hn a b c
  have h2 : Continuous fun σ : ℝ => (σ, x) := by fun_prop
  exact h1.comp h2

set_option maxHeartbeats 400000 in
lemma gauss_piece (h : St a b) (hn : 𝒩.mem n) {c : ℝ} (hc : 0 < c) (x : E3) {u v : ℝ} (huv : u ≤ v)
    (hl : (v - u) * (2 * (cG 𝒩 0 + 1)) ≤ 𝒩.nm) :
    ∫ σ in u..v, gt n a b c σ x ≤ Real.sqrt (Real.pi / (c * (𝒩.nm / 4) ^ 2)) := by
  have hcg := cG_nonneg 𝒩 0
  have hnm := 𝒩.nm_pos
  have hzc := (traj_spec hn.nic (a, b)).1.cont
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 huv)
    (f := fun σ => ‖x - (traj n (a, b) σ).1‖) (by fun_prop)
  have hpt : ∀ σ ∈ Icc u v, gt n a b c σ x ≤ Real.exp (-(c * (𝒩.nm / 4) ^ 2) * (σ - s) ^ 2) := by
    intro σ hσ
    have h1 : ‖x - (traj n (a, b) s).1‖ ≤ ‖x - (traj n (a, b) σ).1‖ := hmin hσ
    have h2 := h.sep hn (σ := σ) (σ' := s) (by
      refine le_trans ?_ hl
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2, hs.1, hs.2])
    have h3 : ‖(traj n (a, b) σ).1 - (traj n (a, b) s).1‖ ≤
        ‖x - (traj n (a, b) s).1‖ + ‖x - (traj n (a, b) σ).1‖ := by
      have := norm_sub_le (x - (traj n (a, b) s).1) (x - (traj n (a, b) σ).1)
      rwa [sub_sub_sub_cancel_left] at this
    have h4 : 𝒩.nm / 4 * |σ - s| ≤ ‖x - (traj n (a, b) σ).1‖ := by linarith
    have h5 := pow_le_pow_left₀ (by positivity) h4 2
    rw [mul_pow, sq_abs] at h5
    rw [gt_eq]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h5 hc.le
    linarith
  have hb : 0 < c * (𝒩.nm / 4) ^ 2 := by positivity
  have hi : Integrable fun σ : ℝ => Real.exp (-(c * (𝒩.nm / 4) ^ 2) * (σ - s) ^ 2) :=
    (integrable_exp_neg_mul_sq hb).comp_sub_right s
  have hgc : Continuous fun σ => gt n a b c σ x := gt_cσ hn a b c x
  calc ∫ σ in u..v, gt n a b c σ x ≤ ∫ σ in u..v, Real.exp (-(c * (𝒩.nm / 4) ^ 2) * (σ - s) ^ 2) :=
        intervalIntegral.integral_mono_on huv (hgc.intervalIntegrable _ _) hi.intervalIntegrable hpt
    _ ≤ ∫ σ : ℝ, Real.exp (-(c * (𝒩.nm / 4) ^ 2) * (σ - s) ^ 2) := by
        rw [intervalIntegral.integral_of_le huv]
        exact setIntegral_le_integral hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    _ = _ := by
        rw [integral_sub_right_eq_self (fun σ : ℝ => Real.exp (-(c * (𝒩.nm / 4) ^ 2) * σ ^ 2)),
          integral_gaussian]

set_option maxHeartbeats 400000 in
/-- `∫₀^T e^{−ck|x−x(σ)|²}dσ ≤ C k^{−1/2}` -/
theorem gauss_time (𝒩 : CausticClass) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ n, 𝒩.mem n → ∀ a b,
    St a b → ∀ k : ℝ, 0 < k → ∀ x, ∫ σ in (0:ℝ)..Tb 𝒩, gt n a b (c * k) σ x ≤ C * (Real.sqrt k)⁻¹ := by
  have hT : 0 < Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have hcg := cG_nonneg 𝒩 0
  have hnm := 𝒩.nm_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (Tb 𝒩 * (2 * (cG 𝒩 0 + 1)) / 𝒩.nm)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  refine ⟨N * Real.sqrt (Real.pi / (c * (𝒩.nm / 4) ^ 2)), by positivity, fun n hn a b h k hk x => ?_⟩
  set d := Tb 𝒩 / N with hd
  have hd0 : 0 < d := by positivity
  have hdl : d * (2 * (cG 𝒩 0 + 1)) ≤ 𝒩.nm := by
    rw [div_lt_iff₀ hnm] at hN
    rw [hd, div_mul_eq_mul_div, div_le_iff₀ hN0]; linarith
  have hgc : Continuous fun σ => gt n a b (c * k) σ x := gt_cσ hn a b _ x
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (f := fun σ => gt n a b (c * k) σ x)
    (a := fun j : ℕ => (j : ℝ) * d) (n := N) (μ := volume) fun j _ => hgc.intervalIntegrable _ _
  have h2 : (N : ℝ) * d = Tb 𝒩 := by rw [hd]; field_simp
  simp only [Nat.cast_zero, zero_mul, h2] at h1
  rw [← h1]
  have h3 : Real.sqrt (Real.pi / (c * k * (𝒩.nm / 4) ^ 2)) =
      Real.sqrt (Real.pi / (c * (𝒩.nm / 4) ^ 2)) * (Real.sqrt k)⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  calc _ ≤ ∑ _j ∈ Finset.range N, Real.sqrt (Real.pi / (c * k * (𝒩.nm / 4) ^ 2)) := by
        refine Finset.sum_le_sum fun j _ => gauss_piece h hn (by positivity) x ?_ ?_
        · push_cast; nlinarith
        · push_cast
          have : ((j : ℝ) + 1) * d - j * d = d := by ring
          rw [this]; exact hdl
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, h3]; ring

/-- The Gaussian integral in `x` -/
lemma gauss_space {c : ℝ} (hc : 0 < c) (y : E3) :
    Integrable (fun x : E3 => Real.exp (-(c * ‖x - y‖ ^ 2))) ∧
    ∫ x : E3, Real.exp (-(c * ‖x - y‖ ^ 2)) = (Real.pi / c) ^ ((3 : ℝ) / 2) := by
  have h1 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (c : ℂ)) (by simpa using hc) 0 (0 : E3)
  have h2 : Integrable fun x : E3 => Real.exp (-c * ‖x‖ ^ 2) := by
    refine h1.norm.congr (Eventually.of_forall fun x => ?_)
    simp only [Complex.norm_exp]
    congr 1
    simp [← Complex.ofReal_pow]
  have h3 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E3) hc
  have e : (fun x : E3 => Real.exp (-(c * ‖x - y‖ ^ 2))) = fun x => Real.exp (-c * ‖x - y‖ ^ 2) := by
    funext x; rw [neg_mul]
  rw [e]
  refine ⟨h2.comp_sub_right y, ?_⟩
  rw [integral_sub_right_eq_self (fun x : E3 => Real.exp (-c * ‖x‖ ^ 2)), h3]
  simp [finrank_euclideanSpace]

/-- The time average of the Gaussian weight -/
noncomputable def Eg (𝒩 : CausticClass) (n : E3 → ℝ) (a b : E3) (c : ℝ) (x : E3) : ℝ :=
  ∫ σ in Ioc (0:ℝ) (Tb 𝒩), gt n a b c σ x

lemma gt_int (hn : 𝒩.mem n) {c : ℝ} (hc : 0 < c) :
    Integrable (Function.uncurry fun (σ : ℝ) (x : E3) => gt n a b c σ x)
      ((volume.restrict (Ioc (0:ℝ) (Tb 𝒩))).prod volume) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun (σ : ℝ) (x : E3) => gt n a b c σ x)
      ((volume.restrict (Ioc (0:ℝ) (Tb 𝒩))).prod volume) := (gt_cont hn a b c).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun σ => ?_, ?_⟩
  · show Integrable fun x => gt n a b c σ x
    simp_rw [gt_eq]; exact (gauss_space hc _).1
  have e : (fun σ => ∫ x, ‖Function.uncurry (fun (σ : ℝ) (x : E3) => gt n a b c σ x) (σ, x)‖) =
      fun _ => (Real.pi / c) ^ ((3 : ℝ) / 2) := by
    funext σ
    rw [← (gauss_space hc (traj n (a, b) σ).1).2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ‖gt n a b c σ x‖ = _
    rw [Real.norm_of_nonneg (gt_pos _ _ _).le, gt_eq]
  rw [e]
  exact integrable_const _

lemma Eg_nonneg (c : ℝ) (x : E3) : 0 ≤ Eg 𝒩 n a b c x :=
  integral_nonneg fun _ => (gt_pos _ _ _).le

set_option maxHeartbeats 400000 in
lemma Eg_cont (hn : 𝒩.mem n) (c : ℝ) : Continuous (Eg 𝒩 n a b c) := by
  have h1 : Continuous fun x => ∫ σ in (0:ℝ)..Tb 𝒩, gt n a b c σ x :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (x : E3) (σ : ℝ) => gt n a b c σ x)
      (by have h1 := gt_cont hn a b c; exact h1.comp continuous_swap) _ _
  have hT : 0 ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  simp_rw [intervalIntegral.integral_of_le hT] at h1
  exact h1

set_option maxHeartbeats 400000 in
/-- `‖∫₀^T e^{−ck|x−x(σ)|²}dσ‖₂² ≤ C k^{−2}` -/
theorem gauss_L2 (𝒩 : CausticClass) {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ n, 𝒩.mem n → ∀ a b,
    St a b → ∀ k : ℝ, 0 < k → Integrable (fun x => Eg 𝒩 n a b (c * k) x ^ 2) ∧
      ∫ x, Eg 𝒩 n a b (c * k) x ^ 2 ≤ C / k ^ 2 := by
  have hT : 0 < Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨C, hC, H⟩ := gauss_time 𝒩 hc
  refine ⟨C * (Tb 𝒩 * (Real.pi / c) ^ ((3 : ℝ) / 2)), by positivity, fun n hn a b h k hk => ?_⟩
  have hck : 0 < c * k := by positivity
  have hsup : ∀ x, Eg 𝒩 n a b (c * k) x ≤ C * (Real.sqrt k)⁻¹ := fun x => by
    rw [Eg, ← intervalIntegral.integral_of_le hT.le]; exact H n hn a b h k hk x
  have hi := gt_int (a := a) (b := b) hn hck
  have hE : Integrable (Eg 𝒩 n a b (c * k)) := hi.integral_prod_right
  have hEi : ∫ x, Eg 𝒩 n a b (c * k) x = Tb 𝒩 * (Real.pi / (c * k)) ^ ((3 : ℝ) / 2) := by
    have h1 := integral_integral_swap hi
    unfold Eg
    rw [← h1]
    have : ∀ σ : ℝ, ∫ x, gt n a b (c * k) σ x = (Real.pi / (c * k)) ^ ((3 : ℝ) / 2) := fun σ => by
      simp_rw [gt_eq]; exact (gauss_space hck _).2
    simp_rw [this]
    rw [integral_const, smul_eq_mul]
    congr 1
    simp [Measure.real, hT.le]
  have hle : ∀ x, Eg 𝒩 n a b (c * k) x ^ 2 ≤ C * (Real.sqrt k)⁻¹ * Eg 𝒩 n a b (c * k) x := fun x => by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (hsup x) (Eg_nonneg _ _)
  have hi2 : Integrable fun x => Eg 𝒩 n a b (c * k) x ^ 2 :=
    (hE.const_mul (C * (Real.sqrt k)⁻¹)).mono' ((Eg_cont hn _).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle x)
  refine ⟨hi2, (integral_mono hi2 (hE.const_mul _) hle).trans (le_of_eq ?_)⟩
  rw [integral_const_mul, hEi, ← div_div, Real.div_rpow (by positivity) hk.le]
  have h1 : k ^ ((3 : ℝ) / 2) * Real.sqrt k = k ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hk]; norm_num
  rw [← h1]
  field_simp

/-! ## Free segments and the final point -/

/-- On a free segment the trajectory is a straight line -/
lemma free_seg (hn : 𝒩.mem n) {s t : ℝ} (hf : ∀ σ ∈ Icc s t, 𝒩.r₀ < ‖(traj n (a, b) σ).1‖) :
    ∀ σ ∈ Icc s t, (traj n (a, b) σ).2 = (traj n (a, b) s).2 ∧
      (traj n (a, b) σ).1 = (traj n (a, b) s).1 + (σ - s) • (traj n (a, b) s).2 := by
  set z := traj n (a, b) with hz
  have ht := (traj_spec hn.nic (a, b)).1
  have hp : ∀ σ ∈ Icc s t, (z σ).2 = (z s).2 := by
    refine constant_of_has_deriv_right_zero (f := fun σ => (z σ).2) ht.cont.snd.continuousOn fun σ hσ => ?_
    have h1 := ht.d2 σ
    rw [GF_zero hn.nic (hf σ ⟨hσ.1, hσ.2.le⟩)] at h1
    exact h1.hasDerivWithinAt
  have hx : ∀ σ ∈ Icc s t, (z σ).1 - (σ - s) • (z s).2 = (z s).1 - (s - s) • (z s).2 := by
    refine constant_of_has_deriv_right_zero (f := fun σ => (z σ).1 - (σ - s) • (z s).2)
      (ht.cont.fst.sub (by fun_prop)).continuousOn fun σ hσ => ?_
    have h1 := (ht.d1 σ).sub (((hasDerivAt_id σ).sub_const s).smul_const (z s).2)
    have h2 : HasDerivAt (fun σ => (z σ).1 - (σ - s) • (z s).2) 0 σ := by
      refine h1.congr_deriv ?_
      rw [hp σ ⟨hσ.1, hσ.2.le⟩, one_smul, sub_self]
    exact h2.hasDerivWithinAt
  intro σ hσ
  refine ⟨hp σ hσ, ?_⟩
  have := hx σ hσ
  rw [sub_self, zero_smul, sub_zero] at this
  rw [← this]; abel

/-- The final point -/
lemma exit_line (h : St a b) (hn : 𝒩.mem n) {T : ℝ} (hT : Tb 𝒩 ≤ T) : ∃ s ∈ Icc 0 T,
    ‖(traj n (a, b) s).1‖ ≤ 3 / 2 ∧ (∀ σ ∈ Icc s T, 𝒩.r₀ < ‖(traj n (a, b) σ).1‖) ∧
    (traj n (a, b) T).1 = (traj n (a, b) s).1 + (T - s) • (traj n (a, b) T).2 ∧
    ‖(traj n (a, b) T).2‖ = 1 := by
  set z := traj n (a, b) with hz
  have ht := (traj_spec hn.nic (a, b)).1
  have hr := 𝒩.r₀_lt
  have hT0 : 0 ≤ T := by linarith [Tb_pos 𝒩]
  have hp1 : ‖(z T).2‖ = 1 := by
    rw [h.energy hn, hn.nic.one _ (by linarith [h.far hn hT])]
  have key : ∀ s ∈ Icc 0 T, ‖(z s).1‖ ≤ 3 / 2 → (∀ σ ∈ Icc s T, 𝒩.r₀ < ‖(z σ).1‖) →
      ∃ s ∈ Icc 0 T, ‖(z s).1‖ ≤ 3 / 2 ∧ (∀ σ ∈ Icc s T, 𝒩.r₀ < ‖(z σ).1‖) ∧
        (z T).1 = (z s).1 + (T - s) • (z T).2 ∧ ‖(z T).2‖ = 1 := by
    intro s hs h1 h2
    obtain ⟨h3, h4⟩ := free_seg hn h2 T ⟨hs.2, le_rfl⟩
    exact ⟨s, hs, h1, h2, by rw [h3]; exact h4, hp1⟩
  by_cases hm : ∃ s ∈ Icc 0 T, ‖(z s).1‖ ≤ 1
  · have hcp : IsCompact (Icc 0 T ∩ {s | ‖(z s).1‖ ≤ 1}) :=
      isCompact_Icc.inter_right (isClosed_le ht.cont.fst.norm continuous_const)
    obtain ⟨s, ⟨hs, hs1⟩, hmax⟩ := hcp.exists_isMaxOn (by obtain ⟨s, h1, h2⟩ := hm; exact ⟨s, h1, h2⟩)
      continuousOn_id
    have hgt : ∀ σ ∈ Ioc s T, 1 < ‖(z σ).1‖ := fun σ hσ => by
      by_contra hc
      push Not at hc
      have : σ ≤ s := hmax ⟨⟨hs.1.trans hσ.1.le, hσ.2⟩, hc⟩
      linarith [hσ.1]
    have hs1' : ‖(z s).1‖ ≤ 1 := hs1
    refine key s hs (by linarith) fun σ hσ => ?_
    rcases hσ.1.eq_or_lt with e | e
    · subst e
      by_contra hc
      push Not at hc
      have h5 : ‖(z s).1‖ < 1 := by linarith
      have hsT : s < T := by
        refine lt_of_le_of_ne hs.2 fun e => ?_
        have := h.far hn hT
        rw [← hz, ← e] at this; linarith
      have h6 : ∀ᶠ σ in 𝓝[>] s, ‖(z σ).1‖ < 1 :=
        nhdsWithin_le_nhds ((ht.cont.fst.norm.tendsto s).eventually_lt_const h5)
      have h7 : ∀ᶠ σ in 𝓝[>] s, σ ∈ Ioc s T := Ioc_mem_nhdsGT hsT
      obtain ⟨σ, h8, h9⟩ := (h6.and h7).exists
      linarith [hgt σ h9]
    · linarith [hgt σ ⟨e, hσ.2⟩]
  · push Not at hm
    refine key 0 ⟨le_rfl, hT0⟩ ?_ fun σ hσ => by linarith [hm σ hσ]
    rw [(St.zero hn).1, h.a1]

end PaperVerify.IM3

#print axioms PaperVerify.IM3.gauss_L2
#print axioms PaperVerify.IM3.exit_line
#print axioms PaperVerify.IM3.St.far
