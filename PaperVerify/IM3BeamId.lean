import PaperVerify.IM3BeamBd

/-!
# The approximate identity and the sharp bound

For `F = χ₀ψ₀`, `G ∈ C¹_c` supported in `B̄₂`, and `T = Tb 𝒩`:
* `beam_id`: `|2ik·PP(G,F) + ∫₀^T∫ G χ_σψ_σ| ≤ C (k^{−1/2}‖u_G‖_{L²(B̄_{3/2})} + k^{−N}‖G‖₂)`;
* `main_term`: `|∫₀^T∫ G χ_σψ_σ| ≤ C k⁻¹ ‖G‖₂`;
* `sharp_L2`: `‖u_F‖²_{L²(B̄_{3/2})} ≤ C k⁻⁴`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- `‖G‖_{L²}` -/
noncomputable def L2n (G : E3 → ℂ) : ℝ := Real.sqrt (∫ x, ‖G x‖ ^ 2)

/-- `‖u‖_{L²(B̄_{3/2})}` -/
noncomputable def L2B (u : E3 → ℂ) : ℝ := Real.sqrt (∫ x in closedBall (0 : E3) (3 / 2), ‖u x‖ ^ 2)

lemma L2n_nonneg (G : E3 → ℂ) : 0 ≤ L2n G := Real.sqrt_nonneg _
lemma L2B_nonneg (u : E3 → ℂ) : 0 ≤ L2B u := Real.sqrt_nonneg _

lemma cs_set {s : Set E3} {f g : E3 → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : IntegrableOn (fun x => f x ^ 2) s) (hg : Integrable fun x => g x ^ 2) :
    ∫ x in s, f x * g x ≤ Real.sqrt (∫ x in s, f x ^ 2) * Real.sqrt (∫ x, g x ^ 2) := by
  have h1 := norm_integral_sq_le (μ := volume.restrict s) (F := fun x => f x * g x) (f := f) (g := g)
    (fun y => by rw [Real.norm_of_nonneg (mul_nonneg (hf0 y) (hg0 y))]) hf hg.restrict
  have h2 : ∫ x in s, g x ^ 2 ≤ ∫ x, g x ^ 2 :=
    setIntegral_le_integral hg (Eventually.of_forall fun x => sq_nonneg _)
  have hA : 0 ≤ ∫ x in s, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 hA)
  rw [Real.norm_eq_abs, sq_abs] at h3
  rw [← Real.sqrt_mul hA]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h3)

lemma sup_of_sq {Cs k I v : ℝ} (hCs : 0 ≤ Cs) (hk : 0 ≤ k) (hv : 0 ≤ v) (h : v ^ 2 ≤ Cs * k ^ 2 * I) :
    v ≤ Real.sqrt Cs * k * Real.sqrt I := by
  have h1 := Real.abs_le_sqrt h
  rw [abs_of_nonneg hv, Real.sqrt_mul (mul_nonneg hCs (sq_nonneg k)), Real.sqrt_mul hCs,
    Real.sqrt_sq hk] at h1
  exact h1

lemma chc_norm_le (x0 x : E3) : ‖chc x0 x‖ ≤ 1 := by
  have hch := ch_range (x - x0)
  rw [chc, Complex.norm_real, Real.norm_of_nonneg hch.1]; exact hch.2

lemma bm_Sr (k : ℝ) (z : ℝ → E3 × E3) (X Y : ℝ → Mt) (σ : ℝ) : Sr (bm k z X Y σ) :=
  ⟨contDiff_infty.1 ((chc_smooth _).mul (wps_smooth k z X Y σ)) 1,
   HasCompactSupport.intro (isCompact_closedBall (z σ).1 (1 / 2)) fun x hx => bm_zero (by
      have : 1 / 2 < ‖x - (z σ).1‖ := by simpa [dist_eq_norm] using hx
      exact this.le)⟩

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a b : E3} {w : ℝ} {X Y : ℝ → Mt}

/-- Interchange of the time integral and the space integral -/
lemma gauss_swap (hn : 𝒩.mem n) (a b : E3) (c : ℝ) {H : E3 → ℝ} (hH : Continuous H) {s : Set E3}
    (hs : IsCompact s) :
    Continuous (fun σ => ∫ x in s, H x * gt n a b c σ x) ∧
    ∫ σ in (0:ℝ)..Tb 𝒩, ∫ x in s, H x * gt n a b c σ x = ∫ x in s, H x * Eg 𝒩 n a b c x := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have cg : Continuous fun q : ℝ × E3 => H q.2 * gt n a b c q.1 q.2 :=
    (hH.comp continuous_snd).mul (gt_cont hn a b c)
  refine ⟨continuous_parametric_integral_of_continuous
    (f := fun (σ : ℝ) (x : E3) => H x * gt n a b c σ x) cg hs, ?_⟩
  rw [intervalIntegral.integral_of_le hT]
  have hsw := integral_integral_swap (μ := volume.restrict (Ioc (0:ℝ) (Tb 𝒩))) (ν := volume.restrict s)
    (f := fun (σ : ℝ) (x : E3) => H x * gt n a b c σ x) (by
      rw [Measure.prod_restrict]
      exact (cg.continuousOn.integrableOn_compact (isCompact_Icc.prod hs)).mono_set
        (prod_mono Ioc_subset_Icc_self subset_rfl))
  rw [hsw]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show ∫ σ in Ioc (0:ℝ) (Tb 𝒩), H x * gt n a b c σ x = H x * Eg 𝒩 n a b c x
  rw [Eg, integral_const_mul]

/-- Bound for `Rs` at fixed `σ` -/
lemma Rs_pt (hn : 𝒩.mem n) (h : St a b) (hL : LinSys (Wr n a b) w X Y) {k : ℝ} (hk : 1 ≤ k)
    {G : E3 → ℂ} (hG : Sr G) {c₁ C₁ c₂ C₂ U : ℝ}
    (H1 : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ∀ x,
      ‖chc (traj n (a, b) σ).1 x * ((k : ℂ) ^ 2 * rem n (traj n (a, b)) (Wr n a b) σ x *
        wps k (traj n (a, b)) X Y σ x)‖ ≤ C₁ * Real.sqrt k * gt n a b (c₁ * k) σ x ∧
      (3 / 2 ≤ ‖x‖ → chc (traj n (a, b) σ).1 x * ((k : ℂ) ^ 2 *
        rem n (traj n (a, b)) (Wr n a b) σ x * wps k (traj n (a, b)) X Y σ x) = 0))
    (H2 : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ∀ x,
      ‖cmm k (traj n (a, b)) X Y σ x‖ ≤ C₂ * k * Real.exp (-(c₂ * k)) ∧
      (1 / 2 < ‖x - (traj n (a, b) σ).1‖ → cmm k (traj n (a, b)) X Y σ x = 0))
    (hU : ∀ x, ‖sol n k G x‖ ≤ U) {σ : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ Tb 𝒩) :
    ‖Rs 𝒩 n k (traj n (a, b)) (Wr n a b) X Y G σ‖ ≤
      C₁ * Real.sqrt k * (∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k G x‖ * gt n a b (c₁ * k) σ x) +
      volume.real (closedBall (0 : E3) (1 / 2)) * (U * (C₂ * k * Real.exp (-(c₂ * k)))) := by
  rw [Rs_eq h hn hL hk hG h0 hσ]
  have hu := (sol_spec 𝒩.μ_pos hn.med hk hG).1.continuous
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  have hgc : Continuous fun x => gt n a b (c₁ * k) σ x := cont_sr (gt_cont hn a b (c₁ * k)) σ
  have i1 : IntegrableOn (fun x => C₁ * Real.sqrt k * (‖sol n k G x‖ * gt n a b (c₁ * k) σ x))
      (closedBall (0 : E3) (3 / 2)) :=
    (continuous_const.mul (hu.norm.mul hgc)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have i2 : IntegrableOn (fun _ : E3 => U * (C₂ * k * Real.exp (-(c₂ * k))))
      (closedBall (traj n (a, b) σ).1 (1 / 2)) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have j1 := i1.integrable_indicator measurableSet_closedBall
  have j2 := i2.integrable_indicator measurableSet_closedBall
  have js : Integrable fun x => (closedBall (0 : E3) (3 / 2)).indicator
      (fun x => C₁ * Real.sqrt k * (‖sol n k G x‖ * gt n a b (c₁ * k) σ x)) x +
      (closedBall (traj n (a, b) σ).1 (1 / 2)).indicator
        (fun _ : E3 => U * (C₂ * k * Real.exp (-(c₂ * k)))) x := j1.add j2
  have hpt : ∀ x, ‖sol n k G x * rr n k (traj n (a, b)) (Wr n a b) X Y σ x‖ ≤
      (closedBall (0 : E3) (3 / 2)).indicator
        (fun x => C₁ * Real.sqrt k * (‖sol n k G x‖ * gt n a b (c₁ * k) σ x)) x +
      (closedBall (traj n (a, b) σ).1 (1 / 2)).indicator
        (fun _ : E3 => U * (C₂ * k * Real.exp (-(c₂ * k)))) x := fun x => by
    obtain ⟨a1, a2⟩ := H1 σ h0 hσ x
    obtain ⟨b1, b2⟩ := H2 σ h0 hσ x
    have hun := norm_nonneg (sol n k G x)
    rw [norm_mul, rr]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hun).trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · by_cases hx : x ∈ closedBall (0 : E3) (3 / 2)
      · rw [indicator_of_mem hx]
        calc _ ≤ ‖sol n k G x‖ * (C₁ * Real.sqrt k * gt n a b (c₁ * k) σ x) :=
              mul_le_mul_of_nonneg_left a1 hun
          _ = _ := by ring
      · rw [indicator_of_notMem hx]
        have hx' : 3 / 2 < ‖x‖ := by simpa using hx
        rw [a2 hx'.le, norm_zero, mul_zero]
    · by_cases hx : x ∈ closedBall (traj n (a, b) σ).1 (1 / 2)
      · rw [indicator_of_mem hx]
        exact mul_le_mul (hU x) b1 (norm_nonneg _) hU0
      · rw [indicator_of_notMem hx]
        have hx' : 1 / 2 < ‖x - (traj n (a, b) σ).1‖ := by simpa [dist_eq_norm] using hx
        rw [b2 hx', norm_zero, mul_zero]
  have h3 := norm_integral_le_of_norm_le js (Eventually.of_forall hpt)
  refine h3.trans (le_of_eq ?_)
  have e1 : ∫ x in closedBall (0 : E3) (3 / 2),
      C₁ * Real.sqrt k * (‖sol n k G x‖ * gt n a b (c₁ * k) σ x) =
      C₁ * Real.sqrt k * ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k G x‖ * gt n a b (c₁ * k) σ x :=
    integral_const_mul _ _
  have e2 : ∫ _x in closedBall (traj n (a, b) σ).1 (1 / 2), U * (C₂ * k * Real.exp (-(c₂ * k))) =
      volume.real (closedBall (0 : E3) (1 / 2)) * (U * (C₂ * k * Real.exp (-(c₂ * k)))) := by
    rw [setIntegral_const, smul_eq_mul]
    simp only [measureReal_def]
    rw [Measure.addHaar_closedBall_center]
  rw [integral_add j1 j2, integral_indicator measurableSet_closedBall,
    integral_indicator measurableSet_closedBall, e1, e2]

/-- Bound for `∫₀^T Rs` -/
theorem Rs_int (𝒩 : CausticClass) (w : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → ∀ a b, St a b →
    ∀ X Y, LinSys (Wr n a b) w X Y → ∀ k : ℝ, 1 ≤ k → ∀ G, Sr G → (∀ x, 2 < ‖x‖ → G x = 0) →
      ‖∫ σ in (0:ℝ)..Tb 𝒩, Rs 𝒩 n k (traj n (a, b)) (Wr n a b) X Y G σ‖ ≤
        C * ((Real.sqrt k)⁻¹ * L2B (sol n k G) + k⁻¹ ^ N * L2n G) := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨c₁, C₁, hc₁, hC₁, H1⟩ := rem_part 𝒩 w
  obtain ⟨c₂, C₂, hc₂, hC₂, H2⟩ := cmm_part 𝒩 w
  obtain ⟨Cs, hCs, HS⟩ := sol_sup 𝒩
  obtain ⟨C₃, hC₃, H3⟩ := gauss_L2 𝒩 hc₁
  obtain ⟨D, hD, HD⟩ := pow_exp (N + 2) hc₂
  have hV : 0 ≤ volume.real (closedBall (0 : E3) (1 / 2)) := measureReal_nonneg
  refine ⟨C₁ * Real.sqrt C₃ +
    Tb 𝒩 * (volume.real (closedBall (0 : E3) (1 / 2)) * (Real.sqrt Cs * C₂ * D)), by positivity, ?_⟩
  intro n hn a b h X Y hL k hk G hG hG0
  have hk0 : 0 < k := by linarith
  obtain ⟨g, -, -, -, -, hsup⟩ := HS n hn k hk G hG hG0
  have hU : ∀ x, ‖sol n k G x‖ ≤ Real.sqrt Cs * k * L2n G := fun x =>
    sup_of_sq hCs hk0.le (norm_nonneg _) (hsup x)
  have hu := (sol_spec 𝒩.μ_pos hn.med hk hG).1.continuous
  have hsw := gauss_swap (𝒩 := 𝒩) hn a b (c₁ * k) hu.norm (isCompact_closedBall (0 : E3) (3 / 2))
  have hJc : Continuous fun σ => ∫ x in closedBall (0 : E3) (3 / 2),
      ‖sol n k G x‖ * gt n a b (c₁ * k) σ x := hsw.1
  have hJs : ∫ σ in (0:ℝ)..Tb 𝒩, ∫ x in closedBall (0 : E3) (3 / 2),
      ‖sol n k G x‖ * gt n a b (c₁ * k) σ x =
      ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k G x‖ * Eg 𝒩 n a b (c₁ * k) x := hsw.2
  have hb : ∀ σ ∈ Ioc (0:ℝ) (Tb 𝒩), ‖Rs 𝒩 n k (traj n (a, b)) (Wr n a b) X Y G σ‖ ≤
      C₁ * Real.sqrt k * (∫ x in closedBall (0 : E3) (3 / 2),
        ‖sol n k G x‖ * gt n a b (c₁ * k) σ x) +
      volume.real (closedBall (0 : E3) (1 / 2)) *
        (Real.sqrt Cs * k * L2n G * (C₂ * k * Real.exp (-(c₂ * k)))) :=
    fun σ hσ => Rs_pt hn h hL hk hG (H1 n hn a b h X Y hL k hk) (H2 n hn a b h X Y hL k hk) hU
      hσ.1.le hσ.2
  have hc1 : Continuous fun σ => C₁ * Real.sqrt k * ∫ x in closedBall (0 : E3) (3 / 2),
      ‖sol n k G x‖ * gt n a b (c₁ * k) σ x := continuous_const.mul hJc
  have hc2 : Continuous fun _σ : ℝ => volume.real (closedBall (0 : E3) (1 / 2)) *
      (Real.sqrt Cs * k * L2n G * (C₂ * k * Real.exp (-(c₂ * k)))) := continuous_const
  have hbi : IntervalIntegrable (fun σ => C₁ * Real.sqrt k * (∫ x in closedBall (0 : E3) (3 / 2),
        ‖sol n k G x‖ * gt n a b (c₁ * k) σ x) +
      volume.real (closedBall (0 : E3) (1 / 2)) *
        (Real.sqrt Cs * k * L2n G * (C₂ * k * Real.exp (-(c₂ * k))))) volume 0 (Tb 𝒩) :=
    (hc1.add hc2).intervalIntegrable _ _
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hT (Eventually.of_forall hb) hbi
  refine h1.trans ?_
  have e1 : ∫ σ in (0:ℝ)..Tb 𝒩, C₁ * Real.sqrt k * ∫ x in closedBall (0 : E3) (3 / 2),
      ‖sol n k G x‖ * gt n a b (c₁ * k) σ x = C₁ * Real.sqrt k *
      ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k G x‖ * Eg 𝒩 n a b (c₁ * k) x := by
    rw [intervalIntegral.integral_const_mul, hJs]
  have e2 : ∫ _σ in (0:ℝ)..Tb 𝒩, volume.real (closedBall (0 : E3) (1 / 2)) *
      (Real.sqrt Cs * k * L2n G * (C₂ * k * Real.exp (-(c₂ * k)))) =
      Tb 𝒩 * (volume.real (closedBall (0 : E3) (1 / 2)) *
        (Real.sqrt Cs * k * L2n G * (C₂ * k * Real.exp (-(c₂ * k))))) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), e1, e2]
  -- a real inequality
  obtain ⟨hEi, hEb⟩ := H3 n hn a b h k hk0
  have hf : IntegrableOn (fun x => ‖sol n k G x‖ ^ 2) (closedBall (0 : E3) (3 / 2)) :=
    (hu.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have p0 := cs_set (s := closedBall (0 : E3) (3 / 2)) (f := fun x => ‖sol n k G x‖)
    (g := Eg 𝒩 n a b (c₁ * k)) (fun x => norm_nonneg _) (fun x => Eg_nonneg _ _) hf hEi
  have hsq : Real.sqrt (∫ x, Eg 𝒩 n a b (c₁ * k) x ^ 2) ≤ Real.sqrt C₃ / k := by
    have := Real.sqrt_le_sqrt hEb
    rwa [Real.sqrt_div hC₃.le, Real.sqrt_sq hk0.le] at this
  have hLB := L2B_nonneg (sol n k G)
  have hL0 := L2n_nonneg G
  have p1 : ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k G x‖ * Eg 𝒩 n a b (c₁ * k) x ≤
      L2B (sol n k G) * (Real.sqrt C₃ / k) := p0.trans (mul_le_mul_of_nonneg_left hsq hLB)
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hsk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  have hsi : Real.sqrt k / k = (Real.sqrt k)⁻¹ := by
    rw [div_eq_iff hk0.ne', inv_mul_eq_div, eq_div_iff hs.ne']; exact hsk
  have q1 : C₁ * Real.sqrt k * (∫ x in closedBall (0 : E3) (3 / 2),
      ‖sol n k G x‖ * Eg 𝒩 n a b (c₁ * k) x) ≤
      C₁ * Real.sqrt C₃ * ((Real.sqrt k)⁻¹ * L2B (sol n k G)) := by
    calc _ ≤ C₁ * Real.sqrt k * (L2B (sol n k G) * (Real.sqrt C₃ / k)) :=
          mul_le_mul_of_nonneg_left p1 (by positivity)
      _ = C₁ * Real.sqrt C₃ * ((Real.sqrt k / k) * L2B (sol n k G)) := by ring
      _ = _ := by rw [hsi]
  have e5 : k⁻¹ ^ N * k ^ (N + 2) = k * k := by
    rw [pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hk0.ne', one_pow, one_mul]; ring
  have hkN : 0 ≤ k⁻¹ ^ N := by positivity
  have p2 : k * k * Real.exp (-(c₂ * k)) ≤ D * k⁻¹ ^ N := by
    calc k * k * Real.exp (-(c₂ * k)) = k⁻¹ ^ N * (k ^ (N + 2) * Real.exp (-(c₂ * k))) := by
          rw [← mul_assoc, e5]
      _ ≤ k⁻¹ ^ N * D := mul_le_mul_of_nonneg_left (HD k hk) hkN
      _ = _ := by ring
  have q2 : Tb 𝒩 * (volume.real (closedBall (0 : E3) (1 / 2)) *
      (Real.sqrt Cs * k * L2n G * (C₂ * k * Real.exp (-(c₂ * k))))) ≤
      Tb 𝒩 * (volume.real (closedBall (0 : E3) (1 / 2)) * (Real.sqrt Cs * C₂ * D)) *
        (k⁻¹ ^ N * L2n G) := by
    calc _ = Tb 𝒩 * (volume.real (closedBall (0 : E3) (1 / 2)) * (Real.sqrt Cs * C₂ * L2n G)) *
          (k * k * Real.exp (-(c₂ * k))) := by ring
      _ ≤ Tb 𝒩 * (volume.real (closedBall (0 : E3) (1 / 2)) * (Real.sqrt Cs * C₂ * L2n G)) *
          (D * k⁻¹ ^ N) := mul_le_mul_of_nonneg_left p2 (by positivity)
      _ = _ := by ring
  have cross1 : 0 ≤ C₁ * Real.sqrt C₃ * (k⁻¹ ^ N * L2n G) := by positivity
  have cross2 : 0 ≤ Tb 𝒩 * (volume.real (closedBall (0 : E3) (1 / 2)) * (Real.sqrt Cs * C₂ * D)) *
      ((Real.sqrt k)⁻¹ * L2B (sol n k G)) := by positivity
  linarith

/-- The final term -/
theorem end_term (𝒩 : CausticClass) (w : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → ∀ a b,
    St a b → ∀ X Y, LinSys (Wr n a b) w X Y → ∀ k : ℝ, 1 ≤ k → ∀ G, Sr G →
      (∀ x, 2 < ‖x‖ → G x = 0) →
      ‖∫ x, sol n k G x * bm k (traj n (a, b)) X Y (Tb 𝒩) x‖ ≤ C * k⁻¹ ^ N * L2n G := by
  obtain ⟨Ct, hCt, HT⟩ := tail_B2 𝒩 w (N + 1)
  obtain ⟨Cs, hCs, HS⟩ := sol_sup 𝒩
  have hV : 0 ≤ volume.real (closedBall (0 : E3) 2) := measureReal_nonneg
  refine ⟨Real.sqrt Cs * (Real.sqrt (volume.real (closedBall (0 : E3) 2)) * Ct), by positivity, ?_⟩
  intro n hn a b h X Y hL k hk G hG hG0
  have hk0 : 0 < k := by linarith
  obtain ⟨g, hg, e, hg0, hgL, -⟩ := HS n hn k hk G hG hG0
  have hB := bm_Sr k (traj n (a, b)) X Y (Tb 𝒩)
  rw [e, conv_symm k hg.1.c1.continuous hg.1.cs hB.c1.continuous hB.cs]
  have hc0 : 0 ≤ Ct * k⁻¹ ^ (N + 1) := by positivity
  have hF : ∀ x, ‖g x * conv k (bm k (traj n (a, b)) X Y (Tb 𝒩)) x‖ ≤
      ‖g x‖ * (closedBall (0 : E3) 2).indicator (fun _ => Ct * k⁻¹ ^ (N + 1)) x := fun x => by
    rw [norm_mul]
    by_cases hx : x ∈ closedBall (0 : E3) 2
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_left (HT n hn a b h X Y hL k hk x (by simpa using hx)) (norm_nonneg _)
    · have hx' : 2 < ‖x‖ := by simpa using hx
      rw [hg0 x hx', norm_zero, zero_mul, zero_mul]
  have hsq : (fun x => ((closedBall (0 : E3) 2).indicator (fun _ => Ct * k⁻¹ ^ (N + 1)) x) ^ 2) =
      (closedBall (0 : E3) 2).indicator (fun _ => (Ct * k⁻¹ ^ (N + 1)) ^ 2) := by
    funext x
    by_cases hx : x ∈ closedBall (0 : E3) 2
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]; norm_num
  have ic : Integrable ((closedBall (0 : E3) 2).indicator fun _ : E3 => (Ct * k⁻¹ ^ (N + 1)) ^ 2) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have ig : Integrable fun x => ‖g x‖ ^ 2 := int_sq hg.1.c1.continuous hg0
  have h1 := norm_integral_sq_le (μ := (volume : Measure E3)) hF ig (by rw [hsq]; exact ic)
  rw [hsq, integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul] at h1
  have hI0 : 0 ≤ ∫ x, ‖G x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hL2 : L2n G ^ 2 = ∫ x, ‖G x‖ ^ 2 := Real.sq_sqrt hI0
  have e5 : k * k⁻¹ ^ (N + 1) = k⁻¹ ^ N := by
    rw [pow_succ, mul_left_comm, mul_inv_cancel₀ hk0.ne', mul_one]
  have h2 : ‖∫ x, g x * conv k (bm k (traj n (a, b)) X Y (Tb 𝒩)) x‖ ^ 2 ≤
      (Real.sqrt Cs * (Real.sqrt (volume.real (closedBall (0 : E3) 2)) * Ct) * k⁻¹ ^ N * L2n G) ^ 2 := by
    refine h1.trans ?_
    have h3 := mul_le_mul_of_nonneg_right hgL
      (mul_nonneg hV (sq_nonneg (Ct * k⁻¹ ^ (N + 1))))
    refine h3.trans (le_of_eq ?_)
    rw [← e5, ← hL2]
    have s1 : Real.sqrt Cs ^ 2 = Cs := Real.sq_sqrt hCs
    have s2 : Real.sqrt (volume.real (closedBall (0 : E3) 2)) ^ 2 =
        volume.real (closedBall (0 : E3) 2) := Real.sq_sqrt hV
    calc Cs * k ^ 2 * L2n G ^ 2 * (volume.real (closedBall (0 : E3) 2) * (Ct * k⁻¹ ^ (N + 1)) ^ 2) =
          Real.sqrt Cs ^ 2 * k ^ 2 * L2n G ^ 2 * (Real.sqrt (volume.real (closedBall (0 : E3) 2)) ^ 2 *
            (Ct * k⁻¹ ^ (N + 1)) ^ 2) := by rw [s1, s2]
      _ = _ := by ring
  exact le_of_sq_le_sq h2 (by have := L2n_nonneg G; positivity)

/-- Bound for the main term -/
theorem main_term (𝒩 : CausticClass) (w : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → ∀ a b, St a b →
    ∀ X Y, LinSys (Wr n a b) w X Y → ∀ k : ℝ, 1 ≤ k → ∀ G : E3 → ℂ, Continuous G →
      (∀ x, 2 < ‖x‖ → G x = 0) →
      ‖∫ σ in (0:ℝ)..Tb 𝒩, ∫ x, G x * bm k (traj n (a, b)) X Y σ x‖ ≤ C * k⁻¹ * L2n G := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨c₀, C₀, hc₀, hC₀, H⟩ := wps_bound 𝒩 w hT
  obtain ⟨C₃, hC₃, H3⟩ := gauss_L2 𝒩 hc₀
  refine ⟨C₀ * Real.sqrt C₃, by positivity, ?_⟩
  intro n hn a b h X Y hL k hk G hG hG0
  have hk0 : 0 < k := by linarith
  have hsw := gauss_swap (𝒩 := 𝒩) hn a b (c₀ * k) hG.norm (isCompact_closedBall (0 : E3) 2)
  have hJc : Continuous fun σ => ∫ x in closedBall (0 : E3) 2, ‖G x‖ * gt n a b (c₀ * k) σ x := hsw.1
  have hJs : ∫ σ in (0:ℝ)..Tb 𝒩, ∫ x in closedBall (0 : E3) 2, ‖G x‖ * gt n a b (c₀ * k) σ x =
      ∫ x in closedBall (0 : E3) 2, ‖G x‖ * Eg 𝒩 n a b (c₀ * k) x := hsw.2
  have hb : ∀ σ ∈ Ioc (0:ℝ) (Tb 𝒩), ‖∫ x, G x * bm k (traj n (a, b)) X Y σ x‖ ≤
      C₀ * ∫ x in closedBall (0 : E3) 2, ‖G x‖ * gt n a b (c₀ * k) σ x := fun σ hσ => by
    have hgc : Continuous fun x => gt n a b (c₀ * k) σ x := cont_sr (gt_cont hn a b (c₀ * k)) σ
    have i1 : IntegrableOn (fun x => C₀ * (‖G x‖ * gt n a b (c₀ * k) σ x)) (closedBall (0 : E3) 2) :=
      (continuous_const.mul (hG.norm.mul hgc)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)
    have j1 := i1.integrable_indicator measurableSet_closedBall
    have hpt : ∀ x, ‖G x * bm k (traj n (a, b)) X Y σ x‖ ≤ (closedBall (0 : E3) 2).indicator
        (fun x => C₀ * (‖G x‖ * gt n a b (c₀ * k) σ x)) x := fun x => by
      by_cases hx : x ∈ closedBall (0 : E3) 2
      · rw [indicator_of_mem hx, norm_mul, bm, norm_mul, gt_eq]
        have h1 := H n hn a b X Y hL k hk0.le σ hσ.1.le hσ.2 x
        have h2 := chc_norm_le (traj n (a, b) σ).1 x
        have h3 : ‖chc (traj n (a, b) σ).1 x‖ * ‖wps k (traj n (a, b)) X Y σ x‖ ≤
            1 * (C₀ * Real.exp (-(c₀ * k * ‖x - (traj n (a, b) σ).1‖ ^ 2))) :=
          mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
        calc _ ≤ ‖G x‖ * (1 * (C₀ * Real.exp (-(c₀ * k * ‖x - (traj n (a, b) σ).1‖ ^ 2)))) :=
              mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
          _ = _ := by ring
      · have hx' : 2 < ‖x‖ := by simpa using hx
        rw [indicator_of_notMem hx, hG0 x hx', zero_mul, norm_zero]
    have h3 := norm_integral_le_of_norm_le j1 (Eventually.of_forall hpt)
    rwa [integral_indicator measurableSet_closedBall, integral_const_mul] at h3
  have hc1 : Continuous fun σ => C₀ * ∫ x in closedBall (0 : E3) 2, ‖G x‖ * gt n a b (c₀ * k) σ x :=
    continuous_const.mul hJc
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hT (Eventually.of_forall hb)
    (hc1.intervalIntegrable _ _)
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul, hJs]
  obtain ⟨hEi, hEb⟩ := H3 n hn a b h k hk0
  have hf : IntegrableOn (fun x => ‖G x‖ ^ 2) (closedBall (0 : E3) 2) :=
    (hG.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have p0 := cs_set (s := closedBall (0 : E3) 2) (f := fun x => ‖G x‖)
    (g := Eg 𝒩 n a b (c₀ * k)) (fun x => norm_nonneg _) (fun x => Eg_nonneg _ _) hf hEi
  have hsq : Real.sqrt (∫ x, Eg 𝒩 n a b (c₀ * k) x ^ 2) ≤ Real.sqrt C₃ / k := by
    have := Real.sqrt_le_sqrt hEb
    rwa [Real.sqrt_div hC₃.le, Real.sqrt_sq hk0.le] at this
  have hGi : Integrable fun x => ‖G x‖ ^ 2 := int_sq hG hG0
  have hle : Real.sqrt (∫ x in closedBall (0 : E3) 2, ‖G x‖ ^ 2) ≤ L2n G :=
    Real.sqrt_le_sqrt (setIntegral_le_integral hGi (Eventually.of_forall fun x => sq_nonneg _))
  have hL0 := L2n_nonneg G
  have p1 : ∫ x in closedBall (0 : E3) 2, ‖G x‖ * Eg 𝒩 n a b (c₀ * k) x ≤
      L2n G * (Real.sqrt C₃ / k) :=
    p0.trans (mul_le_mul hle hsq (Real.sqrt_nonneg _) hL0)
  calc _ ≤ C₀ * (L2n G * (Real.sqrt C₃ / k)) := mul_le_mul_of_nonneg_left p1 hC₀.le
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- **The approximate identity** -/
theorem beam_id (𝒩 : CausticClass) (w : ℝ) (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → ∀ a b, St a b →
    ∀ X Y, LinSys (Wr n a b) w X Y → ∀ k : ℝ, 1 ≤ k → ∀ G, Sr G → (∀ x, 2 < ‖x‖ → G x = 0) →
      ‖2 * Complex.I * k * PP n k G (bm k (traj n (a, b)) X Y 0) +
        ∫ σ in (0:ℝ)..Tb 𝒩, ∫ x, G x * bm k (traj n (a, b)) X Y σ x‖ ≤
        C * ((Real.sqrt k)⁻¹ * L2B (sol n k G) + k⁻¹ ^ N * L2n G) := by
  obtain ⟨CA, hCA, HA⟩ := Rs_int 𝒩 w N
  obtain ⟨CB, hCB, HB⟩ := end_term 𝒩 w (N + 1)
  refine ⟨CA + 2 * CB, by positivity, ?_⟩
  intro n hn a b h X Y hL k hk G hG hG0
  have hk0 : 0 < k := by linarith
  have hex := beam_exact h hn hL hk hG
  have hA := HA n hn a b h X Y hL k hk G hG hG0
  have hB := HB n hn a b h X Y hL k hk G hG hG0
  have e : 2 * Complex.I * k * PP n k G (bm k (traj n (a, b)) X Y 0) +
      ∫ σ in (0:ℝ)..Tb 𝒩, ∫ x, G x * bm k (traj n (a, b)) X Y σ x =
      2 * Complex.I * k * (∫ x, sol n k G x * bm k (traj n (a, b)) X Y (Tb 𝒩) x) -
        ∫ σ in (0:ℝ)..Tb 𝒩, Rs 𝒩 n k (traj n (a, b)) (Wr n a b) X Y G σ := by
    rw [PP]; linear_combination -hex
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have a5 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have e2 : ‖2 * Complex.I * (k : ℂ) * (∫ x, sol n k G x * bm k (traj n (a, b)) X Y (Tb 𝒩) x)‖ =
      2 * k * ‖∫ x, sol n k G x * bm k (traj n (a, b)) X Y (Tb 𝒩) x‖ := by
    simp only [norm_mul, a5, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hk0.le]
  rw [e2]
  have e5 : k * k⁻¹ ^ (N + 1) = k⁻¹ ^ N := by
    rw [pow_succ, mul_left_comm, mul_inv_cancel₀ hk0.ne', mul_one]
  have h1 : 2 * k * ‖∫ x, sol n k G x * bm k (traj n (a, b)) X Y (Tb 𝒩) x‖ ≤
      2 * CB * (k⁻¹ ^ N * L2n G) := by
    calc _ ≤ 2 * k * (CB * k⁻¹ ^ (N + 1) * L2n G) := mul_le_mul_of_nonneg_left hB (by positivity)
      _ = 2 * CB * ((k * k⁻¹ ^ (N + 1)) * L2n G) := by ring
      _ = _ := by rw [e5]
  have hLB := L2B_nonneg (sol n k G)
  have hL0 := L2n_nonneg G
  have cross1 : 0 ≤ CA * (k⁻¹ ^ N * L2n G) := by positivity
  have cross2 : 0 ≤ 2 * CB * ((Real.sqrt k)⁻¹ * L2B (sol n k G)) := by positivity
  have cross3 : 0 ≤ CA * ((Real.sqrt k)⁻¹ * L2B (sol n k G)) := by positivity
  linarith

end

/-! ## The sharp bound -/

/-- A cutoff equal to 1 on `B̄_{3/2}` and supported in `B̄₂` -/
noncomputable def thb : ContDiffBump (0 : E3) := ⟨3 / 2, 2, by norm_num, by norm_num⟩

/-- The source `θ²·conj u` used in the duality argument -/
noncomputable def dG (u : E3 → ℂ) (x : E3) : ℂ := ((thb x ^ 2 : ℝ) : ℂ) * Complex.conjCLE (u x)

lemma dG_spec {u : E3 → ℂ} (hu : ContDiff ℝ 2 u) : Sr (dG u) ∧ (∀ x, 2 < ‖x‖ → dG u x = 0) ∧
    (∀ x, u x * dG u x = ((thb x ^ 2 * ‖u x‖ ^ 2 : ℝ) : ℂ)) ∧
    (∫ x, ‖dG u x‖ ^ 2) ≤ ∫ x, thb x ^ 2 * ‖u x‖ ^ 2 ∧
    (∫ x in closedBall (0 : E3) (3 / 2), ‖u x‖ ^ 2) ≤ ∫ x, thb x ^ 2 * ‖u x‖ ^ 2 := by
  have hθs : ContDiff ℝ ∞ (thb : E3 → ℝ) := thb.contDiff
  have hθ0 : ∀ x : E3, 2 ≤ ‖x‖ → thb x = 0 := fun x hx =>
    thb.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  have hθ1 : ∀ x : E3, ‖x‖ ≤ 3 / 2 → thb x = 1 := fun x hx =>
    thb.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hx)
  have hθr : ∀ x : E3, 0 ≤ thb x ∧ thb x ≤ 1 := fun x => ⟨thb.nonneg, thb.le_one⟩
  have hz : ∀ x, 2 < ‖x‖ → dG u x = 0 := fun x hx => by simp [dG, hθ0 x hx.le]
  have hc1 : ContDiff ℝ 1 (dG u) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_infty.1 (hθs.pow 2) 1)).mul
      (Complex.conjCLE.contDiff.comp (hu.of_le (by norm_num)))
  have hcs : HasCompactSupport (dG u) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E3) 2) fun x hx => hz x (by simpa using hx)
  have hQc : Continuous fun x => thb x ^ 2 * ‖u x‖ ^ 2 :=
    (hθs.continuous.pow 2).mul (hu.continuous.norm.pow 2)
  have hQi : Integrable fun x => thb x ^ 2 * ‖u x‖ ^ 2 :=
    hQc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E3) 2)
      fun x hx => by
        have : 2 < ‖x‖ := by simpa using hx
        simp [hθ0 x this.le])
  have hnorm : ∀ x, ‖dG u x‖ = thb x ^ 2 * ‖u x‖ := fun x => by
    rw [dG, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Complex.conjCLE_apply,
      Complex.norm_conj]
  refine ⟨⟨hc1, hcs⟩, hz, fun x => ?_, ?_, ?_⟩
  · have h1 := Complex.mul_conj (u x)
    rw [Complex.normSq_eq_norm_sq] at h1
    rw [dG, Complex.conjCLE_apply]
    push_cast at h1 ⊢
    linear_combination ((thb x : ℝ) : ℂ) ^ 2 * h1
  · refine integral_mono (int_sq hc1.continuous hz) hQi fun x => ?_
    show ‖dG u x‖ ^ 2 ≤ thb x ^ 2 * ‖u x‖ ^ 2
    rw [hnorm x]
    have h1 : thb x ^ 2 ≤ 1 := by nlinarith [(hθr x).1, (hθr x).2]
    have h2 : 0 ≤ thb x ^ 2 * ‖u x‖ ^ 2 := by positivity
    calc (thb x ^ 2 * ‖u x‖) ^ 2 = thb x ^ 2 * (thb x ^ 2 * ‖u x‖ ^ 2) := by ring
      _ ≤ 1 * (thb x ^ 2 * ‖u x‖ ^ 2) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := one_mul _
  · have e : ∫ x in closedBall (0 : E3) (3 / 2), ‖u x‖ ^ 2 =
        ∫ x in closedBall (0 : E3) (3 / 2), thb x ^ 2 * ‖u x‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_closedBall fun x hx => by
        have : ‖x‖ ≤ 3 / 2 := by simpa using hx
        simp [hθ1 x this]
    rw [e]
    exact setIntegral_le_integral hQi (Eventually.of_forall fun x => by positivity)

/-- **The sharp bound**: `‖u_F‖²_{L²(B̄_{3/2})} ≤ C k⁻⁴` for `F = χ₀ψ₀` -/
theorem sharp_L2 (𝒩 : CausticClass) (w : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → ∀ a b, St a b →
    ∀ X Y, LinSys (Wr n a b) w X Y → ∀ k : ℝ, 1 ≤ k →
      ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k (bm k (traj n (a, b)) X Y 0) x‖ ^ 2 ≤ C / k ^ 4 := by
  obtain ⟨C₁, hC₁, H1⟩ := beam_id 𝒩 w 1
  obtain ⟨C₂, hC₂, H2⟩ := main_term 𝒩 w
  have hP0 : 0 < 𝒩.M 0 ^ 2 + 1 := by positivity
  obtain ⟨Cu, hCu, HU⟩ := u_L2 𝒩.μ_pos hP0
  refine ⟨(C₁ * (Real.sqrt Cu + 1) + C₂) ^ 2 / 4, by positivity, ?_⟩
  intro n hn a b h X Y hL k hk
  have hk0 : 0 < k := by linarith
  have hF : Sr (bm k (traj n (a, b)) X Y 0) := bm_Sr _ _ _ _ _
  obtain ⟨u, hu⟩ : ∃ u, u = sol n k (bm k (traj n (a, b)) X Y 0) := ⟨_, rfl⟩
  have hu2 : ContDiff ℝ 2 u := by rw [hu]; exact (sol_spec 𝒩.μ_pos hn.med hk hF).1
  obtain ⟨hGs, hG0, hmul, hGQ, hBQ⟩ := dG_spec hu2
  rw [← hu]
  have hQ0 : 0 ≤ ∫ x, thb x ^ 2 * ‖u x‖ ^ 2 := integral_nonneg fun x => by positivity
  have hPP : PP n k (dG u) (bm k (traj n (a, b)) X Y 0) =
      ((∫ x, thb x ^ 2 * ‖u x‖ ^ 2 : ℝ) : ℂ) := by
    rw [PP_symm 𝒩.μ_pos hn.med hk hGs hF, PP, ← hu]
    simp_rw [hmul]
    exact integral_ofReal
  have hLG : L2n (dG u) ≤ Real.sqrt (∫ x, thb x ^ 2 * ‖u x‖ ^ 2) := Real.sqrt_le_sqrt hGQ
  have h1 := H1 n hn a b h X Y hL k hk (dG u) hGs hG0
  have h2 := H2 n hn a b h X Y hL k hk (dG u) hGs.c1.continuous hG0
  rw [hPP] at h1
  -- bound for `u_G`
  have hn2 : ∀ x, n x ^ 2 ≤ 𝒩.M 0 ^ 2 + 1 := fun x => by
    have h1 := hn.nic.le x
    have h2 := hn.nic.pos x
    nlinarith
  have hU := HU 𝒩.r₀ n 𝒩.r₀_lt hn.med hn2 k hk (dG u) hGs hG0
  have hvc : Continuous (sol n k (dG u)) := sol_cont 𝒩.μ_pos hn.med hk hGs
  have hI0 : 0 ≤ ∫ x, ‖dG u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h3 : L2B (sol n k (dG u)) ≤ Real.sqrt Cu * k⁻¹ * L2n (dG u) := by
    have hi : IntegrableOn (fun x => ‖sol n k (dG u) x‖ ^ 2) (ball (0 : E3) 2) :=
      ((hvc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : E3) 2)).mono_set
        ball_subset_closedBall
    have hsub : ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k (dG u) x‖ ^ 2 ≤
        ∫ x in ball (0 : E3) 2, ‖sol n k (dG u) x‖ ^ 2 :=
      setIntegral_mono_set hi (Eventually.of_forall fun x => sq_nonneg _)
        (Eventually.of_forall (closedBall_subset_ball (by norm_num)))
    have hB0 : 0 ≤ ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k (dG u) x‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have h4 : L2B (sol n k (dG u)) ^ 2 ≤ Cu * k⁻¹ ^ 2 * ∫ x, ‖dG u x‖ ^ 2 := by
      rw [L2B, Real.sq_sqrt hB0]
      have h5 : k ^ 2 * ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k (dG u) x‖ ^ 2 ≤
          Cu * ∫ x, ‖dG u x‖ ^ 2 := (mul_le_mul_of_nonneg_left hsub (sq_nonneg k)).trans hU
      have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg k⁻¹)
      have e6 : k⁻¹ ^ 2 * k ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hk0.ne', one_pow]
      calc _ = k⁻¹ ^ 2 * k ^ 2 * ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k (dG u) x‖ ^ 2 := by
            rw [e6, one_mul]
        _ = k⁻¹ ^ 2 * (k ^ 2 * ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k (dG u) x‖ ^ 2) := by ring
        _ ≤ k⁻¹ ^ 2 * (Cu * ∫ x, ‖dG u x‖ ^ 2) := h6
        _ = _ := by ring
    exact sup_of_sq hCu (inv_nonneg.2 hk0.le) (L2B_nonneg _) h4
  -- conclusion
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (∫ x, thb x ^ 2 * ‖u x‖ ^ 2) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  have hqq : q ^ 2 = ∫ x, thb x ^ 2 * ‖u x‖ ^ 2 := by rw [hq]; exact Real.sq_sqrt hQ0
  rw [← hq] at hLG
  have hLG0 := L2n_nonneg (dG u)
  have hs1 : (Real.sqrt k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hk)
  have hs0 : 0 ≤ (Real.sqrt k)⁻¹ := by positivity
  have hki : 0 < k⁻¹ := inv_pos.2 hk0
  have a5 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have e2 : ‖2 * Complex.I * (k : ℂ) * ((∫ x, thb x ^ 2 * ‖u x‖ ^ 2 : ℝ) : ℂ)‖ =
      2 * k * ∫ x, thb x ^ 2 * ‖u x‖ ^ 2 := by
    simp only [norm_mul, a5, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hk0.le,
      Real.norm_of_nonneg hQ0]
  have h7 : 2 * k * q ^ 2 ≤ (C₁ * (Real.sqrt Cu + 1) + C₂) * k⁻¹ * q := by
    rw [hqq, ← e2]
    have t1 : ‖2 * Complex.I * (k : ℂ) * ((∫ x, thb x ^ 2 * ‖u x‖ ^ 2 : ℝ) : ℂ)‖ ≤
        ‖2 * Complex.I * (k : ℂ) * ((∫ x, thb x ^ 2 * ‖u x‖ ^ 2 : ℝ) : ℂ) +
          ∫ σ in (0:ℝ)..Tb 𝒩, ∫ x, dG u x * bm k (traj n (a, b)) X Y σ x‖ +
        ‖∫ σ in (0:ℝ)..Tb 𝒩, ∫ x, dG u x * bm k (traj n (a, b)) X Y σ x‖ := by
      have := norm_sub_le (2 * Complex.I * (k : ℂ) * ((∫ x, thb x ^ 2 * ‖u x‖ ^ 2 : ℝ) : ℂ) +
        ∫ σ in (0:ℝ)..Tb 𝒩, ∫ x, dG u x * bm k (traj n (a, b)) X Y σ x)
        (∫ σ in (0:ℝ)..Tb 𝒩, ∫ x, dG u x * bm k (traj n (a, b)) X Y σ x)
      rwa [add_sub_cancel_right] at this
    refine t1.trans ?_
    have b1 : (Real.sqrt k)⁻¹ * L2B (sol n k (dG u)) ≤ Real.sqrt Cu * k⁻¹ * q := by
      calc _ ≤ 1 * (Real.sqrt Cu * k⁻¹ * L2n (dG u)) :=
            mul_le_mul hs1 h3 (L2B_nonneg _) zero_le_one
        _ ≤ 1 * (Real.sqrt Cu * k⁻¹ * q) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLG (by positivity)) zero_le_one
        _ = _ := one_mul _
    have b2 : k⁻¹ ^ 1 * L2n (dG u) ≤ k⁻¹ * q := by
      rw [pow_one]; exact mul_le_mul_of_nonneg_left hLG hki.le
    have b3 : C₂ * k⁻¹ * L2n (dG u) ≤ C₂ * k⁻¹ * q :=
      mul_le_mul_of_nonneg_left hLG (by positivity)
    have b4 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) hC₁
    linarith
  have hq1 : q ≤ (C₁ * (Real.sqrt Cu + 1) + C₂) / (2 * k ^ 2) := by
    rcases hq0.eq_or_lt with hz | hpos
    · rw [← hz]; positivity
    · have h8 : 2 * k * q ≤ (C₁ * (Real.sqrt Cu + 1) + C₂) * k⁻¹ := by
        refine le_of_mul_le_mul_right ?_ hpos
        calc 2 * k * q * q = 2 * k * q ^ 2 := by ring
          _ ≤ _ := h7
      have h9 := mul_le_mul_of_nonneg_left h8 hk0.le
      have e9 : k * ((C₁ * (Real.sqrt Cu + 1) + C₂) * k⁻¹) = C₁ * (Real.sqrt Cu + 1) + C₂ := by
        field_simp
      rw [e9] at h9
      rw [le_div_iff₀ (by positivity)]
      calc q * (2 * k ^ 2) = k * (2 * k * q) := by ring
        _ ≤ _ := h9
  have h10 := pow_le_pow_left₀ hq0 hq1 2
  calc _ ≤ ∫ x, thb x ^ 2 * ‖u x‖ ^ 2 := hBQ
    _ = q ^ 2 := hqq.symm
    _ ≤ ((C₁ * (Real.sqrt Cu + 1) + C₂) / (2 * k ^ 2)) ^ 2 := h10
    _ = _ := by field_simp; ring

end PaperVerify.IM3

#print axioms PaperVerify.IM3.beam_id
#print axioms PaperVerify.IM3.main_term
#print axioms PaperVerify.IM3.sharp_L2
