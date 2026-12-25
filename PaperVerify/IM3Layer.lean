import PaperVerify.IM3Res

/-!
# The near-field and far-field pairings as one quadratic form (used for lem:far)

The density of an incident field `w` (continuous in the unit ball) is `g = V(w + Φ_k*g)`, `V = k²(n²−1)`
(`Dens`). The quadratic form is `BB n w w' = ∫ w' g[w]`.
* `BB_symm`: symmetry (reciprocity);
* `BB_diff_bound`: `|BB n₁ w w' − BB n₂ w w'| ≤ K k⁸ sup|w| sup|w'| ‖n₁−n₂‖_{L²(Ω)}`;
* **`gen_pair`**: the pairing with the kernel `P(ξ,η) = c·BB(K₁(η,·), K₂(ξ,·))` equals
  `c·BB(∫K₁(η,·)φ(η), ∫K₂(ξ,·)ψ̄(ξ))`. The near field and the far field are special cases.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Complex Function
open PaperVerify.PDE PaperVerify.IM8

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The conditions on the medium used in lem:far -/
structure Cls (r₀ μ M : ℝ) (n : E3 → ℝ) : Prop where
  med : Med r₀ μ n
  bd : ∀ x, |n x| ≤ M

lemma mul_cont {r₀ : ℝ} (hr : r₀ < 1) {a w : E3 → ℂ} (ha : Continuous a)
    (ha0 : ∀ x, r₀ ≤ ‖x‖ → a x = 0) (hw : ContinuousOn w (ball 0 1)) :
    Continuous fun x => w x * a x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_or_ge ‖x‖ 1 with hx | hx
  · exact (hw.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))).mul ha.continuousAt
  · have : (fun x => w x * a x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show r₀ < ‖x‖ by linarith)] with y hy
      rw [ha0 y (le_of_lt hy), mul_zero]
    exact continuousAt_const.congr this.symm

lemma mul_int {r₀ : ℝ} (hr : r₀ < 1) {a w : E3 → ℂ} (ha : Continuous a)
    (ha0 : ∀ x, r₀ ≤ ‖x‖ → a x = 0) (hw : ContinuousOn w (ball 0 1)) :
    Integrable fun x => w x * a x :=
  (mul_cont hr ha ha0 hw).integrable_of_hasCompactSupport
    (hcs_of_zero (ρ := r₀) fun x hx => by rw [ha0 x hx, mul_zero])

/-- The density of the incident field `w` -/
structure Dens (r₀ : ℝ) (n : E3 → ℝ) (k : ℝ) (w g : E3 → ℂ) : Prop where
  cont : Continuous g
  zero : ∀ x, r₀ ≤ ‖x‖ → g x = 0
  eq : ∀ x, g x = pot n k x * (w x + conv k g x)

section

variable {r₀ μ M : ℝ}

lemma pot_le {n : E3 → ℝ} (h : Cls r₀ μ M n) (k : ℝ) (x : E3) :
    ‖pot n k x‖ ≤ k ^ 2 * (M ^ 2 + 1) := by
  rw [pot, norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg k)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
  have h1 : n x ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (n x)]; exact pow_le_pow_left₀ (abs_nonneg _) (h.bd x) 2
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (n x), sq_nonneg M]

/-- Existence of the density and bounds -/
theorem exists_dens (hμ : 0 < μ) (hr : r₀ < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, Cls r₀ μ M n →
    ∀ k : ℝ, 1 ≤ k → ∀ w : E3 → ℂ, ContinuousOn w (ball 0 1) → ∀ A : ℝ, 0 ≤ A →
      (∀ x, ‖x‖ < r₀ → ‖w x‖ ≤ A) →
      ∃ g, Dens r₀ n k w g ∧ ∀ x, ‖conv k g x‖ ≤ K * k ^ 3 * A := by
  obtain ⟨C, hC, H⟩ := lem_res_sq hμ (by positivity : 0 < M ^ 2 + 1)
  set N := M ^ 2 + 1 with hN
  have hN0 : 0 < N := by positivity
  set W := volume.real (ball (0 : E3) 1) with hW
  have hW0 : 0 ≤ W := measureReal_nonneg
  set Q := Jc 1 * (2 * N ^ 2 * W + 2 * N ^ 4 * C * W) with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (Jc_nonneg 1) (by positivity)
  refine ⟨Real.sqrt Q, Real.sqrt_nonneg _, fun n h k hk w hw A hA0 hA => ?_⟩
  have hVc := (h.med.pot_contDiff k).continuous
  have hV0 : ∀ x, r₀ ≤ ‖x‖ → pot n k x = 0 := fun x hx => h.med.pot_zero k hx
  set F : E3 → ℂ := fun x => w x * pot n k x with hF
  have hFc : Continuous F := mul_cont hr hVc hV0 hw
  have hF0 : ∀ x, r₀ ≤ ‖x‖ → F x = 0 := fun x hx => by simp [hF, hV0 x hx]
  have hFL : MemLp F 2 volume := hFc.memLp_of_hasCompactSupport (hcs_of_zero hF0)
  have hNm : ∀ x, n x ^ 2 ≤ N := fun x => by
    have : n x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (n x)]; exact pow_le_pow_left₀ (abs_nonneg _) (h.bd x) 2
    linarith
  obtain ⟨u, Du, hres, -, -, hb⟩ := H r₀ n hr h.med hNm k hk F hFL (fun x hx => hF0 x (by linarith))
  set g : E3 → ℂ := fun y => F y + pot n k y * u y with hg
  have hug : ∀ x, u x = conv k g x := hres.2
  have hgc : Continuous g := hFc.add (hVc.mul hres.1)
  have hg0 : ∀ x, r₀ ≤ ‖x‖ → g x = 0 := fun x hx => by simp [hg, hF0 x hx, hV0 x hx]
  refine ⟨g, ⟨hgc, hg0, fun x => ?_⟩, fun x => ?_⟩
  · rw [← hug]; simp only [hg, hF]; ring
  have hgL : MemLp g 2 volume := hgc.memLp_of_hasCompactSupport (hcs_of_zero hg0)
  have h1 := norm_conv_sq_le k hgL (ρ := 1) (fun y hy => hg0 y (by linarith)) x
  have hk0 : 0 < k := by linarith
  have hFb : ∀ x, ‖F x‖ ≤ k ^ 2 * N * A := fun x => by
    rcases lt_or_ge ‖x‖ r₀ with hx | hx
    · simp only [hF]; rw [norm_mul, mul_comm]
      exact mul_le_mul (pot_le h k x) (hA x hx) (norm_nonneg _) (by positivity)
    · rw [hF0 x hx, norm_zero]; positivity
  have ind : ∀ {f : E3 → ℝ}, (∀ x, 1 ≤ ‖x‖ → f x = 0) →
      ∫ x, f x = ∫ x in ball (0 : E3) 1, f x := fun hf =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf x (by simpa using hx)).symm
  have io : ∀ {f : E3 → ℝ}, Continuous f → ∀ r, IntegrableOn f (ball (0 : E3) r) := fun hf r =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have iF : ∫ x, ‖F x‖ ^ 2 ≤ (k ^ 2 * N * A) ^ 2 * W := by
    rw [ind fun x hx => by rw [hF0 x (by linarith)]; simp]
    calc ∫ x in ball (0 : E3) 1, ‖F x‖ ^ 2 ≤ ∫ _x in ball (0 : E3) 1, (k ^ 2 * N * A) ^ 2 :=
          setIntegral_mono (io (hFc.norm.pow 2) 1) (integrableOn_const measure_ball_lt_top.ne)
            fun x => pow_le_pow_left₀ (norm_nonneg _) (hFb x) 2
      _ = _ := by rw [setIntegral_const, smul_eq_mul, ← hW]; ring
  have hD0 : 0 ≤ ∫ x in ball (0 : E3) 2, ‖Du x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have iu : k ^ 2 * ∫ x in ball (0 : E3) 1, ‖u x‖ ^ 2 ≤ C * ((k ^ 2 * N * A) ^ 2 * W) := by
    have a1 : ∫ x in ball (0 : E3) 1, ‖u x‖ ^ 2 ≤ ∫ x in ball (0 : E3) 2, ‖u x‖ ^ 2 :=
      setIntegral_mono_set (io (hres.1.norm.pow 2) 2) (Eventually.of_forall fun x => sq_nonneg _)
        (Eventually.of_forall (ball_subset_ball (by norm_num) : ball (0 : E3) 1 ⊆ ball 0 2))
    have a2 := mul_le_mul_of_nonneg_left a1 (sq_nonneg k)
    have a3 := mul_le_mul_of_nonneg_left iF hC
    linarith
  have ig : ∫ x, ‖g x‖ ^ 2 ≤ 2 * ((k ^ 2 * N * A) ^ 2 * W) +
      2 * (k ^ 2 * N) ^ 2 * ∫ x in ball (0 : E3) 1, ‖u x‖ ^ 2 := by
    rw [ind fun x hx => by rw [hg0 x (by linarith)]; simp]
    have b1 : ∫ x in ball (0 : E3) 1, ‖g x‖ ^ 2 ≤
        ∫ x in ball (0 : E3) 1, (2 * (k ^ 2 * N * A) ^ 2 + 2 * (k ^ 2 * N) ^ 2 * ‖u x‖ ^ 2) := by
      refine setIntegral_mono (io (hgc.norm.pow 2) 1)
        (io (continuous_const.add (continuous_const.mul (hres.1.norm.pow 2))) 1) fun x => ?_
      have c1 : ‖g x‖ ≤ k ^ 2 * N * A + k ^ 2 * N * ‖u x‖ :=
        (norm_add_le _ _).trans (add_le_add (hFb x) (by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (pot_le h k x) (norm_nonneg _)))
      have c2 := pow_le_pow_left₀ (norm_nonneg _) c1 2
      show ‖g x‖ ^ 2 ≤ 2 * (k ^ 2 * N * A) ^ 2 + 2 * (k ^ 2 * N) ^ 2 * ‖u x‖ ^ 2
      nlinarith [sq_nonneg (k ^ 2 * N * A - k ^ 2 * N * ‖u x‖)]
    refine b1.trans (le_of_eq ?_)
    have j1 : IntegrableOn (fun _ : E3 => 2 * (k ^ 2 * N * A) ^ 2) (ball (0 : E3) 1) :=
      integrableOn_const measure_ball_lt_top.ne
    have j2 : IntegrableOn (fun x => 2 * (k ^ 2 * N) ^ 2 * ‖u x‖ ^ 2) (ball (0 : E3) 1) :=
      io (continuous_const.mul (hres.1.norm.pow 2)) 1
    rw [integral_add j1 j2, setIntegral_const, integral_const_mul, smul_eq_mul, ← hW]
    ring
  have fin : ‖conv k g x‖ ^ 2 ≤ Q * (k ^ 3 * A) ^ 2 := by
    refine h1.trans ?_
    rw [hQ, mul_assoc (Jc 1)]
    refine mul_le_mul_of_nonneg_left (ig.trans ?_) (Jc_nonneg 1)
    have hk1 : k ^ 4 ≤ k ^ 6 := pow_le_pow_right₀ hk (by norm_num)
    have d1 : 2 * (k ^ 2 * N) ^ 2 * ∫ x in ball (0 : E3) 1, ‖u x‖ ^ 2 =
        2 * k ^ 2 * N ^ 2 * (k ^ 2 * ∫ x in ball (0 : E3) 1, ‖u x‖ ^ 2) := by ring
    have d2 := mul_le_mul_of_nonneg_left iu (by positivity : 0 ≤ 2 * k ^ 2 * N ^ 2)
    have d3 : 2 * ((k ^ 2 * N * A) ^ 2 * W) ≤ 2 * N ^ 2 * W * A ^ 2 * k ^ 6 := by
      have : 2 * ((k ^ 2 * N * A) ^ 2 * W) = 2 * N ^ 2 * W * A ^ 2 * k ^ 4 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hk1 (by positivity)
    rw [d1]
    calc _ ≤ 2 * N ^ 2 * W * A ^ 2 * k ^ 6 + 2 * k ^ 2 * N ^ 2 * (C * ((k ^ 2 * N * A) ^ 2 * W)) :=
          add_le_add d3 d2
      _ = _ := by ring
  have := dist_le_of_sq hQ0 (by positivity) fin
  linarith

/-- Symmetry -/
theorem dens_symm (hr : r₀ < 1) {n : E3 → ℝ} {k : ℝ} {w w' g g' : E3 → ℂ}
    (hw : ContinuousOn w (ball 0 1)) (hw' : ContinuousOn w' (ball 0 1)) (h : Dens r₀ n k w g)
    (h' : Dens r₀ n k w' g') : ∫ x, w' x * g x = ∫ x, w x * g' x := by
  have s := hcs_of_zero h.zero
  have s' := hcs_of_zero h'.zero
  have c := (contDiff_one_conv k h.cont s).continuous
  have c' := (contDiff_one_conv k h'.cont s').continuous
  have hs := conv_symm k h.cont s h'.cont s'
  have i1 := mul_int hr h.cont h.zero hw'
  have i2 := mul_int hr h'.cont h'.zero hw
  have i3 : Integrable fun x => g x * conv k g' x :=
    (h.cont.mul c').integrable_of_hasCompactSupport s.mul_right
  have i4 : Integrable fun x => conv k g x * g' x :=
    (c.mul h'.cont).integrable_of_hasCompactSupport s'.mul_left
  have e : (∫ x, w' x * g x) + ∫ x, g x * conv k g' x =
      (∫ x, w x * g' x) + ∫ x, conv k g x * g' x := by
    rw [← integral_add i1 i3, ← integral_add i2 i4]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show w' x * g x + g x * conv k g' x = w x * g' x + conv k g x * g' x
    have e1 := h.eq x
    have e2 := h'.eq x
    linear_combination (w' x + conv k g' x) * e1 - (w x + conv k g x) * e2
  rw [hs] at e
  exact add_right_cancel e

/-- The difference of the quadratic forms of two media -/
theorem dens_diff (hr : r₀ < 1) {n₁ n₂ : E3 → ℝ} {k : ℝ} {w w' g₁ g₂ g₂' : E3 → ℂ}
    (hw : ContinuousOn w (ball 0 1)) (hw' : ContinuousOn w' (ball 0 1)) (h₁ : Dens r₀ n₁ k w g₁)
    (h₂ : Dens r₀ n₂ k w g₂) (h₂' : Dens r₀ n₂ k w' g₂') :
    (∫ x, w' x * g₁ x) - ∫ x, w' x * g₂ x =
      ∫ x, (pot n₁ k x - pot n₂ k x) * (w x + conv k g₁ x) * (w' x + conv k g₂' x) := by
  rw [dens_symm hr hw hw' h₂ h₂']
  have s := hcs_of_zero h₁.zero
  have s' := hcs_of_zero h₂'.zero
  have c := (contDiff_one_conv k h₁.cont s).continuous
  have c' := (contDiff_one_conv k h₂'.cont s').continuous
  have hs := conv_symm k h₁.cont s h₂'.cont s'
  have i1 := mul_int hr h₁.cont h₁.zero hw'
  have i2 := mul_int hr h₂'.cont h₂'.zero hw
  have i3 : Integrable fun x => g₁ x * conv k g₂' x :=
    (h₁.cont.mul c').integrable_of_hasCompactSupport s.mul_right
  have i4 : Integrable fun x => conv k g₁ x * g₂' x :=
    (c.mul h₂'.cont).integrable_of_hasCompactSupport s'.mul_left
  have e : ∫ x, (pot n₁ k x - pot n₂ k x) * (w x + conv k g₁ x) * (w' x + conv k g₂' x) =
      ((∫ x, w' x * g₁ x) + ∫ x, g₁ x * conv k g₂' x) -
        ((∫ x, w x * g₂' x) + ∫ x, conv k g₁ x * g₂' x) := by
    rw [← integral_add i1 i3, ← integral_add i2 i4]
    have j1 : Integrable fun x => w' x * g₁ x + g₁ x * conv k g₂' x := i1.add i3
    have j2 : Integrable fun x => w x * g₂' x + conv k g₁ x * g₂' x := i2.add i4
    rw [← integral_sub j1 j2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show _ = w' x * g₁ x + g₁ x * conv k g₂' x - (w x * g₂' x + conv k g₁ x * g₂' x)
    have e1 := h₁.eq x
    have e2 := h₂'.eq x
    linear_combination (-(w' x + conv k g₂' x)) * e1 + (w x + conv k g₁ x) * e2
  rw [e, hs]; ring

/-- The quadratic form -/
noncomputable def BB (r₀ : ℝ) (n : E3 → ℝ) (k : ℝ) (w w' : E3 → ℂ) : ℂ := by
  classical
  exact if h : ∃ g, Dens r₀ n k w g then ∫ x, w' x * h.choose x else 0

lemma BB_eq (hμ : 0 < μ) (hr : r₀ < 1) {n : E3 → ℝ} (hn : Cls r₀ μ M n) {k : ℝ} (hk : 1 ≤ k)
    {w w' g : E3 → ℂ} (hw : ContinuousOn w (ball 0 1)) (hw' : ContinuousOn w' (ball 0 1))
    (hb' : ∃ A, 0 ≤ A ∧ ∀ x, ‖x‖ < r₀ → ‖w' x‖ ≤ A)
    (h : Dens r₀ n k w g) : BB r₀ n k w w' = ∫ x, w' x * g x := by
  have hex : ∃ g, Dens r₀ n k w g := ⟨g, h⟩
  obtain ⟨A, hA0, hA⟩ := hb'
  obtain ⟨K, -, HK⟩ := exists_dens (M := M) hμ hr
  obtain ⟨g', hg', -⟩ := HK n hn k hk w' hw' A hA0 hA
  rw [BB, dif_pos hex, dens_symm hr hw hw' hex.choose_spec hg', dens_symm hr hw hw' h hg']

/-- Continuous in the unit ball and bounded on `B_{r₀}` -/
def Inc (r₀ : ℝ) (w : E3 → ℂ) : Prop :=
  ContinuousOn w (ball 0 1) ∧ ∃ A, 0 ≤ A ∧ ∀ x, ‖x‖ < r₀ → ‖w x‖ ≤ A

lemma Inc.add {w v : E3 → ℂ} (hw : Inc r₀ w) (hv : Inc r₀ v) : Inc r₀ fun x => w x + v x := by
  obtain ⟨c1, A, hA0, hA⟩ := hw
  obtain ⟨c2, B, hB0, hB⟩ := hv
  exact ⟨c1.add c2, A + B, add_nonneg hA0 hB0, fun x hx =>
    (norm_add_le _ _).trans (add_le_add (hA x hx) (hB x hx))⟩

lemma Inc.exists_dens (hμ : 0 < μ) (hr : r₀ < 1) {n : E3 → ℝ} (hn : Cls r₀ μ M n) {k : ℝ}
    (hk : 1 ≤ k) {w : E3 → ℂ} (hw : Inc r₀ w) : ∃ g, Dens r₀ n k w g := by
  obtain ⟨c, A, hA0, hA⟩ := hw
  obtain ⟨K, -, HK⟩ := IM3.exists_dens (M := M) hμ hr
  obtain ⟨g, hg, -⟩ := HK n hn k hk w c A hA0 hA
  exact ⟨g, hg⟩

theorem BB_symm (hμ : 0 < μ) (hr : r₀ < 1) {n : E3 → ℝ} (hn : Cls r₀ μ M n) {k : ℝ} (hk : 1 ≤ k)
    {w w' : E3 → ℂ} (hw : Inc r₀ w) (hw' : Inc r₀ w') : BB r₀ n k w w' = BB r₀ n k w' w := by
  obtain ⟨g, hg⟩ := hw.exists_dens hμ hr hn hk
  obtain ⟨g', hg'⟩ := hw'.exists_dens hμ hr hn hk
  rw [BB_eq hμ hr hn hk hw.1 hw'.1 hw'.2 hg, BB_eq hμ hr hn hk hw'.1 hw.1 hw.2 hg',
    dens_symm hr hw.1 hw'.1 hg hg']

theorem BB_add_right (hμ : 0 < μ) (hr : r₀ < 1) {n : E3 → ℝ} (hn : Cls r₀ μ M n) {k : ℝ}
    (hk : 1 ≤ k) {w v v' : E3 → ℂ} (hw : Inc r₀ w) (hv : Inc r₀ v) (hv' : Inc r₀ v') :
    BB r₀ n k w (fun x => v x + v' x) = BB r₀ n k w v + BB r₀ n k w v' := by
  obtain ⟨g, hg⟩ := hw.exists_dens hμ hr hn hk
  rw [BB_eq hμ hr hn hk hw.1 (hv.add hv').1 (hv.add hv').2 hg,
    BB_eq hμ hr hn hk hw.1 hv.1 hv.2 hg, BB_eq hμ hr hn hk hw.1 hv'.1 hv'.2 hg,
    ← integral_add (mul_int hr hg.cont hg.zero hv.1) (mul_int hr hg.cont hg.zero hv'.1)]
  simp_rw [add_mul]

theorem BB_add_left (hμ : 0 < μ) (hr : r₀ < 1) {n : E3 → ℝ} (hn : Cls r₀ μ M n) {k : ℝ}
    (hk : 1 ≤ k) {w v v' : E3 → ℂ} (hw : Inc r₀ w) (hv : Inc r₀ v) (hv' : Inc r₀ v') :
    BB r₀ n k (fun x => v x + v' x) w = BB r₀ n k v w + BB r₀ n k v' w := by
  rw [BB_symm hμ hr hn hk (hv.add hv') hw, BB_add_right hμ hr hn hk hw hv hv',
    BB_symm hμ hr hn hk hw hv, BB_symm hμ hr hn hk hw hv']

/-- The quadratic form depends only on the values of `w` inside `B_{r₀}` (right variable) -/
theorem BB_congr_right (hμ : 0 < μ) (hr : r₀ < 1) {n : E3 → ℝ} (hn : Cls r₀ μ M n) {k : ℝ}
    (hk : 1 ≤ k) {w v v' : E3 → ℂ} (hw : Inc r₀ w) (hv : Inc r₀ v) (hv' : Inc r₀ v')
    (e : ∀ x, ‖x‖ < r₀ → v x = v' x) : BB r₀ n k w v = BB r₀ n k w v' := by
  obtain ⟨g, hg⟩ := hw.exists_dens hμ hr hn hk
  rw [BB_eq hμ hr hn hk hw.1 hv.1 hv.2 hg, BB_eq hμ hr hn hk hw.1 hv'.1 hv'.2 hg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show v x * g x = v' x * g x
  rcases lt_or_ge ‖x‖ r₀ with hx | hx
  · rw [e x hx]
  · rw [hg.zero x hx, mul_zero, mul_zero]

/-- **Bound for the difference** -/
theorem BB_diff_bound (hμ : 0 < μ) (hr : r₀ < 1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n₁ n₂, Cls r₀ μ M n₁ →
    Cls r₀ μ M n₂ → ∀ k : ℝ, 1 ≤ k → ∀ w w' : E3 → ℂ, ContinuousOn w (ball 0 1) →
      ContinuousOn w' (ball 0 1) → ∀ A A' : ℝ, 0 ≤ A → 0 ≤ A' →
      (∀ x, ‖x‖ < r₀ → ‖w x‖ ≤ A) → (∀ x, ‖x‖ < r₀ → ‖w' x‖ ≤ A') →
      ‖BB r₀ n₁ k w w' - BB r₀ n₂ k w w'‖ ≤ K * k ^ 8 * A * A' * L2Omega (n₁ - n₂) := by
  obtain ⟨K, hK0, HK⟩ := exists_dens (M := M) hμ hr
  set W := volume.real (ball (0 : E3) 1) with hW
  have hW0 : 0 ≤ W := measureReal_nonneg
  refine ⟨2 * |M| * (1 + K) ^ 2 * Real.sqrt W, by positivity,
    fun n₁ n₂ h₁ h₂ k hk w w' hw hw' A A' hA0 hA0' hA hA' => ?_⟩
  obtain ⟨g₁, d₁, b₁⟩ := HK n₁ h₁ k hk w hw A hA0 hA
  obtain ⟨g₂, d₂, -⟩ := HK n₂ h₂ k hk w hw A hA0 hA
  obtain ⟨g₂', d₂', b₂'⟩ := HK n₂ h₂ k hk w' hw' A' hA0' hA'
  rw [BB_eq hμ hr h₁ hk hw hw' ⟨A', hA0', hA'⟩ d₁, BB_eq hμ hr h₂ hk hw hw' ⟨A', hA0', hA'⟩ d₂,
    dens_diff hr hw hw' d₁ d₂ d₂']
  have hk3 : 1 ≤ k ^ 3 := one_le_pow₀ hk
  have s1 : ∀ x, ‖x‖ < r₀ → ‖w x + conv k g₁ x‖ ≤ (1 + K) * k ^ 3 * A := fun x hx => by
    have := (norm_add_le (w x) (conv k g₁ x)).trans (add_le_add (hA x hx) (b₁ x))
    nlinarith
  have s2 : ∀ x, ‖x‖ < r₀ → ‖w' x + conv k g₂' x‖ ≤ (1 + K) * k ^ 3 * A' := fun x hx => by
    have := (norm_add_le (w' x) (conv k g₂' x)).trans (add_le_add (hA' x hx) (b₂' x))
    nlinarith
  set f : E3 → ℝ := n₁ - n₂ with hf
  have hfc : Continuous f := h₁.med.smooth.continuous.sub h₂.med.smooth.continuous
  have hf0 : ∀ x, r₀ ≤ ‖x‖ → f x = 0 := fun x hx => by
    simp [hf, h₁.med.one x hx, h₂.med.one x hx]
  set P := k ^ 2 * (2 * |M|) * ((1 + K) * k ^ 3 * A) * ((1 + K) * k ^ 3 * A') with hP
  have hP0 : 0 ≤ P := by positivity
  have pt : ∀ x, ‖(pot n₁ k x - pot n₂ k x) * (w x + conv k g₁ x) * (w' x + conv k g₂' x)‖ ≤
      P * ((ball (0 : E3) 1).indicator (fun _ => (1 : ℝ)) x * |f x|) := fun x => by
    rcases lt_or_ge ‖x‖ r₀ with hx | hx
    · have hx1 : x ∈ ball (0 : E3) 1 := mem_ball_zero_iff.2 (by linarith)
      rw [indicator_of_mem hx1, one_mul, norm_mul, norm_mul]
      have e : pot n₁ k x - pot n₂ k x = ((k ^ 2 * ((n₁ x + n₂ x) * f x) : ℝ) : ℂ) := by
        simp only [pot, hf, Pi.sub_apply]; push_cast; ring
      have p1 : ‖pot n₁ k x - pot n₂ k x‖ ≤ k ^ 2 * (2 * |M|) * |f x| := by
        rw [e, norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k), mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) (sq_nonneg k)
        have q1 := (h₁.bd x).trans (le_abs_self M)
        have q2 := (h₂.bd x).trans (le_abs_self M)
        exact (abs_add_le _ _).trans (by linarith)
      calc _ ≤ k ^ 2 * (2 * |M|) * |f x| * ((1 + K) * k ^ 3 * A) * ((1 + K) * k ^ 3 * A') :=
            mul_le_mul (mul_le_mul p1 (s1 x hx) (norm_nonneg _) (by positivity)) (s2 x hx)
              (norm_nonneg _) (by positivity)
        _ = _ := by rw [hP]; ring
    · have e : pot n₁ k x - pot n₂ k x = 0 := by
        rw [h₁.med.pot_zero k hx, h₂.med.pot_zero k hx, sub_zero]
      rw [e, zero_mul, zero_mul, norm_zero, hf0 x hx]; simp
  have hfcs : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : E3) r₀)
    fun x hx => hf0 x (by
      have : r₀ < ‖x‖ := by simpa using hx
      exact this.le)
  have hf2s : HasCompactSupport fun x => f x ^ 2 :=
    hfcs.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have hf2c : Continuous fun x => f x ^ 2 := hfc.pow 2
  have if2 : Integrable fun x => f x ^ 2 := hf2c.integrable_of_hasCompactSupport hf2s
  have i1 : Integrable fun x : E3 => (ball (0 : E3) 1).indicator (fun _ => (1 : ℝ)) x ^ 2 := by
    have := integrable_ind 1
    refine this.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ ball (0 : E3) 1 <;> simp [hx, indicator]
  have hi : Integrable fun x : E3 => (ball (0 : E3) 1).indicator (fun _ => (1 : ℝ)) x * |f x| := by
    refine (hfc.abs.integrable_of_hasCompactSupport hfcs.norm).congr
      (Eventually.of_forall fun x => ?_)
    show |f x| = (ball (0 : E3) 1).indicator (fun _ => (1 : ℝ)) x * |f x|
    by_cases hx : x ∈ ball (0 : E3) 1
    · rw [indicator_of_mem hx, one_mul]
    · have : 1 ≤ ‖x‖ := by simpa using hx
      have h0 := hf0 x (by linarith)
      simp [h0]
  have cs := norm_integral_sq_le (μ := (volume : Measure E3))
    (F := fun x => (ball (0 : E3) 1).indicator (fun _ => (1 : ℝ)) x * |f x|)
    (f := fun x => (ball (0 : E3) 1).indicator (fun _ => (1 : ℝ)) x) (g := fun x => |f x|)
    (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _)) i1
    (by simpa using if2)
  have e1 : ∫ x : E3, (ball (0 : E3) 1).indicator (fun _ => (1 : ℝ)) x ^ 2 = W := by
    rw [hW, ← integral_indicator_one measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ ball (0 : E3) 1 <;> simp [hx, indicator]
  have e2 : ∫ x, |f x| ^ 2 = L2Omega f ^ 2 := by
    rw [L2Omega, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simp_rw [sq_abs]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    have : 1 ≤ ‖x‖ := by simpa using hx
    rw [hf0 x (by linarith)]; simp
  rw [e1, e2] at cs
  have cs' := dist_le_of_sq hW0 (show 0 ≤ L2Omega f from Real.sqrt_nonneg _) cs
  refine (norm_integral_le_of_norm_le (hi.const_mul P) (Eventually.of_forall pt)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans cs') hP0).trans (le_of_eq ?_)
  rw [hP]; ring

end

end PaperVerify.IM3
