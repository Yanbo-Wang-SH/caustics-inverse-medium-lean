import PaperVerify.IM3Geo

/-!
# An exact identity for truncated wave packets

`χ_σ(x) = ch(x − x(σ))` (equal to 1 for `|y| ≤ 1/4` and to 0 for `|y| ≥ 1/2`), `bm σ = χ_σ ψ_σ`.
* `gp_grad_norm`: `‖∇ψ‖ ≤ k(|p| + ‖M‖|y|)|ψ|`;
* `bm_pde`: `(Δ + k²n²)(χψ) + 2ik ∂_σ(χψ) = χ·k²·rem·ψ + commutator`;
* `green_cc`: Green's identity for complex-valued functions;
* `beam_exact`: for `u = sol n k G`,
  `2ik(∫u χ_Tψ_T − ∫u χ₀ψ₀) = ∫₀^T Rs(σ)dσ + ∫₀^T∫ G χ_σψ_σ`, where `Rs σ = ∫ u·rr σ` for `σ ∈ [0,T]`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## Continuity of sections (avoids higher-order unification for compositions) -/

lemma cont_sl {F : Type*} [TopologicalSpace F] {f : ℝ × E3 → F} (hf : Continuous f) (x : E3) :
    Continuous fun σ : ℝ => f (σ, x) := hf.comp (continuous_id.prodMk continuous_const)

lemma cont_sr {F : Type*} [TopologicalSpace F] {f : ℝ × E3 → F} (hf : Continuous f) (σ : ℝ) :
    Continuous fun x : E3 => f (σ, x) := hf.comp (continuous_const.prodMk continuous_id)

lemma cont_sw {F : Type*} [TopologicalSpace F] {f : ℝ × E3 → F} (hf : Continuous f) :
    Continuous fun q : E3 × ℝ => f (q.2, q.1) := hf.comp continuous_swap

lemma lap_zero_c {φ : E3 → ℂ} {x : E3} (hx : x ∉ tsupport φ) : Δ φ x = 0 := by
  have h : φ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  rw [(laplacian_congr_nhds h).eq_of_nhds, laplacian_const]; rfl

lemma lap_hcs {φ : E3 → ℂ} (h : HasCompactSupport φ) : HasCompactSupport (Δ φ) :=
  HasCompactSupport.intro h.isCompact fun _ hy => lap_zero_c hy

/-! ## The cutoff -/

/-- The cutoff: 1 for `|y| ≤ 1/4`, 0 for `|y| ≥ 1/2` -/
noncomputable def ch (y : E3) : ℝ := eta ((1 / 2 : ℝ) • y)

lemma ch_smooth : ContDiff ℝ ∞ ch := by
  have h : ContDiff ℝ ∞ (eta : E3 → ℝ) := eta.contDiff
  have h2 : ContDiff ℝ ∞ fun y : E3 => (1 / 2 : ℝ) • y := contDiff_id.const_smul (1 / 2 : ℝ)
  exact h.comp h2

lemma ch_one {y : E3} (hy : ‖y‖ ≤ 1 / 4) : ch y = 1 := by
  refine eta.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
  show _ ≤ (1 / 8 : ℝ)
  linarith

lemma ch_zero {y : E3} (hy : 1 / 2 ≤ ‖y‖) : ch y = 0 := by
  refine eta.zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
  show (1 / 4 : ℝ) ≤ _
  linarith

lemma ch_range (y : E3) : 0 ≤ ch y ∧ ch y ≤ 1 := ⟨eta.nonneg, eta.le_one⟩

attribute [irreducible] ch

lemma ch_hcs : HasCompactSupport ch :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) (1 / 2)) fun y hy => ch_zero (by
    have : 1 / 2 < ‖y‖ := by simpa using hy
    exact this.le)

lemma ch_fd_zero {y : E3} (hy : 1 / 2 < ‖y‖) : fderiv ℝ ch y = 0 := by
  have : ch =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : E3 => (1 / 2 : ℝ))
      continuous_norm).mem_nhds hy] with v hv
    have hv' : 1 / 2 < ‖v‖ := hv
    exact ch_zero hv'.le
  rw [this.fderiv_eq]; simp

/-- The complex-valued cutoff centred at `x0` -/
noncomputable def chc (x0 x : E3) : ℂ := ((ch (x - x0) : ℝ) : ℂ)

lemma chF_smooth : ContDiff ℝ ∞ fun y : E3 => ((ch y : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp ch_smooth

lemma chc_smooth (x0 : E3) : ContDiff ℝ ∞ (chc x0) :=
  chF_smooth.comp (contDiff_id.sub contDiff_const)

lemma chc_fderiv (x0 x : E3) :
    fderiv ℝ (chc x0) x = fderiv ℝ (fun y : E3 => ((ch y : ℝ) : ℂ)) (x - x0) :=
  fderiv_comp_sub (f := fun y : E3 => ((ch y : ℝ) : ℂ)) x0

lemma chc_lap (x0 x : E3) : Δ (chc x0) x = Δ (fun y : E3 => ((ch y : ℝ) : ℂ)) (x - x0) := by
  rw [laplacian_eq_sum, laplacian_eq_sum]
  have e : fderiv ℝ (chc x0) = fun x => fderiv ℝ (fun y : E3 => ((ch y : ℝ) : ℂ)) (x - x0) :=
    funext fun x => chc_fderiv x0 x
  rw [e, fderiv_comp_sub (f := fderiv ℝ fun y : E3 => ((ch y : ℝ) : ℂ)) x0]

lemma chF_hcs : HasCompactSupport fun y : E3 => ((ch y : ℝ) : ℂ) :=
  ch_hcs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)

lemma ch_bd1 : ∃ B : ℝ, ∀ x : E3, ‖fderiv ℝ (fun y : E3 => ((ch y : ℝ) : ℂ)) x‖ ≤ B :=
  (chF_smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support (chF_hcs.fderiv (𝕜 := ℝ))

lemma ch_bd2 : ∃ B : ℝ, ∀ x : E3, ‖Δ (fun y : E3 => ((ch y : ℝ) : ℂ)) x‖ ≤ B :=
  (laplacian_continuous_c (contDiff_infty.1 chF_smooth 2)).bounded_above_of_compact_support
    (lap_hcs chF_hcs)

lemma ch_bd3 : ∃ B : ℝ, ∀ x : E3, ‖fderiv ℝ ch x‖ ≤ B :=
  (ch_smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support (ch_hcs.fderiv (𝕜 := ℝ))

lemma ch_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x0 x : E3, ‖fderiv ℝ (chc x0) x‖ ≤ B ∧ ‖Δ (chc x0) x‖ ≤ B ∧
    ‖fderiv ℝ ch x‖ ≤ B := by
  obtain ⟨B1, h1⟩ := ch_bd1
  obtain ⟨B2, h2⟩ := ch_bd2
  obtain ⟨B3, h3⟩ := ch_bd3
  refine ⟨|B1| + |B2| + |B3|, by positivity, fun x0 x => ⟨?_, ?_, ?_⟩⟩
  · rw [chc_fderiv]
    exact (h1 _).trans (by linarith [le_abs_self B1, abs_nonneg B2, abs_nonneg B3])
  · rw [chc_lap]
    exact (h2 _).trans (by linarith [le_abs_self B2, abs_nonneg B1, abs_nonneg B3])
  · exact (h3 _).trans (by linarith [le_abs_self B3, abs_nonneg B1, abs_nonneg B2])

/-- The cutoff is constant on the inner and outer regions -/
lemma chc_flat {x0 x : E3} (h : ‖x - x0‖ < 1 / 4 ∨ 1 / 2 < ‖x - x0‖) :
    fderiv ℝ (chc x0) x = 0 ∧ Δ (chc x0) x = 0 := by
  have hcn : Continuous fun x : E3 => ‖x - x0‖ := by fun_prop
  have key : ∃ c : ℂ, chc x0 =ᶠ[𝓝 x] fun _ => c := by
    rcases h with h | h
    · refine ⟨1, ?_⟩
      filter_upwards [(isOpen_lt hcn (continuous_const : Continuous fun _ : E3 => (1 / 4 : ℝ))).mem_nhds
        h] with y hy
      have hy' : ‖y - x0‖ < 1 / 4 := hy
      simp [chc, ch_one hy'.le]
    · refine ⟨0, ?_⟩
      filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : E3 => (1 / 2 : ℝ))
        hcn).mem_nhds h] with y hy
      have hy' : 1 / 2 < ‖y - x0‖ := hy
      simp [chc, ch_zero hy'.le]
  obtain ⟨c, hc⟩ := key
  have h1 : fderiv ℝ (chc x0) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hc.eventuallyEq_nhds] with y hy
    rw [hy.fderiv_eq]; simp
  refine ⟨h1.eq_of_nhds, ?_⟩
  rw [laplacian_eq_sum]
  have h2 : fderiv ℝ (fderiv ℝ (chc x0)) x = 0 := by rw [h1.fderiv_eq]; simp
  simp [h2]

/-! ## The gradient of the wave packet -/

/-- The bilinear form `vᵀMy` -/
noncomputable def bf (M : Mt) (v y : E3) : ℂ := ∑ i, ∑ j, (v i : ℂ) * M i j * (y j : ℂ)

lemma bf_norm (M : Mt) (v y : E3) : ‖bf M v y‖ ≤ ‖M‖ * ‖v‖ * ‖y‖ := by
  have e : bf M v y = inner ℂ (cv v) (Matrix.toEuclideanCLM (𝕜 := ℂ) M (cv y)) := by
    unfold cv
    rw [Matrix.toEuclideanCLM_toLp, PiLp.inner_apply, bf]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, RCLike.inner_apply, Complex.conj_ofReal, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm (cv y)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h
  calc _ ≤ ‖cv v‖ * (‖M‖ * ‖cv y‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by rw [cv_norm, cv_norm]; ring

lemma dot_c (p v : E3) : (∑ i, (p i : ℂ) * (v i : ℂ)) = ((⟪p, v⟫ : ℝ) : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by ring

lemma ph_dir (S : ℝ) (p : E3) (M : Mt) (y v : E3) :
    HasDerivAt (fun t : ℝ => ph S p M (y + t • v))
      ((∑ i, (p i : ℂ) * (v i : ℂ)) + (bf M v y + bf M y v) / 2) 0 := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (0 : ℝ) := Complex.ofRealCLM.hasDerivAt
  have hc : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => (((y + t • v) i : ℝ) : ℂ)) (v i : ℂ) 0 := fun i => by
    have h1 : HasDerivAt (fun t : ℝ => (y i : ℂ) + (t : ℂ) * (v i : ℂ)) (v i : ℂ) 0 := by
      simpa using (ht.mul_const (v i : ℂ)).const_add (y i : ℂ)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp
  have h2 := ((hasDerivAt_const (0 : ℝ) (S : ℂ)).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_const (0 : ℝ) (p i : ℂ)).mul (hc i))).add
    ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hc i).mul_const (M i j)).mul (hc j)).div_const 2)
  unfold ph qf
  refine h2.congr_deriv ?_
  simp only [bf, Fin.sum_univ_three, zero_smul, add_zero, zero_mul, zero_add]
  ring

lemma gp_fderiv (k : ℝ) (A : ℂ) (S : ℝ) (x0 p : E3) (M : Mt) (x v : E3) :
    fderiv ℝ (gp k A S x0 p M) x v = gp k A S x0 p M x * (Complex.I * k *
      ((∑ i, (p i : ℂ) * (v i : ℂ)) + (bf M v (x - x0) + bf M (x - x0) v) / 2)) := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 := ((gp_smooth k A S x0 p M).differentiable (by simp)
    (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun t : ℝ => gp k A S x0 p M (x + t • v)) (gp k A S x0 p M x * (Complex.I * k *
      ((∑ i, (p i : ℂ) * (v i : ℂ)) + (bf M v (x - x0) + bf M (x - x0) v) / 2))) 0 := by
    have e : ∀ t : ℝ, gp k A S x0 p M (x + t • v) =
        A * Complex.exp (Complex.I * k * ph S p M ((x - x0) + t • v)) := fun t => by
      have e1 : x + t • v - x0 = x - x0 + t • v := by abel
      rw [gp, e1]
    simp_rw [e]
    have h3 := (((ph_dir S p M (x - x0) v).const_mul (Complex.I * k)).cexp).const_mul A
    refine h3.congr_deriv ?_
    simp only [gp, zero_smul, add_zero]
    ring
  rw [zero_smul, add_zero] at h1
  exact h1.unique h2

/-- `‖∇ψ‖ ≤ k(|p| + ‖M‖|y|)|ψ|` -/
lemma gp_grad_norm {k : ℝ} (hk : 0 ≤ k) (A : ℂ) (S : ℝ) (x0 p : E3) (M : Mt) (x : E3) :
    ‖fderiv ℝ (gp k A S x0 p M) x‖ ≤ k * (‖p‖ + ‖M‖ * ‖x - x0‖) * ‖gp k A S x0 p M x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [gp_fderiv, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hk]
  have h1 : ‖(∑ i, (p i : ℂ) * (v i : ℂ)) + (bf M v (x - x0) + bf M (x - x0) v) / 2‖ ≤
      (‖p‖ + ‖M‖ * ‖x - x0‖) * ‖v‖ := by
    rw [dot_c]
    have a1 : ‖((⟪p, v⟫ : ℝ) : ℂ)‖ ≤ ‖p‖ * ‖v‖ := by
      rw [Complex.norm_real]; exact norm_inner_le_norm p v
    have a2 := bf_norm M v (x - x0)
    have a3 := bf_norm M (x - x0) v
    have a5 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have a4 : ‖(bf M v (x - x0) + bf M (x - x0) v) / 2‖ ≤ ‖M‖ * ‖x - x0‖ * ‖v‖ := by
      rw [norm_div, a5, div_le_iff₀ (by norm_num)]
      linarith [norm_add_le (bf M v (x - x0)) (bf M (x - x0) v)]
    calc _ ≤ ‖((⟪p, v⟫ : ℝ) : ℂ)‖ + ‖(bf M v (x - x0) + bf M (x - x0) v) / 2‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  calc _ ≤ ‖gp k A S x0 p M x‖ * (k * ((‖p‖ + ‖M‖ * ‖x - x0‖) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hk) (norm_nonneg _)
    _ = _ := by ring

/-! ## The truncated wave packet and its equation -/

lemma wps_smooth (k : ℝ) (z : ℝ → E3 × E3) (X Y : ℝ → Mt) (σ : ℝ) : ContDiff ℝ ∞ (wps k z X Y σ) :=
  gp_smooth _ _ _ _ _ _

/-- The truncated wave packet `χ_σψ_σ` -/
noncomputable def bm (k : ℝ) (z : ℝ → E3 × E3) (X Y : ℝ → Mt) (σ : ℝ) (x : E3) : ℂ :=
  chc (z σ).1 x * wps k z X Y σ x

/-- `∂_σψ_σ` -/
noncomputable def dwp (n : E3 → ℝ) (k : ℝ) (z : ℝ → E3 × E3) (W X Y : ℝ → Mt) (σ : ℝ) (x : E3) : ℂ :=
  wps k z X Y σ x * (-(1 / 2) * (Mm X Y σ).trace + Complex.I * k *
      (((‖(z σ).2‖ ^ 2 : ℝ) : ℂ) + ∑ i, (((GF n (z σ).1 i : ℝ) : ℂ) * (((x - (z σ).1) i : ℝ) : ℂ) -
        (((z σ).2 i : ℝ) : ℂ) ^ 2) +
      (qf (W σ - Mm X Y σ * Mm X Y σ) (x - (z σ).1) -
        2 * ∑ i, ∑ j, (((z σ).2 i : ℝ) : ℂ) * Mm X Y σ i j * (((x - (z σ).1) j : ℝ) : ℂ)) / 2))

/-- `∂_σ(χ_σψ_σ)` -/
noncomputable def dbm (n : E3 → ℝ) (k : ℝ) (z : ℝ → E3 × E3) (W X Y : ℝ → Mt) (σ : ℝ) (x : E3) : ℂ :=
  ((fderiv ℝ ch (x - (z σ).1) (-(z σ).2) : ℝ) : ℂ) * wps k z X Y σ x +
    chc (z σ).1 x * dwp n k z W X Y σ x

/-- The commutator -/
noncomputable def cmm (k : ℝ) (z : ℝ → E3 × E3) (X Y : ℝ → Mt) (σ : ℝ) (x : E3) : ℂ :=
  2 * ∑ i, fderiv ℝ (chc (z σ).1) x (bas E3 i) * fderiv ℝ (wps k z X Y σ) x (bas E3 i) +
    Δ (chc (z σ).1) x * wps k z X Y σ x +
    2 * Complex.I * k * (((fderiv ℝ ch (x - (z σ).1) (-(z σ).2) : ℝ) : ℂ) * wps k z X Y σ x)

/-- The right-hand side of the equation of the truncated wave packet -/
noncomputable def rr (n : E3 → ℝ) (k : ℝ) (z : ℝ → E3 × E3) (W X Y : ℝ → Mt) (σ : ℝ) (x : E3) : ℂ :=
  chc (z σ).1 x * ((k : ℂ) ^ 2 * rem n z W σ x * wps k z X Y σ x) + cmm k z X Y σ x

section Along

variable {n : E3 → ℝ} {z : ℝ → E3 × E3} {W : ℝ → Mt} {w : ℝ} {X Y : ℝ → Mt}

lemma bm_zero {k σ : ℝ} {x : E3} (hx : 1 / 2 ≤ ‖x - (z σ).1‖) : bm k z X Y σ x = 0 := by
  simp [bm, chc, ch_zero hx]

lemma dbm_zero {k σ : ℝ} {x : E3} (hx : 1 / 2 < ‖x - (z σ).1‖) : dbm n k z W X Y σ x = 0 := by
  simp [dbm, chc, ch_zero hx.le, ch_fd_zero hx]

lemma bm_deriv (hz : IsTraj n z) (h : LinSys W w X Y) (k σ : ℝ) (x : E3) :
    HasDerivAt (fun σ => bm k z X Y σ x) (dbm n k z W X Y σ x) σ := by
  have h1 : HasDerivAt (fun σ => ch (x - (z σ).1)) (fderiv ℝ ch (x - (z σ).1) (-(z σ).2)) σ :=
    ((ch_smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt σ ((hz.d1 σ).const_sub x)
  exact h1.ofReal_comp.mul (wps_deriv hz h k σ x)

/-- **The equation of the truncated wave packet** -/
theorem bm_pde (hz : IsTraj n z) (h : LinSys W w X Y) (hn : ∀ σ, ‖(z σ).2‖ = n (z σ).1) (k σ : ℝ)
    (x : E3) : Δ (bm k z X Y σ) x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * bm k z X Y σ x +
      2 * Complex.I * k * dbm n k z W X Y σ x = rr n k z W X Y σ x := by
  have e : Δ (wps k z X Y σ) x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * wps k z X Y σ x +
      2 * Complex.I * k * dwp n k z W X Y σ x = (k : ℂ) ^ 2 * rem n z W σ x * wps k z X Y σ x :=
    wps_pde hz h hn k σ x (wps_deriv hz h k σ x)
  have hl : Δ (bm k z X Y σ) x = _ := laplacian_mul (f := chc (z σ).1) (g := wps k z X Y σ) (x := x)
    (Eventually.of_forall fun y => (contDiff_infty.1 (chc_smooth _) 2).contDiffAt)
    (Eventually.of_forall fun y => (contDiff_infty.1 (wps_smooth k z X Y σ) 2).contDiffAt)
  rw [hl]
  simp only [bm, dbm, cmm, rr]
  linear_combination chc (z σ).1 x * e

/-! ## Continuity in `(σ, x)` -/

lemma AA_cont (hz : IsTraj n z) (h : LinSys W w X Y) : Continuous (AA X Y) := by
  have hc : Continuous fun s => (Mm X Y s).trace := by
    have := Mm_cont hz h
    unfold Matrix.trace
    exact continuous_finsetSum _ fun i _ => (this.matrix_elem i i)
  unfold AA
  exact Complex.continuous_exp.comp (continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0))

lemma SS_cont (hz : IsTraj n z) : Continuous (SS z) := by
  have hc : Continuous fun s => ‖(z s).2‖ ^ 2 := (hz.cont.snd.norm).pow 2
  unfold SS
  exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0

lemma wps_cont (hz : IsTraj n z) (h : LinSys W w X Y) (k : ℝ) :
    Continuous fun q : ℝ × E3 => wps k z X Y q.1 q.2 := by
  have hzc : Continuous fun q : ℝ × E3 => z q.1 := hz.cont.comp continuous_fst
  have hy : ∀ i : Fin 3, Continuous fun q : ℝ × E3 => (((q.2 - (z q.1).1) i : ℝ) : ℂ) := fun i =>
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).continuous.comp
      (continuous_snd.sub hzc.fst))
  have hp : ∀ i : Fin 3, Continuous fun q : ℝ × E3 => (((z q.1).2 i : ℝ) : ℂ) := fun i =>
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).continuous.comp hzc.snd)
  have hM : ∀ i j : Fin 3, Continuous fun q : ℝ × E3 => Mm X Y q.1 i j := fun i j =>
    ((Mm_cont hz h).matrix_elem i j).comp continuous_fst
  have hA : Continuous fun q : ℝ × E3 => AA X Y q.1 := (AA_cont hz h).comp continuous_fst
  have hS : Continuous fun q : ℝ × E3 => ((SS z q.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((SS_cont hz).comp continuous_fst)
  unfold wps gp ph qf
  exact hA.mul (Complex.continuous_exp.comp (continuous_const.mul
    ((hS.add (continuous_finsetSum _ fun i _ => (hp i).mul (hy i))).add
      ((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((hy i).mul (hM i j)).mul (hy j)).div_const 2))))

lemma dwp_cont (hz : IsTraj n z) (h : LinSys W w X Y) (hW : Continuous W) (hG : Continuous (GF n))
    (k : ℝ) : Continuous fun q : ℝ × E3 => dwp n k z W X Y q.1 q.2 := by
  have hzc : Continuous fun q : ℝ × E3 => z q.1 := hz.cont.comp continuous_fst
  have hy : ∀ i : Fin 3, Continuous fun q : ℝ × E3 => (((q.2 - (z q.1).1) i : ℝ) : ℂ) := fun i =>
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).continuous.comp
      (continuous_snd.sub hzc.fst))
  have hp : ∀ i : Fin 3, Continuous fun q : ℝ × E3 => (((z q.1).2 i : ℝ) : ℂ) := fun i =>
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).continuous.comp hzc.snd)
  have hMc := Mm_cont hz h
  have hM : ∀ i j : Fin 3, Continuous fun q : ℝ × E3 => Mm X Y q.1 i j := fun i j =>
    (hMc.matrix_elem i j).comp continuous_fst
  have hg : ∀ i : Fin 3, Continuous fun q : ℝ × E3 => ((GF n (z q.1).1 i : ℝ) : ℂ) := fun i =>
    Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).continuous.comp
      (hG.comp hzc.fst))
  have hQ : ∀ i j : Fin 3, Continuous fun q : ℝ × E3 => (W q.1 - Mm X Y q.1 * Mm X Y q.1) i j :=
    fun i j => ((hW.sub (hMc.matrix_mul hMc)).matrix_elem i j).comp continuous_fst
  have htr : Continuous fun q : ℝ × E3 => (Mm X Y q.1).trace := by
    unfold Matrix.trace
    exact continuous_finsetSum _ fun i _ => (hM i i)
  have hn2 : Continuous fun q : ℝ × E3 => ((‖(z q.1).2‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((hzc.snd.norm).pow 2)
  unfold dwp qf
  exact (wps_cont hz h k).mul ((continuous_const.mul htr).add (continuous_const.mul
    ((hn2.add (continuous_finsetSum _ fun i _ => ((hg i).mul (hy i)).sub ((hp i).pow 2))).add
      (((continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((hy i).mul (hQ i j)).mul (hy j)).sub
        (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((hp i).mul (hM i j)).mul (hy j)))).div_const 2))))

lemma chc_cont (hz : IsTraj n z) : Continuous fun q : ℝ × E3 => chc (z q.1).1 q.2 :=
  Complex.continuous_ofReal.comp (ch_smooth.continuous.comp
    (continuous_snd.sub (hz.cont.comp continuous_fst).fst))

lemma bm_cont (hz : IsTraj n z) (h : LinSys W w X Y) (k : ℝ) :
    Continuous fun q : ℝ × E3 => bm k z X Y q.1 q.2 := (chc_cont hz).mul (wps_cont hz h k)

lemma dbm_cont (hz : IsTraj n z) (h : LinSys W w X Y) (hW : Continuous W) (hG : Continuous (GF n))
    (k : ℝ) : Continuous fun q : ℝ × E3 => dbm n k z W X Y q.1 q.2 := by
  have hzc : Continuous fun q : ℝ × E3 => z q.1 := hz.cont.comp continuous_fst
  have hd : Continuous fun q : ℝ × E3 => ((fderiv ℝ ch (q.2 - (z q.1).1) (-(z q.1).2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (((ch_smooth.continuous_fderiv (by simp)).comp
      (continuous_snd.sub hzc.fst)).clm_apply hzc.snd.neg)
  exact (hd.mul (wps_cont hz h k)).add ((chc_cont hz).mul (dwp_cont hz h hW hG k))

lemma bm_ftc (hz : IsTraj n z) (h : LinSys W w X Y) (hW : Continuous W) (hG : Continuous (GF n))
    (k : ℝ) (x : E3) (T : ℝ) :
    bm k z X Y T x - bm k z X Y 0 x = ∫ σ in (0:ℝ)..T, dbm n k z W X Y σ x := by
  have hc : Continuous fun σ => dbm n k z W X Y σ x := cont_sl (dbm_cont hz h hW hG k) x
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => bm_deriv hz h k σ x)
    (hc.intervalIntegrable _ _)).symm

/-! ## Green's identity for complex-valued functions -/

set_option maxHeartbeats 800000 in
lemma green_cc {φ : E3 → ℂ} (hφ : ContDiff ℝ 2 φ) (hφs : HasCompactSupport φ) {u : E3 → ℂ}
    (hu : ContDiff ℝ 2 u) : ∫ y, φ y * Δ u y = ∫ y, u y * Δ φ y := by
  have hre : ContDiff ℝ 2 fun y => (φ y).re := Complex.reCLM.contDiff.comp hφ
  have him : ContDiff ℝ 2 fun y => (φ y).im := Complex.imCLM.contDiff.comp hφ
  have sre : HasCompactSupport fun y => (φ y).re := hφs.comp_left (g := Complex.re) (by simp)
  have sim : HasCompactSupport fun y => (φ y).im := hφs.comp_left (g := Complex.im) (by simp)
  have g1 := green_c hre sre hu
  have g2 := green_c him sim hu
  have cu : Continuous (Δ u) := laplacian_continuous_c hu
  have cφ : Continuous (Δ φ) := laplacian_continuous_c hφ
  have sL : HasCompactSupport (Δ φ) := lap_hcs hφs
  have i1 : Integrable fun y => (((φ y).re : ℝ) : ℂ) * Δ u y :=
    ((Complex.continuous_ofReal.comp hre.continuous).mul cu).integrable_of_hasCompactSupport
      (sre.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_right
  have i2 : Integrable fun y => (((φ y).im : ℝ) : ℂ) * Δ u y :=
    ((Complex.continuous_ofReal.comp him.continuous).mul cu).integrable_of_hasCompactSupport
      (sim.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_right
  have j1 : Integrable fun y => u y * (((Δ φ y).re : ℝ) : ℂ) :=
    (hu.continuous.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp cφ))).integrable_of_hasCompactSupport
      ((sL.comp_left (g := Complex.re) (by simp)).comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_left
  have j2 : Integrable fun y => u y * (((Δ φ y).im : ℝ) : ℂ) :=
    (hu.continuous.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp cφ))).integrable_of_hasCompactSupport
      ((sL.comp_left (g := Complex.im) (by simp)).comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).mul_left
  have e1 : (fun y => φ y * Δ u y) = fun y => (((φ y).re : ℝ) : ℂ) * Δ u y +
      Complex.I * ((((φ y).im : ℝ) : ℂ) * Δ u y) := by
    funext y; linear_combination (-(Δ u y)) * Complex.re_add_im (φ y)
  have e2 : (fun y => u y * Δ φ y) = fun y => u y * (((Δ φ y).re : ℝ) : ℂ) +
      Complex.I * (u y * (((Δ φ y).im : ℝ) : ℂ)) := by
    funext y; linear_combination (-(u y)) * Complex.re_add_im (Δ φ y)
  have g1' : ∫ y, (((φ y).re : ℝ) : ℂ) * Δ u y = ∫ y, u y * (((Δ φ y).re : ℝ) : ℂ) := by
    rw [g1]; simp_rw [laplacian_re hφ]
  have g2' : ∫ y, (((φ y).im : ℝ) : ℂ) * Δ u y = ∫ y, u y * (((Δ φ y).im : ℝ) : ℂ) := by
    rw [g2]; simp_rw [laplacian_im hφ]
  rw [e1, e2, integral_add i1 (i2.const_mul _), integral_add j1 (j2.const_mul _), integral_const_mul,
    integral_const_mul, g1', g2']

end Along

/-! ## The exact identity -/

section Exact

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a b : E3} {w : ℝ} {X Y : ℝ → Mt}

/-- A ball containing the supports of all the cutoffs -/
noncomputable def Rk (𝒩 : CausticClass) : ℝ := 3 + 𝒩.M 0 * Tb 𝒩

noncomputable def Kb (𝒩 : CausticClass) : Set E3 := closedBall (0 : E3) (Rk 𝒩)

lemma Kb_compact (𝒩 : CausticClass) : IsCompact (Kb 𝒩) := isCompact_closedBall _ _

lemma far_K (h : St a b) (hn : 𝒩.mem n) {σ : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ Tb 𝒩) {x : E3}
    (hx : x ∉ Kb 𝒩) : 1 / 2 < ‖x - (traj n (a, b) σ).1‖ := by
  have h1 := h.x_bd hn h0 hσ
  have h2 : Rk 𝒩 < ‖x‖ := by simpa [Kb] using hx
  have h3 := norm_sub_norm_le x (traj n (a, b) σ).1
  unfold Rk at h2; linarith

set_option maxHeartbeats 800000 in
/-- One step at fixed `σ`: `∫ u·rr = 2ik∫u ∂_σ(χψ) − ∫ G χψ` -/
lemma step_sigma {r₀ μ : ℝ} (hμ : 0 < μ) {z : ℝ → E3 × E3} {W : ℝ → Mt} (hm : Med r₀ μ n) {k : ℝ}
    (hk : 1 ≤ k) (hz : IsTraj n z) (hL : LinSys W w X Y) (he : ∀ σ, ‖(z σ).2‖ = n (z σ).1)
    (hW : Continuous W) (hGF : Continuous (GF n)) {G : E3 → ℂ} (hG : Sr G) (σ : ℝ) :
    ∫ x, sol n k G x * rr n k z W X Y σ x =
      2 * Complex.I * k * (∫ x, sol n k G x * dbm n k z W X Y σ x) - ∫ x, G x * bm k z X Y σ x := by
  obtain ⟨hu, hpde, -⟩ := sol_spec hμ hm hk hG
  have hφ : ContDiff ℝ ∞ (bm k z X Y σ) := (chc_smooth _).mul (wps_smooth k z X Y σ)
  have hφ2 : ContDiff ℝ 2 (bm k z X Y σ) := contDiff_infty.1 hφ 2
  have hφs : HasCompactSupport (bm k z X Y σ) :=
    HasCompactSupport.intro (isCompact_closedBall (z σ).1 (1 / 2)) fun x hx => bm_zero (by
      have : 1 / 2 < ‖x - (z σ).1‖ := by simpa [dist_eq_norm] using hx
      exact this.le)
  have hds : HasCompactSupport (dbm n k z W X Y σ) :=
    HasCompactSupport.intro (isCompact_closedBall (z σ).1 (1 / 2)) fun x hx => dbm_zero (by
      simpa [dist_eq_norm] using hx)
  have hdc : Continuous fun x => dbm n k z W X Y σ x := cont_sr (dbm_cont hz hL hW hGF k) σ
  have hLs : HasCompactSupport (Δ (bm k z X Y σ)) := lap_hcs hφs
  have hLc : Continuous (Δ (bm k z X Y σ)) := laplacian_continuous_c hφ2
  have hnc : Continuous fun x => ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (hm.smooth.continuous.pow 2))
  have i1 : Integrable fun x => sol n k G x * dbm n k z W X Y σ x :=
    (hu.continuous.mul hdc).integrable_of_hasCompactSupport hds.mul_left
  have i2 : Integrable fun x => sol n k G x * Δ (bm k z X Y σ) x :=
    (hu.continuous.mul hLc).integrable_of_hasCompactSupport hLs.mul_left
  have hub : HasCompactSupport fun x => sol n k G x * bm k z X Y σ x := hφs.mul_left
  have i3 : Integrable fun x => ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * (sol n k G x * bm k z X Y σ x) :=
    (hnc.mul (hu.continuous.mul hφ.continuous)).integrable_of_hasCompactSupport hub.mul_left
  have i4 : Integrable fun x => G x * bm k z X Y σ x :=
    (hG.c1.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφs.mul_left
  have i4n : Integrable fun x => -(G x * bm k z X Y σ x) := i4.neg
  have i1c : Integrable fun x => 2 * Complex.I * k * (sol n k G x * dbm n k z W X Y σ x) :=
    i1.const_mul _
  have i23 : Integrable fun x => sol n k G x * Δ (bm k z X Y σ) x +
      ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * (sol n k G x * bm k z X Y σ x) := i2.add i3
  have e1 : (fun x => sol n k G x * rr n k z W X Y σ x) = fun x =>
      2 * Complex.I * k * (sol n k G x * dbm n k z W X Y σ x) + (sol n k G x * Δ (bm k z X Y σ) x +
        ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * (sol n k G x * bm k z X Y σ x)) := by
    funext x
    linear_combination (-(sol n k G x)) * bm_pde hz hL he k σ x
  have e2 : ∫ x, bm k z X Y σ x * Δ (sol n k G) x = ∫ x, sol n k G x * Δ (bm k z X Y σ) x :=
    green_cc hφ2 hφs hu
  have e3 : (fun x => bm k z X Y σ x * Δ (sol n k G) x) = fun x => -(G x * bm k z X Y σ x) -
      ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * (sol n k G x * bm k z X Y σ x) := by
    funext x; linear_combination (bm k z X Y σ x) * hpde x
  rw [e1, integral_add i1c i23, integral_const_mul, integral_add i2 i3, ← e2, e3,
    integral_sub i4n i3, integral_neg]
  ring

/-- `Rs σ = 2ik∫_K u ∂_σ(χψ) − ∫_K G χψ`; it equals `∫ u·rr σ` for `σ ∈ [0,T]` -/
noncomputable def Rs (𝒩 : CausticClass) (n : E3 → ℝ) (k : ℝ) (z : ℝ → E3 × E3) (W X Y : ℝ → Mt)
    (G : E3 → ℂ) (σ : ℝ) : ℂ :=
  2 * Complex.I * k * (∫ x in Kb 𝒩, sol n k G x * dbm n k z W X Y σ x) -
    ∫ x in Kb 𝒩, G x * bm k z X Y σ x

lemma A1_cont (hn : 𝒩.mem n) (hL : LinSys (Wr n a b) w X Y) {k : ℝ} (hk : 1 ≤ k) {G : E3 → ℂ}
    (hG : Sr G) : Continuous fun σ =>
      ∫ x in Kb 𝒩, sol n k G x * dbm n k (traj n (a, b)) (Wr n a b) X Y σ x := by
  have hz := (traj_spec hn.nic (a, b)).1
  have hW : Continuous (Wr n a b) := (Hs_cont hn).comp hz.cont.fst
  have hGF : Continuous (GF n) := (GF_smooth hn.nic).continuous
  have hu := (sol_spec 𝒩.μ_pos hn.med hk hG).1.continuous
  have cd : Continuous (Function.uncurry fun (σ : ℝ) (x : E3) =>
      sol n k G x * dbm n k (traj n (a, b)) (Wr n a b) X Y σ x) :=
    (hu.comp continuous_snd).mul (dbm_cont hz hL hW hGF k)
  exact continuous_parametric_integral_of_continuous cd (Kb_compact 𝒩)

lemma B1_cont (hn : 𝒩.mem n) (hL : LinSys (Wr n a b) w X Y) (k : ℝ) {G : E3 → ℂ}
    (hG : Continuous G) : Continuous fun σ => ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x := by
  have hz := (traj_spec hn.nic (a, b)).1
  have cb : Continuous (Function.uncurry fun (σ : ℝ) (x : E3) => G x * bm k (traj n (a, b)) X Y σ x) :=
    (hG.comp continuous_snd).mul (bm_cont hz hL k)
  exact continuous_parametric_integral_of_continuous cb (Kb_compact 𝒩)

theorem Rs_cont (hn : 𝒩.mem n) (hL : LinSys (Wr n a b) w X Y) {k : ℝ} (hk : 1 ≤ k) {G : E3 → ℂ}
    (hG : Sr G) : Continuous (Rs 𝒩 n k (traj n (a, b)) (Wr n a b) X Y G) := by
  unfold Rs
  exact (continuous_const.mul (A1_cont hn hL hk hG)).sub (B1_cont hn hL k hG.c1.continuous)

theorem Rs_eq (h : St a b) (hn : 𝒩.mem n) (hL : LinSys (Wr n a b) w X Y) {k : ℝ} (hk : 1 ≤ k)
    {G : E3 → ℂ} (hG : Sr G) {σ : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ Tb 𝒩) :
    Rs 𝒩 n k (traj n (a, b)) (Wr n a b) X Y G σ =
      ∫ x, sol n k G x * rr n k (traj n (a, b)) (Wr n a b) X Y σ x := by
  have hz := (traj_spec hn.nic (a, b)).1
  have hW : Continuous (Wr n a b) := (Hs_cont hn).comp hz.cont.fst
  have hGF : Continuous (GF n) := (GF_smooth hn.nic).continuous
  have s1 : ∫ x in Kb 𝒩, sol n k G x * dbm n k (traj n (a, b)) (Wr n a b) X Y σ x =
      ∫ x, sol n k G x * dbm n k (traj n (a, b)) (Wr n a b) X Y σ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [dbm_zero (far_K h hn h0 hσ hx), mul_zero]
  have s2 : ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x =
      ∫ x, G x * bm k (traj n (a, b)) X Y σ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [bm_zero (far_K h hn h0 hσ hx).le, mul_zero]
  rw [step_sigma 𝒩.μ_pos hn.med hk hz hL (fun σ => h.energy hn σ) hW hGF hG σ, Rs, s1, s2]

set_option maxHeartbeats 800000 in
/-- **The exact identity** -/
theorem beam_exact (h : St a b) (hn : 𝒩.mem n) (hL : LinSys (Wr n a b) w X Y) {k : ℝ} (hk : 1 ≤ k)
    {G : E3 → ℂ} (hG : Sr G) :
    2 * Complex.I * k * ((∫ x, sol n k G x * bm k (traj n (a, b)) X Y (Tb 𝒩) x) -
        ∫ x, sol n k G x * bm k (traj n (a, b)) X Y 0 x) =
      (∫ σ in (0:ℝ)..Tb 𝒩, Rs 𝒩 n k (traj n (a, b)) (Wr n a b) X Y G σ) +
        ∫ σ in (0:ℝ)..Tb 𝒩, ∫ x, G x * bm k (traj n (a, b)) X Y σ x := by
  have hz := (traj_spec hn.nic (a, b)).1
  have hW : Continuous (Wr n a b) := (Hs_cont hn).comp hz.cont.fst
  have hGF : Continuous (GF n) := (GF_smooth hn.nic).continuous
  have hu := (sol_spec 𝒩.μ_pos hn.med hk hG).1.continuous
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have cd : Continuous fun q : ℝ × E3 =>
      sol n k G q.2 * dbm n k (traj n (a, b)) (Wr n a b) X Y q.1 q.2 :=
    (hu.comp continuous_snd).mul (dbm_cont hz hL hW hGF k)
  have cB := B1_cont (a := a) (b := b) hn hL k hG.c1.continuous
  have sT : ∀ σ ∈ Icc (0:ℝ) (Tb 𝒩), ∫ x, sol n k G x * bm k (traj n (a, b)) X Y σ x =
      ∫ x in Kb 𝒩, sol n k G x * bm k (traj n (a, b)) X Y σ x := fun σ hσ =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [bm_zero (far_K h hn hσ.1 hσ.2 hx).le, mul_zero]).symm
  have cu : ∀ σ : ℝ, Continuous fun x => sol n k G x * bm k (traj n (a, b)) X Y σ x := fun σ =>
    hu.mul (cont_sr (bm_cont hz hL k) σ)
  have iu : ∀ σ : ℝ, IntegrableOn (fun x => sol n k G x * bm k (traj n (a, b)) X Y σ x) (Kb 𝒩) :=
    fun σ => (cu σ).continuousOn.integrableOn_compact (Kb_compact 𝒩)
  have ea : (∫ x, sol n k G x * bm k (traj n (a, b)) X Y (Tb 𝒩) x) -
      ∫ x, sol n k G x * bm k (traj n (a, b)) X Y 0 x =
      ∫ σ in (0:ℝ)..Tb 𝒩, ∫ x in Kb 𝒩, sol n k G x * dbm n k (traj n (a, b)) (Wr n a b) X Y σ x := by
    rw [sT _ ⟨hT, le_rfl⟩, sT 0 ⟨le_rfl, hT⟩, ← integral_sub (iu _) (iu _)]
    have e1 : ∀ x, sol n k G x * bm k (traj n (a, b)) X Y (Tb 𝒩) x -
        sol n k G x * bm k (traj n (a, b)) X Y 0 x =
        ∫ σ in Ioc (0:ℝ) (Tb 𝒩), sol n k G x * dbm n k (traj n (a, b)) (Wr n a b) X Y σ x := fun x => by
      rw [← mul_sub, bm_ftc hz hL hW hGF k x (Tb 𝒩), intervalIntegral.integral_of_le hT,
        ← integral_const_mul]
    simp_rw [e1]
    rw [intervalIntegral.integral_of_le hT]
    refine integral_integral_swap (f := fun (x : E3) (σ : ℝ) =>
      sol n k G x * dbm n k (traj n (a, b)) (Wr n a b) X Y σ x) ?_
    rw [Measure.prod_restrict]
    have c' : Continuous (Function.uncurry fun (x : E3) (σ : ℝ) =>
        sol n k G x * dbm n k (traj n (a, b)) (Wr n a b) X Y σ x) := cont_sw cd
    exact (c'.continuousOn.integrableOn_compact ((Kb_compact 𝒩).prod isCompact_Icc)).mono_set
      (prod_mono subset_rfl Ioc_subset_Icc_self)
  have eb : ∀ σ ∈ uIcc (0:ℝ) (Tb 𝒩), ∫ x in Kb 𝒩, G x * bm k (traj n (a, b)) X Y σ x =
      ∫ x, G x * bm k (traj n (a, b)) X Y σ x := fun σ hσ => by
    rw [uIcc_of_le hT] at hσ
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [bm_zero (far_K h hn hσ.1 hσ.2 hx).le, mul_zero]
  rw [ea, ← intervalIntegral.integral_congr eb, ← intervalIntegral.integral_add
    ((Rs_cont hn hL hk hG).intervalIntegrable _ _) (cB.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun σ _ => ?_
  simp only [Rs]; ring

end Exact

end PaperVerify.IM3

#print axioms PaperVerify.IM3.gp_grad_norm
#print axioms PaperVerify.IM3.bm_pde
#print axioms PaperVerify.IM3.green_cc
#print axioms PaperVerify.IM3.Rs_eq
#print axioms PaperVerify.IM3.beam_exact
