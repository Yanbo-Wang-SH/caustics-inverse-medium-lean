import PaperVerify.IM3WpPde
import PaperVerify.IM3Lin

/-!
# Uniform bounds for the wave packet

For media in the class `𝒩`, starting data `|a| = |b| = 1` and times `σ ∈ [0,T]`:
* `Hs n x = D²(n²/2)(x)`; `exists_wp`: `(X,Y)` exists and `‖W‖ ≤ w(𝒩)`;
* `rem_bound`: `|ρ| ≤ C|y|³`;
* `wps_bound`: `|ψ_σ(x)| ≤ C e^{−ck|x−x(σ)|²}`, where `c, C` depend only on `𝒩, T`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The complex matrix of `D²(n²/2)` -/
noncomputable def Hs (n : E3 → ℝ) (x : E3) : Mt :=
  Matrix.of fun i j => ((fderiv ℝ (GF n) x (EuclideanSpace.single j 1) i : ℝ) : ℂ)

lemma norm_sgl {𝕜 : Type*} [RCLike 𝕜] (i : Fin 3) (c : 𝕜) : ‖(EuclideanSpace.single i c : EuclideanSpace 𝕜 (Fin 3))‖ = ‖c‖ := by
  simp

lemma mat_norm_le {A : Mt} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i j, ‖A i j‖ ≤ B) : ‖A‖ ≤ 9 * B := by
  have e : A = ∑ i, ∑ j, Matrix.single i j (A i j) := Matrix.matrix_eq_sum_single A
  have hs : ∀ i j (c : ℂ), ‖(Matrix.single i j c : Mt)‖ ≤ ‖c‖ := fun i j c => by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ)]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have e1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single i j c : Mt) v =
        EuclideanSpace.single i (c * v j) := by
      ext l
      rw [Matrix.ofLp_toEuclideanCLM]
      by_cases hl : l = i
      · subst hl; simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Finset.sum_ite_eq]
      · simp [Matrix.mulVec, dotProduct, Matrix.single_apply, hl, Ne.symm hl]
    rw [e1, norm_sgl, norm_mul]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _)
  rw [e]
  calc ‖∑ i, ∑ j, (Matrix.single i j (A i j) : Mt)‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, B :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => (hs i j _).trans (h i j)))
    _ = 9 * B := by simp; ring

section

variable {𝒩 : CausticClass} {n : E3 → ℝ}

lemma GF_grad (hn : 𝒩.mem n) (x v : E3) : fderiv ℝ (fun y => n y ^ 2 / 2) x v = ⟪GF n x, v⟫ := by
  have h0 := (hn.nic.diff x).hasFDerivAt
  have e : HasFDerivAt (fun y => n y ^ 2 / 2) (n x • fderiv ℝ n x) x := by
    have h := (h0.mul h0).const_mul (1 / 2 : ℝ)
    have e1 : (fun y => n y ^ 2 / 2) = fun y => 1 / 2 * (n y * n y) := by funext y; ring
    rw [e1]
    refine h.congr_fderiv ?_
    ext v; simp; ring
  rw [e.fderiv, GF, real_inner_smul_left, inner_gradient]
  simp

lemma sq_smooth (hn : 𝒩.mem n) : ContDiff ℝ ∞ fun y => n y ^ 2 / 2 := (hn.1.pow 2).div_const 2

/-- `⟪DGF(x)u, v⟫` is symmetric -/
lemma DGF_symm (hn : 𝒩.mem n) (x u v : E3) :
    ⟪fderiv ℝ (GF n) x u, v⟫ = ⟪fderiv ℝ (GF n) x v, u⟫ := by
  have hG : Differentiable ℝ (GF n) := (GF_smooth hn.nic).differentiable (by simp)
  have e : ∀ u v, fderiv ℝ (fderiv ℝ fun y => n y ^ 2 / 2) x u v = ⟪fderiv ℝ (GF n) x u, v⟫ := by
    intro u v
    have h1 : DifferentiableAt ℝ (fderiv ℝ fun y => n y ^ 2 / 2) x :=
      ((sq_smooth hn).fderiv_right (m := 1) (by simp)).differentiable (by norm_num) x
    have h2 : HasFDerivAt (fun x => fderiv ℝ (fun y => n y ^ 2 / 2) x v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ fun y => n y ^ 2 / 2) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x h1.hasFDerivAt
    have h3 : (fun x => fderiv ℝ (fun y => n y ^ 2 / 2) x v) = fun x => ⟪GF n x, v⟫ :=
      funext fun x => GF_grad hn x v
    rw [h3] at h2
    have h4 := (hG x).hasFDerivAt.inner ℝ (hasFDerivAt_const v x)
    have h5 := congrArg (fun L : E3 →L[ℝ] ℝ => L u) (h2.unique h4)
    simpa using h5
  rw [← e, ← e]
  have hs : IsSymmSndFDerivAt ℝ (fun y => n y ^ 2 / 2) x :=
    ((sq_smooth hn).contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  exact hs u v

lemma Hs_entry (n : E3 → ℝ) (x : E3) (i j : Fin 3) :
    Hs n x i j = ((⟪fderiv ℝ (GF n) x (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫ : ℝ) : ℂ) := by
  rw [Hs, Matrix.of_apply, real_inner_comm, EuclideanSpace.inner_single_left]; simp

lemma Hs_T (hn : 𝒩.mem n) (x : E3) : (Hs n x)ᵀ = Hs n x := by
  ext i j; rw [Matrix.transpose_apply, Hs_entry, Hs_entry, DGF_symm hn]

lemma Hs_H (hn : 𝒩.mem n) (x : E3) : (Hs n x)ᴴ = Hs n x := by
  ext i j; rw [Matrix.conjTranspose_apply, Hs_entry, Hs_entry, DGF_symm hn]; simp

lemma Hs_cont (hn : 𝒩.mem n) : Continuous (Hs n) := by
  have hc : Continuous (fderiv ℝ (GF n)) := (GF_smooth hn.nic).continuous_fderiv (by simp)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous fun x => fderiv ℝ (GF n) x (EuclideanSpace.single j 1) :=
    hc.clm_apply continuous_const
  exact Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).continuous.comp h1)

/-- The constant of the derivative bounds -/
noncomputable def cG (𝒩 : CausticClass) (K : ℕ) : ℝ := 2 ^ K * (𝒩.M (K + 1) * 𝒩.M (K + 1))

lemma cG_nonneg (𝒩 : CausticClass) (K : ℕ) : 0 ≤ cG 𝒩 K :=
  mul_nonneg (by positivity) (mul_self_nonneg _)

lemma DGF_norm (hn : 𝒩.mem n) (x : E3) : ‖fderiv ℝ (GF n) x‖ ≤ cG 𝒩 1 := by
  rw [← norm_iteratedFDeriv_one]; exact GF_bound hn 1 le_rfl x

lemma DGF_lip (hn : 𝒩.mem n) (x y : E3) :
    ‖fderiv ℝ (GF n) x - fderiv ℝ (GF n) y‖ ≤ cG 𝒩 2 * ‖x - y‖ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ (GF n)) := (GF_smooth hn.nic).fderiv_right (by simp)
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => h1.differentiable (by norm_num) z) (fun z _ => ?_) (mem_univ y) (mem_univ x)
  have := GF_bound hn 2 le_rfl z
  rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this

lemma Hs_norm (hn : 𝒩.mem n) (x : E3) : ‖Hs n x‖ ≤ 9 * cG 𝒩 1 := by
  refine mat_norm_le (cG_nonneg _ _) fun i j => ?_
  rw [Hs, Matrix.of_apply, Complex.norm_real]
  refine (PiLp.norm_apply_le _ i).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  rw [norm_sgl, norm_one, mul_one]
  exact DGF_norm hn x

/-- `W` along the ray -/
noncomputable def Wr (n : E3 → ℝ) (a b : E3) (σ : ℝ) : Mt := Hs n (traj n (a, b) σ).1

theorem exists_wp (hn : 𝒩.mem n) (a b : E3) {w : ℝ} (hw : 9 * cG 𝒩 1 ≤ w) {N : Mt} (hN : Nᵀ = N)
    (hNp : ∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im)
    (hNn : ‖N‖ ≤ w) : ∃ X Y, LinSys (Wr n a b) w X Y ∧ Y 0 = N :=
  linSys_exists ((Hs_cont hn).comp (traj_spec hn.nic (a, b)).1.cont.fst) (fun _ => (Hs_norm hn _).trans hw)
    (fun _ => Hs_H hn _) (fun _ => Hs_T hn _) hN hNp hNn

/-! ## The Taylor remainder -/

lemma qf_Hs (n : E3 → ℝ) (x y : E3) : qf (Hs n x) y = ((⟪fderiv ℝ (GF n) x y, y⟫ : ℝ) : ℂ) := by
  have e : y = ∑ j, y j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [PiLp.single_apply]
  have h1 : fderiv ℝ (GF n) x y = ∑ j, y j • fderiv ℝ (GF n) x (EuclideanSpace.single j 1) := by
    conv_lhs => rw [e]
    rw [map_sum]; simp
  rw [h1, qf, sum_inner]
  simp only [Hs, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma taylor2 (hn : 𝒩.mem n) (x0 y : E3) :
    |n (x0 + y) ^ 2 - n x0 ^ 2 - 2 * ⟪GF n x0, y⟫ - ⟪fderiv ℝ (GF n) x0 y, y⟫| ≤ 2 * cG 𝒩 2 * ‖y‖ ^ 3 := by
  have hG : Differentiable ℝ (GF n) := (GF_smooth hn.nic).differentiable (by simp)
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x0 + t • y) y t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const y).const_add x0
  have hq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => n (x0 + t • y) ^ 2 / 2) ⟪GF n (x0 + t • y), y⟫ t := fun t => by
    rw [← GF_grad hn]
    exact (((sq_smooth hn).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ⟪GF n (x0 + t • y), y⟫) ⟪fderiv ℝ (GF n) (x0 + t • y) y, y⟫ t :=
    fun t => by
    have h1 := ((hG _).hasFDerivAt.comp_hasDerivAt t (hl t)).inner ℝ (hasDerivAt_const t y)
    simpa using h1
  set c := ⟪fderiv ℝ (GF n) x0 y, y⟫ with hc
  set K := cG 𝒩 2 * ‖y‖ ^ 3 with hK
  have hK0 : 0 ≤ K := mul_nonneg (cG_nonneg _ _) (by positivity)
  -- the remainder of the first derivative
  have r1 : ∀ t ∈ Icc (0:ℝ) 1, ‖⟪GF n (x0 + t • y), y⟫ - ⟪GF n x0, y⟫ - t * c‖ ≤ K := by
    intro t ht
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t : ℝ => ⟪GF n (x0 + t • y), y⟫ - t * c)
      (f' := fun t => ⟪fderiv ℝ (GF n) (x0 + t • y) y, y⟫ - 1 * c) (a := 0) (b := 1) (C := K)
      (fun s _ => ((hg s).sub ((hasDerivAt_id s).mul_const c)).hasDerivWithinAt) (fun s hs => ?_) t ht
    · simp only [zero_smul, add_zero, zero_mul, sub_zero] at h1
      have e : ⟪GF n (x0 + t • y), y⟫ - t * c - ⟪GF n x0, y⟫ =
        ⟪GF n (x0 + t • y), y⟫ - ⟪GF n x0, y⟫ - t * c := by ring
      rw [e] at h1
      exact h1.trans (mul_le_of_le_one_right hK0 ht.2)
    · rw [one_mul, hc, ← inner_sub_left, ← ContinuousLinearMap.sub_apply]
      refine (norm_inner_le_norm _ _).trans ?_
      have h2 := DGF_lip hn (x0 + s • y) x0
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at h2
      have h3 : cG 𝒩 2 * (s * ‖y‖) ≤ cG 𝒩 2 * ‖y‖ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hs.2.le) (cG_nonneg _ _)
      calc _ ≤ (cG 𝒩 2 * ‖y‖) * ‖y‖ * ‖y‖ := mul_le_mul_of_nonneg_right
            ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h2.trans h3)
              (norm_nonneg _))) (norm_nonneg _)
        _ = K := by rw [hK]; ring
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => n (x0 + t • y) ^ 2 / 2 - t * ⟪GF n x0, y⟫ - t ^ 2 / 2 * c)
    (f' := fun t => ⟪GF n (x0 + t • y), y⟫ - 1 * ⟪GF n x0, y⟫ - t * c) (a := 0) (b := 1) (C := K)
    (fun s _ => ((hq s).sub ((hasDerivAt_id s).mul_const _)).sub
      (((((hasDerivAt_pow 2 s).div_const 2)).mul_const c).congr_deriv (by push_cast; ring)) |>.hasDerivWithinAt)
    (fun s hs => by simpa using r1 s ⟨hs.1, hs.2.le⟩) 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, zero_smul, add_zero, Real.norm_eq_abs] at h1
  have e : n (x0 + y) ^ 2 - n x0 ^ 2 - 2 * ⟪GF n x0, y⟫ - c =
      2 * (n (x0 + y) ^ 2 / 2 - 1 * ⟪GF n x0, y⟫ - 1 ^ 2 / 2 * c -
        (n x0 ^ 2 / 2 - 0 * ⟪GF n x0, y⟫ - 0 ^ 2 / 2 * c)) := by ring
  rw [e, abs_mul, abs_two]
  calc _ ≤ 2 * (K * (1 - 0)) := mul_le_mul_of_nonneg_left h1 zero_le_two
    _ = _ := by rw [hK]; ring

lemma rem_bound (hn : 𝒩.mem n) (a b : E3) (σ : ℝ) (x : E3) :
    ‖rem n (traj n (a, b)) (Wr n a b) σ x‖ ≤ 2 * cG 𝒩 2 * ‖x - (traj n (a, b) σ).1‖ ^ 3 := by
  set x0 := (traj n (a, b) σ).1 with hx0
  have h := taylor2 hn x0 (x - x0)
  rw [add_sub_cancel] at h
  refine le_trans (le_of_eq ?_) h
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  rw [rem, Wr, ← hx0, qf_Hs]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  congr 3
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Pointwise bounds -/

lemma norm_gp (k : ℝ) (A : ℂ) (S : ℝ) (x0 p : E3) (M : Mt) (x : E3) :
    ‖gp k A S x0 p M x‖ = ‖A‖ * Real.exp (-(k * (qf M (x - x0)).im / 2)) := by
  rw [gp, norm_mul, Complex.norm_exp]
  congr 2
  have h1 : (Complex.I * k * ph S p M (x - x0)).re = -(k * (ph S p M (x - x0)).im) := by
    rw [mul_comm Complex.I, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
  have h2 : (ph S p M (x - x0)).im = (qf M (x - x0)).im / 2 := by
    have h3 : (∑ i, (p i : ℂ) * (((x - x0) i : ℝ) : ℂ)).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [← Complex.ofReal_mul, Complex.ofReal_im]
    rw [ph, Complex.add_im, Complex.add_im, h3, Complex.ofReal_im]
    simp
  rw [h1, h2]; ring

/-- The constant in the exponential rate -/
noncomputable def eT (w T : ℝ) : ℝ := max 1 w * Real.exp (max 1 w * T)

lemma eT_ge (w : ℝ) {T : ℝ} (hT : 0 ≤ T) : 1 ≤ eT w T :=
  one_le_mul_of_one_le_of_one_le (le_max_left _ _) (Real.one_le_exp (by positivity))

variable {a b : E3} {X Y : ℝ → Mt} {w : ℝ}

lemma XY_le (h : LinSys (Wr n a b) w X Y) {T σ : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ T) :
    ‖X σ‖ ≤ eT w T ∧ ‖Y σ‖ ≤ eT w T ∧ ‖Mm X Y σ‖ ≤ eT w T ^ 2 := by
  obtain ⟨h1, h2⟩ := h.XY_bound h0
  have h3 : max 1 w * Real.exp (max 1 w * σ) ≤ eT w T :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hσ (by positivity))) (by positivity)
  exact ⟨h1.trans h3, h2.trans h3, (h.M_norm σ).trans (pow_le_pow_left₀ (norm_nonneg _) (h2.trans h3) 2)⟩

lemma trace_le (A : Mt) : ‖A.trace‖ ≤ 3 * ‖A‖ := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i : Fin 3, ‖A.diag i‖ ≤ ∑ _i : Fin 3, ‖A‖ :=
        Finset.sum_le_sum fun i _ => Matrix.norm_apply_le_l2_opNorm A i i
    _ = _ := by simp

lemma AA_bound (h : LinSys (Wr n a b) w X Y) {T σ : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ T) :
    Real.exp (-(3 / 2 * eT w T ^ 2 * T)) ≤ ‖AA X Y σ‖ ∧ ‖AA X Y σ‖ ≤ Real.exp (3 / 2 * eT w T ^ 2 * T) := by
  have h1 : ‖(-(1 / 2 : ℂ)) * ∫ s in (0:ℝ)..σ, (Mm X Y s).trace‖ ≤ 3 / 2 * eT w T ^ 2 * T := by
    rw [norm_mul]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := σ)
      (f := fun s => (Mm X Y s).trace) (C := 3 * eT w T ^ 2) (fun s hs => by
        rw [uIoc_of_le h0] at hs
        exact (trace_le _).trans (mul_le_mul_of_nonneg_left
          (XY_le h hs.1.le (hs.2.trans hσ)).2.2 (by norm_num)))
    rw [sub_zero, abs_of_nonneg h0] at h2
    have h3 : 3 * eT w T ^ 2 * σ ≤ 3 * eT w T ^ 2 * T := mul_le_mul_of_nonneg_left hσ (by positivity)
    have h4 : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
    rw [h4]; linarith
  rw [AA, Complex.norm_exp]
  have h5 := (Complex.abs_re_le_norm _).trans h1
  exact ⟨Real.exp_le_exp.2 (neg_le_of_abs_le h5), Real.exp_le_exp.2 (le_of_abs_le h5)⟩

/-- **The pointwise Gaussian bound** -/
theorem wps_bound (𝒩 : CausticClass) (w : ℝ) {T : ℝ} (hT : 0 ≤ T) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 𝒩.mem n →
    ∀ a b X Y, LinSys (Wr n a b) w X Y → ∀ k, 0 ≤ k → ∀ σ, 0 ≤ σ → σ ≤ T → ∀ x,
      ‖wps k (traj n (a, b)) X Y σ x‖ ≤ C * Real.exp (-(c * k * ‖x - (traj n (a, b) σ).1‖ ^ 2)) := by
  have he := eT_ge w hT
  refine ⟨1 / (2 * eT w T ^ 2), Real.exp (3 / 2 * eT w T ^ 2 * T), by positivity, Real.exp_pos _,
    fun n hn a b X Y h k hk σ h0 hσ x => ?_⟩
  rw [wps, norm_gp]
  refine mul_le_mul (AA_bound h h0 hσ).2 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
  set y := x - (traj n (a, b) σ).1
  have h1 := h.M_im σ (cv y)
  rw [← qf_eq, cv_norm] at h1
  have h2 := (XY_le h h0 hσ).1
  have h3 : 0 ≤ (qf (Mm X Y σ) y).im := by
    by_contra hc
    push Not at hc
    have h1' : ‖y‖ ^ 2 ≤ ‖X σ‖ ^ 2 * (qf (Mm X Y σ) y).im := h1
    have h4 : ‖X σ‖ ^ 2 * (qf (Mm X Y σ) y).im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc.le
    have h5 : ‖y‖ = 0 := by nlinarith [norm_nonneg y, sq_nonneg ‖y‖]
    have h6 : y = 0 := norm_eq_zero.1 h5
    rw [h6] at hc
    simp [qf] at hc
  have h7 : ‖y‖ ^ 2 ≤ eT w T ^ 2 * (qf (Mm X Y σ) y).im :=
    h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h2 2) h3)
  have h8 : ‖y‖ ^ 2 / eT w T ^ 2 ≤ (qf (Mm X Y σ) y).im := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h9 := mul_le_mul_of_nonneg_left h8 hk
  have e : 1 / (2 * eT w T ^ 2) * k * ‖y‖ ^ 2 = k * (‖y‖ ^ 2 / eT w T ^ 2) / 2 := by
    field_simp
  rw [e]; linarith

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.rem_bound
#print axioms PaperVerify.IM3.wps_bound
#print axioms PaperVerify.IM3.exists_wp
