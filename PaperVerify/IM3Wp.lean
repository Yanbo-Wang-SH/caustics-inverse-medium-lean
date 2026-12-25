import PaperVerify.IM3Cpt
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Parameters of the Gaussian wave packet: the linearized flow `X' = Y, Y' = W X`

`W(σ) = D²(n²/2)(x(σ))`, `X(0) = I`, `Y(0) = N` symmetric, `Im N ≥ I`.
* `J1`: `X*Y − Y*X = N − N*`; `J2`: `XᵀY = YᵀX`;
* `Xinv`: `X` is invertible and `|v| ≤ ‖Y‖ |Xv|`; `M = Y X⁻¹` is symmetric and `Im yᵀMy = |X⁻¹y|²` (`y` real);
* `XY_bound`: `‖X‖, ‖Y‖ ≤ 2e^{(1+w)|σ|}`, depending only on `sup‖W‖`.
Compactness is not used.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global solutions for a time-dependent vector field that is uniformly Lipschitz in space -/
theorem global_sol_t {f : ℝ → E → E} (hfc : Continuous (Function.uncurry f)) {K : ℝ≥0}
    (hK : ∀ t, LipschitzWith K (f t)) (z0 : E) :
    ∃ z : ℝ → E, (∀ t, HasDerivAt z (f t (z t)) t) ∧ z 0 = z0 := by
  have two : ∀ T : ℝ, 0 ≤ T → ∃ z : ℝ → E, z 0 = z0 ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt z (f t (z t)) t := by
    intro T hT
    obtain ⟨u, uc, hu⟩ := ODE.exists_solution hfc hK hT z0
    have hgc : Continuous (Function.uncurry fun t z => -f (-t) z) :=
      (hfc.comp (continuous_fst.neg.prodMk continuous_snd)).neg
    obtain ⟨w, wc, hw⟩ := ODE.exists_solution hgc (fun t => (hK (-t)).neg) hT z0
    have u0 : u 0 = z0 := by simpa using hu 0 ⟨le_rfl, hT⟩
    have w0 : w 0 = z0 := by simpa using hw 0 ⟨le_rfl, hT⟩
    set z : ℝ → E := fun t => if 0 ≤ t then u t else w (-t) with hz
    have zc : Continuous z := by
      refine Continuous.if_le uc (wc.comp continuous_neg) continuous_const continuous_id ?_
      intro t ht
      have : t = 0 := ht.symm
      subst this
      rw [neg_zero, u0, w0]
    have eq : ∀ t ∈ Icc (-T) T, z t = z0 + ∫ s in (0:ℝ)..t, f s (z s) := by
      intro t ht
      rcases le_or_gt 0 t with h | h
      · have e : ∫ s in (0:ℝ)..t, f s (z s) = ∫ s in (0:ℝ)..t, f s (u s) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le h] at hs
          simp only [hz, if_pos hs.1]
        rw [e, ← hu t ⟨h, ht.2⟩]
        simp only [hz, if_pos h]
      · have e : ∫ s in (0:ℝ)..t, f s (z s) = ∫ s in (0:ℝ)..t, f s (w (-s)) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_ge h.le] at hs
          rcases hs.2.eq_or_lt with h0 | h0
          · subst h0; simp only [hz, le_refl, if_true, neg_zero, u0, w0]
          · simp only [hz, if_neg (not_le.2 h0)]
        have e2 := hw (-t) ⟨by linarith, by linarith [ht.1]⟩
        have e3 : ∫ s in (0:ℝ)..t, f s (w (-s)) = ∫ s in (0:ℝ)..(-t), -f (-s) (w s) := by
          have := intervalIntegral.integral_comp_neg (a := 0) (b := t) (fun s => f (-s) (w s))
          simp only [neg_neg, neg_zero] at this
          rw [this, intervalIntegral.integral_neg, intervalIntegral.integral_symm]
        rw [e, e3, ← e2]
        simp only [hz, if_neg (not_le.2 h)]
    refine ⟨z, by simp only [hz, le_refl, if_true, u0], fun t ht => ?_⟩
    have hc : Continuous fun s => f s (z s) := hfc.comp (continuous_id.prodMk zc)
    have hI := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
    refine (hI.const_add z0).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact eq s ⟨hs.1.le, hs.2.le⟩
  choose z h0 hd using fun m : ℕ => two m (Nat.cast_nonneg (α := ℝ) m)
  have key : ∀ (m m' : ℕ) (t : ℝ), |t| < m → |t| < m' → z m t = z m' t := by
    intro m m' t h1 h2
    have h3 : |t| < min (m : ℝ) m' := lt_min h1 h2
    have hp : 0 < min (m : ℝ) m' := (abs_nonneg t).trans_lt h3
    refine ODE_solution_unique_of_mem_Ioo (v := f) (s := fun _ => univ) (K := K)
      (a := -min (m : ℝ) m') (b := min (m : ℝ) m') (t₀ := 0) (fun t _ => (hK t).lipschitzOnWith)
      ⟨by linarith, hp⟩ (fun s hs => ⟨hd m s ⟨?_, ?_⟩, trivial⟩)
      (fun s hs => ⟨hd m' s ⟨?_, ?_⟩, trivial⟩) (by rw [h0, h0]) (abs_lt.1 h3)
    · linarith [hs.1, min_le_left (m : ℝ) m']
    · linarith [hs.2, min_le_left (m : ℝ) m']
    · linarith [hs.1, min_le_right (m : ℝ) m']
    · linarith [hs.2, min_le_right (m : ℝ) m']
  have hlt : ∀ t : ℝ, |t| < ((⌊|t|⌋₊ + 1 : ℕ) : ℝ) := fun t => by
    push_cast; exact Nat.lt_floor_add_one _
  refine ⟨fun t => z (⌊|t|⌋₊ + 1) t, fun t => ?_, h0 _⟩
  set m := ⌊|t|⌋₊ + 1 with hm
  have ht := hlt t
  refine (hd m t (abs_lt.1 ht)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
  exact key _ _ s (hlt s) hs

end Global

/-- Complex 3×3 matrices with the `L²` operator norm -/
abbrev Mt := Matrix (Fin 3) (Fin 3) ℂ

/-- A real vector as a complex vector -/
noncomputable def cv (y : E3) : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 fun i => (y i : ℂ)

lemma cv_norm (y : E3) : ‖cv y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp [cv]

/-! ## The linear system -/

/-- The data of `(X,Y)` for `W` continuous, bounded, real and symmetric -/
structure LinSys (W : ℝ → Mt) (w : ℝ) (X Y : ℝ → Mt) : Prop where
  dX : ∀ σ, HasDerivAt X (Y σ) σ
  dY : ∀ σ, HasDerivAt Y (W σ * X σ) σ
  X0 : X 0 = 1
  Ys : (Y 0)ᵀ = Y 0
  Yp : ∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (Y 0) v)).im
  Yn : ‖Y 0‖ ≤ w
  herm : ∀ σ, (W σ)ᴴ = W σ
  symm : ∀ σ, (W σ)ᵀ = W σ
  bd : ∀ σ, ‖W σ‖ ≤ w

theorem linSys_exists {W : ℝ → Mt} (hc : Continuous W) {w : ℝ} (hw : ∀ σ, ‖W σ‖ ≤ w)
    (hh : ∀ σ, (W σ)ᴴ = W σ) (hs : ∀ σ, (W σ)ᵀ = W σ) {N : Mt} (hN : Nᵀ = N)
    (hNp : ∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im)
    (hNn : ‖N‖ ≤ w) : ∃ X Y, LinSys W w X Y ∧ Y 0 = N := by
  have hw0 : 0 ≤ w := (norm_nonneg _).trans (hw 0)
  set f : ℝ → Mt × Mt → Mt × Mt := fun σ z => (z.2, W σ * z.1) with hf
  have hfc : Continuous (Function.uncurry f) :=
    (continuous_snd.comp continuous_snd).prodMk
      ((hc.comp continuous_fst).mul (continuous_fst.comp continuous_snd))
  have hK : ∀ σ, LipschitzWith (Real.toNNReal (max 1 w)) (f σ) := fun σ => by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ (le_max_of_le_left zero_le_one), Prod.dist_eq]
    have h1 : dist a.1 b.1 ≤ dist a b := le_max_left _ _
    have h2 : dist a.2 b.2 ≤ dist a b := le_max_right _ _
    refine max_le ?_ ?_
    · exact h2.trans (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
    · show dist (W σ * a.1) (W σ * b.1) ≤ _
      rw [dist_eq_norm, ← mul_sub]
      refine (norm_mul_le _ _).trans ?_
      rw [← dist_eq_norm]
      exact mul_le_mul ((hw σ).trans (le_max_right _ _)) h1 dist_nonneg (by positivity)
  obtain ⟨z, hz, h0⟩ := global_sol_t hfc hK ((1 : Mt), N)
  refine ⟨fun σ => (z σ).1, fun σ => (z σ).2, ⟨fun σ => ?_, fun σ => ?_, by simp [h0], by simpa [h0] using hN,
    by simpa only [h0] using hNp, by simpa [h0] using hNn, hh, hs, hw⟩, by simp [h0]⟩
  · exact (ContinuousLinearMap.fst ℝ Mt Mt).hasFDerivAt.comp_hasDerivAt σ (hz σ)
  · exact (ContinuousLinearMap.snd ℝ Mt Mt).hasFDerivAt.comp_hasDerivAt σ (hz σ)

namespace LinSys

variable {W : ℝ → Mt} {w : ℝ} {X Y : ℝ → Mt} (h : LinSys W w X Y)
include h

lemma w_nonneg : 0 ≤ w := (norm_nonneg _).trans (h.bd 0)

lemma contX : Continuous X := continuous_iff_continuousAt.2 fun σ => (h.dX σ).continuousAt
lemma contY : Continuous Y := continuous_iff_continuousAt.2 fun σ => (h.dY σ).continuousAt

lemma J1 (σ : ℝ) : (X σ)ᴴ * Y σ - (Y σ)ᴴ * X σ = Y 0 - (Y 0)ᴴ := by
  have hd : ∀ σ, HasDerivAt (fun σ => (X σ)ᴴ * Y σ - (Y σ)ᴴ * X σ) 0 σ := fun σ => by
    have a := (h.dX σ).star
    have b := (h.dY σ).star
    have c := (a.mul (h.dY σ)).sub (b.mul (h.dX σ))
    refine c.congr_deriv ?_
    simp only [star_eq_conjTranspose, conjTranspose_mul, h.herm σ]
    simp only [Matrix.mul_assoc]
    abel
  have hc : (X σ)ᴴ * Y σ - (Y σ)ᴴ * X σ = (X 0)ᴴ * Y 0 - (Y 0)ᴴ * X 0 :=
    is_const_of_deriv_eq_zero (fun σ => (hd σ).differentiableAt) (fun σ => (hd σ).deriv) σ 0
  rw [hc, h.X0]
  simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

lemma J2 (σ : ℝ) : (X σ)ᵀ * Y σ = (Y σ)ᵀ * X σ := by
  let T : Mt →L[ℝ] Mt := (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℂ).toLinearMap.toContinuousLinearMap
  have hT : ∀ A : Mt, T A = Aᵀ := fun A => rfl
  have hd : ∀ σ, HasDerivAt (fun σ => (X σ)ᵀ * Y σ - (Y σ)ᵀ * X σ) 0 σ := fun σ => by
    have a : HasDerivAt (fun σ => (X σ)ᵀ) (Y σ)ᵀ σ := T.hasFDerivAt.comp_hasDerivAt σ (h.dX σ)
    have b : HasDerivAt (fun σ => (Y σ)ᵀ) (W σ * X σ)ᵀ σ := T.hasFDerivAt.comp_hasDerivAt σ (h.dY σ)
    have c := (a.mul (h.dY σ)).sub (b.mul (h.dX σ))
    refine c.congr_deriv ?_
    simp only [transpose_mul, h.symm σ]
    simp only [Matrix.mul_assoc]
    abel
  have hc : (X σ)ᵀ * Y σ - (Y σ)ᵀ * X σ = (X 0)ᵀ * Y 0 - (Y 0)ᵀ * X 0 :=
    is_const_of_deriv_eq_zero (fun σ => (hd σ).differentiableAt) (fun σ => (hd σ).deriv) σ 0
  rw [h.X0, h.Ys] at hc
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self] at hc
  exact sub_eq_zero.1 hc

lemma inner_J (σ : ℝ) (v : EuclideanSpace ℂ (Fin 3)) : ‖v‖ ^ 2 ≤
    (inner ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (X σ) v) (Matrix.toEuclideanCLM (𝕜 := ℂ) (Y σ) v)).im := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 3) (X σ) with hA
  set B := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 3) (Y σ) with hB
  set D := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 3) (Y 0) with hD
  have e : star A * B - star B * A = D - star D := by
    have := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 3)) (h.J1 σ)
    rw [← star_eq_conjTranspose, ← star_eq_conjTranspose, ← star_eq_conjTranspose, map_sub, map_mul,
      map_mul, map_star, map_star, map_sub, map_star] at this
    exact this
  have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) => inner ℂ v (T v)) e
  have h2 : inner ℂ v ((star A * B - star B * A) v) = inner ℂ (A v) (B v) - inner ℂ (B v) (A v) := by
    show inner ℂ v (ContinuousLinearMap.adjoint A (B v) - ContinuousLinearMap.adjoint B (A v)) = _
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
  have h3 : inner ℂ v ((D - star D) v) = inner ℂ v (D v) - inner ℂ (D v) v := by
    show inner ℂ v (D v - ContinuousLinearMap.adjoint D v) = _
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
  have h4 : inner ℂ (A v) (B v) - inner ℂ (B v) (A v) = inner ℂ v (D v) - inner ℂ (D v) v := by
    rw [← h2, ← h3]; exact h1
  have h5 := congrArg Complex.im h4
  rw [← inner_conj_symm (B v) (A v), ← inner_conj_symm (D v) v, Complex.sub_im, Complex.sub_im,
    Complex.conj_im, Complex.conj_im] at h5
  have h6 := h.Yp v
  linarith

/-- `|v| ≤ ‖Y‖ |Xv|` -/
lemma inj_bound (σ : ℝ) (v : EuclideanSpace ℂ (Fin 3)) :
    ‖v‖ ≤ ‖Y σ‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X σ) v‖ := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 3) (X σ) with hA
  set B := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 3) (Y σ) with hB
  have e1 := h.inner_J σ v
  rw [← hA, ← hB] at e1
  have hYn : ‖B v‖ ≤ ‖Y σ‖ * ‖v‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ) (Y σ)]; exact B.le_opNorm v
  have e2 : ‖v‖ ^ 2 ≤ ‖A v‖ * (‖Y σ‖ * ‖v‖) :=
    e1.trans (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
      ((norm_inner_le_norm (𝕜 := ℂ) (A v) (B v)).trans (mul_le_mul_of_nonneg_left hYn (norm_nonneg (A v)))))
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : ‖v‖ * ‖v‖ ≤ (‖Y σ‖ * ‖A v‖) * ‖v‖ := by nlinarith
    exact le_of_mul_le_mul_right this h0

lemma isUnit (σ : ℝ) : IsUnit (X σ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 := h.inj_bound σ (WithLp.toLp 2 v)
  have h2 : Matrix.toEuclideanCLM (𝕜 := ℂ) (X σ) (WithLp.toLp 2 v) = 0 := by
    rw [Matrix.toEuclideanCLM_toLp, hv]; rfl
  rw [h2, norm_zero, mul_zero] at h1
  have h3 : WithLp.toLp 2 v = 0 := norm_le_zero_iff.1 h1
  exact hv0 (by simpa using congrArg WithLp.ofLp h3)

/-! ### `M = Y X⁻¹` -/

lemma Xinv_mul (σ : ℝ) : (X σ)⁻¹ * X σ = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (h.isUnit σ))

lemma X_mul_inv (σ : ℝ) : X σ * (X σ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (h.isUnit σ))

lemma Xinv_norm (σ : ℝ) : ‖(X σ)⁻¹‖ ≤ ‖Y σ‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ) (X σ)⁻¹]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine (h.inj_bound σ _).trans (le_of_eq ?_)
  have e : (Matrix.toEuclideanCLM (𝕜 := ℂ) (X σ)) ((Matrix.toEuclideanCLM (𝕜 := ℂ) (X σ)⁻¹) v) = v := by
    show (Matrix.toEuclideanCLM (𝕜 := ℂ) (X σ) * Matrix.toEuclideanCLM (𝕜 := ℂ) (X σ)⁻¹) v = v
    rw [← map_mul, h.X_mul_inv, map_one]; rfl
  rw [e]

lemma M_symm (σ : ℝ) : (Y σ * (X σ)⁻¹)ᵀ = Y σ * (X σ)⁻¹ := by
  have h1 : (X σ)ᵀ * (Y σ * (X σ)⁻¹) = (Y σ)ᵀ := by
    rw [← Matrix.mul_assoc, h.J2, Matrix.mul_assoc, h.X_mul_inv, Matrix.mul_one]
  have h2 : ((X σ)⁻¹)ᵀ * (X σ)ᵀ = 1 := by rw [← transpose_mul, h.X_mul_inv, transpose_one]
  rw [transpose_mul, ← h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]

/-- Riccati -/
lemma M_deriv (σ : ℝ) : HasDerivAt (fun σ => Y σ * (X σ)⁻¹)
    (W σ - (Y σ * (X σ)⁻¹) * (Y σ * (X σ)⁻¹)) σ := by
  have hi : HasDerivAt (fun σ => (X σ)⁻¹) (-((X σ)⁻¹ * Y σ * (X σ)⁻¹)) σ := by
    -- `X⁻¹` is the ring inverse of `X`
    have hu : ∀ σ, (X σ)⁻¹ = Ring.inverse (X σ) := fun σ => Matrix.nonsing_inv_eq_ringInverse _
    obtain ⟨U, hU⟩ := h.isUnit σ
    have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) U
    rw [hU] at h1
    have h2 := h1.comp_hasDerivAt σ (h.dX σ)
    have h3 : ((U⁻¹ : Mtˣ) : Mt) = (X σ)⁻¹ := by rw [hu, ← hU, Ring.inverse_unit]
    have h4 : HasDerivAt (fun σ => (X σ)⁻¹) _ σ := h2.congr_of_eventuallyEq
      (Eventually.of_forall fun σ => hu σ)
    refine h4.congr_deriv ?_
    simp [h3]
  refine ((h.dY σ).mul hi).congr_deriv ?_
  rw [Matrix.mul_assoc (W σ), h.X_mul_inv, Matrix.mul_one, mul_neg, ← sub_eq_add_neg]
  simp only [Matrix.mul_assoc]

/-- `‖X‖, ‖Y‖ ≤ max(1,w) e^{max(1,w)σ}` for `σ ≥ 0` -/
lemma XY_bound {σ : ℝ} (hσ : 0 ≤ σ) : ‖X σ‖ ≤ max 1 w * Real.exp (max 1 w * σ) ∧
    ‖Y σ‖ ≤ max 1 w * Real.exp (max 1 w * σ) := by
  have hd : ∀ s, HasDerivAt (fun s => (X s, Y s)) (Y s, W s * X s) s := fun s => (h.dX s).prodMk (h.dY s)
  have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => (X s, Y s)) (a := 0) (b := σ)
    (δ := max 1 w) (K := max 1 w) (ε := 0) (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) ?_ (fun s _ => ?_) σ ⟨hσ, le_rfl⟩
  · rw [gronwallBound_ε0, sub_zero] at h1
    exact ⟨(norm_fst_le (X σ, Y σ)).trans h1, (norm_snd_le (X σ, Y σ)).trans h1⟩
  · rw [h.X0, Prod.norm_def]
    exact max_le_max norm_one.le h.Yn
  · rw [add_zero, Prod.norm_def]
    have a1 : ‖X s‖ ≤ ‖(X s, Y s)‖ := norm_fst_le (X s, Y s)
    have a2 : ‖Y s‖ ≤ ‖(X s, Y s)‖ := norm_snd_le (X s, Y s)
    refine max_le (a2.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))) ?_
    exact (norm_mul_le _ _).trans (mul_le_mul ((h.bd s).trans (le_max_right _ _)) a1 (norm_nonneg _)
      (by positivity))

lemma M_norm (σ : ℝ) : ‖Y σ * (X σ)⁻¹‖ ≤ ‖Y σ‖ ^ 2 := by
  rw [pow_two]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h.Xinv_norm σ) (norm_nonneg _))

/-- `Im ⟨y, My⟩ ≥ |y|²/‖X‖²` -/
lemma M_im (σ : ℝ) (v : EuclideanSpace ℂ (Fin 3)) :
    ‖v‖ ^ 2 ≤ ‖X σ‖ ^ 2 * (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (Y σ * (X σ)⁻¹) v)).im := by
  set A := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 3) (X σ) with hA
  set B := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 3) (Y σ) with hB
  set C := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 3) (X σ)⁻¹ with hC
  set u := C v with hu
  have hv : A u = v := by
    show (A * C) v = v
    rw [hA, hC, ← map_mul, h.X_mul_inv, map_one]; rfl
  have hM : Matrix.toEuclideanCLM (𝕜 := ℂ) (Y σ * (X σ)⁻¹) v = B u := by rw [map_mul]; rfl
  have e : ‖u‖ ^ 2 ≤ (inner ℂ (A u) (B u)).im := h.inner_J σ u
  rw [hv] at e
  rw [hM]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (sq_nonneg _))
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  conv_lhs => rw [← hv]
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℂ) (X σ)]
  exact A.le_opNorm u

end LinSys

end PaperVerify.IM3

#print axioms PaperVerify.IM3.LinSys.M_im
#print axioms PaperVerify.IM3.LinSys.M_deriv
#print axioms PaperVerify.IM3.LinSys.XY_bound
#print axioms PaperVerify.IM3.LinSys.M_symm
