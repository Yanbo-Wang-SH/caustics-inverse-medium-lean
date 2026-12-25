import PaperVerify.IM3Geo

/-!
# Comparison of two media and two initial values (preparation)

* `gron2`: Gronwall's inequality; `cexp_sub_le`;
* `GF_diff`: the derivatives of `GF n' − GF n` are controlled by a `C^{K+1}` bound of `n' − n`; `Hs_sub_le`;
* `traj_diff`: the difference of the trajectories is `≤ C(|difference of initial values| + sup|GF n' − GF n|)`;
* `lin_diff`, `Mm_diff`, `AA_diff`: the differences of `X, Y, M, A`;
* `action_var`: the first variation
  `S' − S + p'·(x − x') = ∫ n·(n' − n)(x) dσ + O(‖n' − n‖²_{C¹})`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## General tools -/

lemma gron2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u u' : ℝ → E} {K ε T : ℝ}
    (hK : 1 ≤ K) (hε : 0 ≤ ε) (hd : ∀ s, HasDerivAt u (u' s) s)
    (hb : ∀ s ∈ Ico (0 : ℝ) T, ‖u' s‖ ≤ K * ‖u s‖ + ε) {σ : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ T) :
    ‖u σ‖ ≤ (‖u 0‖ + ε) * Real.exp (K * T) := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (f' := u') (δ := ‖u 0‖) (K := K)
    (ε := ε) (a := 0) (b := T) hc.continuousOn (fun s _ => (hd s).hasDerivWithinAt) le_rfl hb σ
    ⟨h0, hσ⟩
  simp only [gronwallBound_of_K_ne_0 (by linarith : K ≠ 0), sub_zero] at h1
  have hK0 : 0 < K := by linarith
  have he : Real.exp (K * σ) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hσ hK0.le)
  have he1 : 1 ≤ Real.exp (K * σ) := Real.one_le_exp (by positivity)
  have h2 : ε / K * (Real.exp (K * σ) - 1) ≤ ε * Real.exp (K * T) := by
    have : ε / K ≤ ε := div_le_self hε hK
    calc _ ≤ ε * (Real.exp (K * σ) - 1) := mul_le_mul_of_nonneg_right this (by linarith)
      _ ≤ ε * Real.exp (K * T) := mul_le_mul_of_nonneg_left (by linarith) hε
  have h3 : ‖u 0‖ * Real.exp (K * σ) ≤ ‖u 0‖ * Real.exp (K * T) :=
    mul_le_mul_of_nonneg_left he (norm_nonneg _)
  linarith

lemma cexp_sub_le {a b : ℂ} {R : ℝ} (ha : a.re ≤ R) (hb : b.re ≤ R) :
    ‖Complex.exp a - Complex.exp b‖ ≤ Real.exp R * ‖a - b‖ :=
  (convex_halfSpace_re_le R).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Complex.exp)
    (f' := Complex.exp) (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by rw [Complex.norm_exp]; exact Real.exp_le_exp.2 hz) hb ha

/-! ## The difference of the fields -/

section

variable {𝒩 : CausticClass} {n n' : E3 → ℝ}

lemma fld_lip' (hn : 𝒩.mem n) (q q' : E3 × E3) :
    ‖fld n q - fld n q'‖ ≤ max 1 (cG 𝒩 1) * ‖q - q'‖ := by
  have h1 : ‖GF n q.1 - GF n q'.1‖ ≤ cG 𝒩 1 * ‖q.1 - q'.1‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun z _ => ((GF_smooth hn.nic).differentiable (by simp)) z) (fun z _ => DGF_norm hn z)
      (mem_univ _) (mem_univ _)
  show ‖(q.2, GF n q.1) - (q'.2, GF n q'.1)‖ ≤ _
  rw [Prod.mk_sub_mk, Prod.norm_def]
  have a1 : ‖q.1 - q'.1‖ ≤ ‖q - q'‖ := norm_fst_le (q - q')
  have a2 : ‖q.2 - q'.2‖ ≤ ‖q - q'‖ := norm_snd_le (q - q')
  refine max_le (a2.trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))) ?_
  exact h1.trans (mul_le_mul (le_max_right _ _) a1 (norm_nonneg _) (by positivity))

/-- Derivative bounds for `GF n' − GF n`; `A` is a `C^{K+1}` bound of `n' − n` -/
lemma GF_diff (hn : 𝒩.mem n) (hn' : 𝒩.mem n') (K : ℕ) {A : ℝ} (hA : CjBound (K + 1) (n' - n) A)
    {i : ℕ} (hi : i ≤ K) (x : E3) :
    ‖iteratedFDeriv ℝ i (fun y => GF n' y - GF n y) x‖ ≤ 2 ^ (K + 1) * (A * 𝒩.M (K + 1)) := by
  have hf : ContDiff ℝ ∞ (n' - n) := hn'.1.sub hn.1
  have hg : ∀ {m : E3 → ℝ}, ContDiff ℝ ∞ m → ContDiff ℝ ∞ (∇ m) := fun hm =>
    (toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.comp
      (hm.fderiv_right (m := ∞) (by exact_mod_cast le_top))
  have e : (fun y => GF n' y - GF n y) = fun y => (n' - n) y • ∇ n' y + n y • ∇ (n' - n) y := by
    funext y
    have hgrad : ∇ (n' - n) y = ∇ n' y - ∇ n y := by
      simp only [gradient]
      rw [fderiv_sub (hn'.nic.diff y) (hn.nic.diff y), map_sub]
    rw [GF, GF, hgrad, Pi.sub_apply, sub_smul, smul_sub]; abel
  rw [e]
  have h1 := iter_smul (c := n' - n) (f := ∇ n') hf (hg hn'.1) (K := K) (A := A)
    (B := 𝒩.M (K + 1)) (x := x) (fun j hj => hA j (by omega) x) (fun j hj => by
      rw [Travel.norm_iteratedFDeriv_grad (K := j) (hn'.1.of_le (by exact_mod_cast le_top)) x le_rfl]
      exact hn'.2.2.2.1 (K + 1) (j + 1) (by omega) x) hi
  have h2 := iter_smul (c := n) (f := ∇ (n' - n)) hn.1 (hg hf) (K := K) (A := 𝒩.M (K + 1))
    (B := A) (x := x) (fun j hj => hn.2.2.2.1 (K + 1) j (by omega) x) (fun j hj => by
      rw [Travel.norm_iteratedFDeriv_grad (K := j) (hf.of_le (by exact_mod_cast le_top)) x le_rfl]
      exact hA (j + 1) (by omega) x) hi
  have h3 := iter_add (f := fun y => (n' - n) y • ∇ n' y) (g := fun y => n y • ∇ (n' - n) y)
    (hf.smul (hg hn'.1)) (hn.1.smul (hg hf)) i x
  refine h3.trans ?_
  have e2 : (2 : ℝ) ^ (K + 1) * (A * 𝒩.M (K + 1)) =
      2 ^ K * (A * 𝒩.M (K + 1)) + 2 ^ K * (𝒩.M (K + 1) * A) := by ring
  rw [e2]; exact add_le_add h1 h2

lemma GF_diff0 (hn : 𝒩.mem n) (hn' : 𝒩.mem n') {A : ℝ} (hA : CjBound 1 (n' - n) A) (x : E3) :
    ‖GF n' x - GF n x‖ ≤ 2 * (A * 𝒩.M 1) := by
  have h := GF_diff hn hn' 0 hA (i := 0) le_rfl x
  rw [norm_iteratedFDeriv_zero] at h
  have h2 : (2 : ℝ) ^ (0 + 1) * (A * 𝒩.M (0 + 1)) = 2 * (A * 𝒩.M 1) := by norm_num
  rw [h2] at h; exact h

lemma DGF_diff (hn : 𝒩.mem n) (hn' : 𝒩.mem n') {A : ℝ} (hA : CjBound 2 (n' - n) A) (x : E3) :
    ‖fderiv ℝ (GF n') x - fderiv ℝ (GF n) x‖ ≤ 4 * (A * 𝒩.M 2) := by
  have h := GF_diff hn hn' 1 hA (i := 1) le_rfl x
  rw [norm_iteratedFDeriv_one] at h
  have e : fderiv ℝ (fun y => GF n' y - GF n y) x = fderiv ℝ (GF n') x - fderiv ℝ (GF n) x :=
    fderiv_fun_sub ((GF_smooth hn'.nic).differentiable (by simp) x)
      ((GF_smooth hn.nic).differentiable (by simp) x)
  have h2 : (2 : ℝ) ^ (1 + 1) * (A * 𝒩.M (1 + 1)) = 4 * (A * 𝒩.M 2) := by norm_num
  rw [e, h2] at h; exact h

lemma Hs_sub_le {n n' : E3 → ℝ} {x x' : E3} {B : ℝ}
    (h : ‖fderiv ℝ (GF n') x' - fderiv ℝ (GF n) x‖ ≤ B) : ‖Hs n' x' - Hs n x‖ ≤ 9 * B := by
  refine mat_norm_le ((norm_nonneg _).trans h) fun i j => ?_
  rw [Matrix.sub_apply, Hs, Hs, Matrix.of_apply, Matrix.of_apply, ← Complex.ofReal_sub,
    Complex.norm_real]
  have e : fderiv ℝ (GF n') x' (EuclideanSpace.single j 1) i -
      fderiv ℝ (GF n) x (EuclideanSpace.single j 1) i =
      ((fderiv ℝ (GF n') x' - fderiv ℝ (GF n) x) (EuclideanSpace.single j 1)) i := by simp
  rw [e]
  refine (PiLp.norm_apply_le _ i).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  rw [norm_sgl, norm_one, mul_one]; exact h

/-- The difference of the `W` -/
lemma Hs_diff (hn : 𝒩.mem n) (hn' : 𝒩.mem n') {A : ℝ} (hA : CjBound 2 (n' - n) A) (x x' : E3) :
    ‖Hs n' x' - Hs n x‖ ≤ 9 * (cG 𝒩 2 * ‖x' - x‖ + 4 * (A * 𝒩.M 2)) := by
  refine Hs_sub_le ?_
  have h1 := DGF_lip hn' x' x
  have h2 := DGF_diff hn hn' hA x
  have := norm_add_le (fderiv ℝ (GF n') x' - fderiv ℝ (GF n') x)
    (fderiv ℝ (GF n') x - fderiv ℝ (GF n) x)
  rw [sub_add_sub_cancel] at this
  linarith

/-! ## The difference of the trajectories -/

theorem traj_diff (hn : 𝒩.mem n) (hn' : 𝒩.mem n') {T ε : ℝ} (hε : ∀ x, ‖GF n' x - GF n x‖ ≤ ε)
    {z z' : ℝ → E3 × E3} (hz : IsTraj n z) (hz' : IsTraj n' z') {σ : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ T) :
    ‖z' σ - z σ‖ ≤ (‖z' 0 - z 0‖ + ε) * Real.exp (max 1 (cG 𝒩 1) * T) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0)
  refine gron2 (u := fun s => z' s - z s) (u' := fun s => fld n' (z' s) - fld n (z s))
    (le_max_left _ _) hε0 (fun s => (hz' s).sub (hz s)) (fun s _ => ?_) h0 hσ
  have h1 := fld_lip' hn' (z' s) (z s)
  have h2 : ‖fld n' (z s) - fld n (z s)‖ ≤ ε := by
    show ‖((z s).2, GF n' (z s).1) - ((z s).2, GF n (z s).1)‖ ≤ ε
    rw [Prod.mk_sub_mk, Prod.norm_def, sub_self, norm_zero]
    exact max_le hε0 (hε _)
  have := norm_add_le (fld n' (z' s) - fld n' (z s)) (fld n' (z s) - fld n (z s))
  rw [sub_add_sub_cancel] at this
  linarith

end

/-! ## The difference of the linear systems -/

section

variable {W W' : ℝ → Mt} {w : ℝ} {X Y X' Y' : ℝ → Mt}

theorem lin_diff (h : LinSys W w X Y) (h' : LinSys W' w X' Y') {T ε : ℝ} (hT : 0 ≤ T)
    (hW : ∀ σ, 0 ≤ σ → σ ≤ T → ‖W' σ - W σ‖ ≤ ε) {σ : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ T) :
    ‖X' σ - X σ‖ ≤ (‖Y' 0 - Y 0‖ + ε * eT w T) * Real.exp (max 1 w * T) ∧
    ‖Y' σ - Y σ‖ ≤ (‖Y' 0 - Y 0‖ + ε * eT w T) * Real.exp (max 1 w * T) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hW 0 le_rfl hT)
  have he := eT_ge w hT
  have hw0 := h.w_nonneg
  have hd : ∀ s, HasDerivAt (fun s => (X' s - X s, Y' s - Y s))
      (Y' s - Y s, W' s * X' s - W s * X s) s := fun s =>
    ((h'.dX s).sub (h.dX s)).prodMk ((h'.dY s).sub (h.dY s))
  have key := gron2 (u := fun s => (X' s - X s, Y' s - Y s))
    (u' := fun s => (Y' s - Y s, W' s * X' s - W s * X s)) (K := max 1 w) (ε := ε * eT w T) (T := T)
    (le_max_left _ _) (by positivity) hd (fun s hs => ?_) h0 hσ
  · have e0 : ‖((X' 0 - X 0, Y' 0 - Y 0) : Mt × Mt)‖ = ‖Y' 0 - Y 0‖ := by
      rw [Prod.norm_def, h.X0, h'.X0, sub_self, norm_zero]
      exact max_eq_right (norm_nonneg _)
    rw [e0] at key
    exact ⟨(norm_fst_le (X' σ - X σ, Y' σ - Y σ)).trans key,
      (norm_snd_le (X' σ - X σ, Y' σ - Y σ)).trans key⟩
  · have a1 : ‖X' s - X s‖ ≤ ‖((X' s - X s, Y' s - Y s) : Mt × Mt)‖ :=
      norm_fst_le (X' s - X s, Y' s - Y s)
    have a2 : ‖Y' s - Y s‖ ≤ ‖((X' s - X s, Y' s - Y s) : Mt × Mt)‖ :=
      norm_snd_le (X' s - X s, Y' s - Y s)
    have hX : ‖X s‖ ≤ eT w T := by
      refine (h.XY_bound hs.1).1.trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left hs.2.le (by positivity))) (by positivity)
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have := le_mul_of_one_le_left (norm_nonneg ((X' s - X s, Y' s - Y s) : Mt × Mt))
        (le_max_left 1 w)
      have h5 : 0 ≤ ε * eT w T := by positivity
      linarith
    · have e : W' s * X' s - W s * X s = W' s * (X' s - X s) + (W' s - W s) * X s := by
        rw [Matrix.mul_sub, Matrix.sub_mul]; abel
      rw [e]
      have t1 : ‖W' s * (X' s - X s)‖ ≤ max 1 w * ‖((X' s - X s, Y' s - Y s) : Mt × Mt)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul ((h'.bd s).trans (le_max_right _ _)) a1 (norm_nonneg _)
          (by positivity))
      have t2 : ‖(W' s - W s) * X s‖ ≤ ε * eT w T :=
        (norm_mul_le _ _).trans (mul_le_mul (hW s hs.1 hs.2.le) hX (norm_nonneg _) hε0)
      exact (norm_add_le _ _).trans (add_le_add t1 t2)

lemma Mm_diff (h : LinSys W w X Y) (h' : LinSys W' w X' Y') (σ : ℝ) {E d : ℝ} (hE : ‖Y σ‖ ≤ E)
    (hE' : ‖Y' σ‖ ≤ E) (hX : ‖X' σ - X σ‖ ≤ d) (hY : ‖Y' σ - Y σ‖ ≤ d) :
    ‖Mm X' Y' σ - Mm X Y σ‖ ≤ (E + E ^ 3) * d := by
  have e1 : (X σ)⁻¹ * (X σ - X' σ) * (X' σ)⁻¹ = (X' σ)⁻¹ - (X σ)⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h.Xinv_mul, Matrix.one_mul, Matrix.mul_assoc, h'.X_mul_inv,
      Matrix.mul_one]
  have e : Mm X' Y' σ - Mm X Y σ = (Y' σ - Y σ) * (X' σ)⁻¹ +
      Y σ * ((X σ)⁻¹ * (X σ - X' σ) * (X' σ)⁻¹) := by
    rw [e1, Mm, Mm, Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  have i1 := h.Xinv_norm σ
  have i2 := h'.Xinv_norm σ
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hX
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  have t1 : ‖(Y' σ - Y σ) * (X' σ)⁻¹‖ ≤ d * E :=
    (norm_mul_le _ _).trans (mul_le_mul hY (i2.trans hE') (norm_nonneg _) hd0)
  have t3 : ‖(X σ)⁻¹ * (X σ - X' σ)‖ ≤ E * d :=
    (norm_mul_le _ _).trans (mul_le_mul (i1.trans hE) (by rw [norm_sub_rev]; exact hX)
      (norm_nonneg _) hE0)
  have t4 : ‖(X σ)⁻¹ * (X σ - X' σ) * (X' σ)⁻¹‖ ≤ E * d * E :=
    (norm_mul_le _ _).trans (mul_le_mul t3 (i2.trans hE') (norm_nonneg _) (by positivity))
  have t2 : ‖Y σ * ((X σ)⁻¹ * (X σ - X' σ) * (X' σ)⁻¹)‖ ≤ E * (E * d * E) :=
    (norm_mul_le _ _).trans (mul_le_mul hE t4 (norm_nonneg _) hE0)
  calc _ ≤ ‖(Y' σ - Y σ) * (X' σ)⁻¹‖ + ‖Y σ * ((X σ)⁻¹ * (X σ - X' σ) * (X' σ)⁻¹)‖ := norm_add_le _ _
    _ ≤ d * E + E * (E * d * E) := add_le_add t1 t2
    _ = _ := by ring

lemma LinSys.Mcont (h : LinSys W w X Y) : Continuous (Mm X Y) :=
  continuous_iff_continuousAt.2 fun σ => (h.M_deriv σ).continuousAt

lemma LinSys.trcont (h : LinSys W w X Y) : Continuous fun s => (Mm X Y s).trace := by
  have := h.Mcont
  unfold Matrix.trace
  exact continuous_finsetSum _ fun i _ => (this.matrix_elem i i)

lemma AA_diff (h : LinSys W w X Y) (h' : LinSys W' w X' Y') {σ E d : ℝ} (h0 : 0 ≤ σ)
    (hM : ∀ s, 0 ≤ s → s ≤ σ → ‖Mm X Y s‖ ≤ E) (hM' : ∀ s, 0 ≤ s → s ≤ σ → ‖Mm X' Y' s‖ ≤ E)
    (hd : ∀ s, 0 ≤ s → s ≤ σ → ‖Mm X' Y' s - Mm X Y s‖ ≤ d) :
    ‖AA X' Y' σ - AA X Y σ‖ ≤ Real.exp (3 / 2 * E * σ) * (3 / 2 * d * σ) := by
  have c1 := h.trcont
  have c2 := h'.trcont
  have a5 : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
  have hre : ∀ {X Y : ℝ → Mt}, (∀ s, 0 ≤ s → s ≤ σ → ‖Mm X Y s‖ ≤ E) →
      ((-(1 / 2 : ℂ)) * ∫ s in (0:ℝ)..σ, (Mm X Y s).trace).re ≤ 3 / 2 * E * σ := by
    intro X Y hb
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := σ)
      (f := fun s => (Mm X Y s).trace) (C := 3 * E) (fun s hs => by
        rw [uIoc_of_le h0] at hs
        exact (trace_le _).trans (mul_le_mul_of_nonneg_left (hb s hs.1.le hs.2) (by norm_num)))
    rw [sub_zero, abs_of_nonneg h0] at h2
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, a5]; linarith
  have h3 := cexp_sub_le (hre hM') (hre hM)
  rw [AA, AA]
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [← mul_sub, ← intervalIntegral.integral_sub (c2.intervalIntegrable _ _) (c1.intervalIntegrable _ _),
    norm_mul, a5]
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := σ)
    (f := fun s => (Mm X' Y' s).trace - (Mm X Y s).trace) (C := 3 * d) (fun s hs => by
      rw [uIoc_of_le h0] at hs
      rw [← Matrix.trace_sub]
      exact (trace_le _).trans (mul_le_mul_of_nonneg_left (hd s hs.1.le hs.2) (by norm_num)))
  rw [sub_zero, abs_of_nonneg h0] at h4
  linarith

end

/-! ## The first variation -/

section

variable {𝒩 : CausticClass} {n n' : E3 → ℝ} {a b : E3}

/-- The first-order Taylor remainder of `n²/2` -/
lemma taylor1 (hn : 𝒩.mem n) (x0 y : E3) :
    |n (x0 + y) ^ 2 / 2 - n x0 ^ 2 / 2 - ⟪GF n x0, y⟫| ≤ cG 𝒩 1 * ‖y‖ ^ 2 := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x0 + t • y) y t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const y).const_add x0
  have hq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => n (x0 + t • y) ^ 2 / 2) ⟪GF n (x0 + t • y), y⟫ t :=
    fun t => by
    rw [← GF_grad hn]
    exact (((sq_smooth hn).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t (hl t)
  have hK0 : 0 ≤ cG 𝒩 1 * ‖y‖ ^ 2 := mul_nonneg (cG_nonneg _ _) (by positivity)
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => n (x0 + t • y) ^ 2 / 2 - t * ⟪GF n x0, y⟫)
    (f' := fun t => ⟪GF n (x0 + t • y), y⟫ - 1 * ⟪GF n x0, y⟫) (a := 0) (b := 1)
    (C := cG 𝒩 1 * ‖y‖ ^ 2)
    (fun s _ => ((hq s).sub ((hasDerivAt_id s).mul_const _)).hasDerivWithinAt) (fun s hs => ?_) 1
    ⟨zero_le_one, le_rfl⟩
  · simp only [one_smul, zero_smul, add_zero, Real.norm_eq_abs, zero_mul, sub_zero, one_mul,
      mul_one] at h1
    have e : n (x0 + y) ^ 2 / 2 - n x0 ^ 2 / 2 - ⟪GF n x0, y⟫ =
        n (x0 + y) ^ 2 / 2 - ⟪GF n x0, y⟫ - n x0 ^ 2 / 2 := by ring
    rw [e]; exact h1
  · rw [one_mul, ← inner_sub_left, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h2 : ‖GF n (x0 + s • y) - GF n x0‖ ≤ cG 𝒩 1 * ‖x0 + s • y - x0‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ => ((GF_smooth hn.nic).differentiable (by simp)) z) (fun z _ => DGF_norm hn z)
        (mem_univ _) (mem_univ _)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at h2
    have h3 : cG 𝒩 1 * (s * ‖y‖) ≤ cG 𝒩 1 * ‖y‖ :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hs.2.le) (cG_nonneg _ _)
    calc _ ≤ (cG 𝒩 1 * ‖y‖) * ‖y‖ := mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg _)
      _ = _ := by ring

/-- **The first variation** -/
theorem action_var (𝒩 : CausticClass) {T : ℝ} (hT : 0 ≤ T) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n n', 𝒩.mem n →
    𝒩.mem n' → ∀ a b, St a b → ∀ A, CjBound 1 (n' - n) A → ∀ σ, 0 ≤ σ → σ ≤ T →
      |SS (traj n' (a, b)) σ - SS (traj n (a, b)) σ +
        ⟪(traj n' (a, b) σ).2, (traj n (a, b) σ).1 - (traj n' (a, b) σ).1⟫ -
        ∫ s in (0:ℝ)..σ, n (traj n (a, b) s).1 * (n' - n) (traj n (a, b) s).1| ≤ C * A ^ 2 := by
  have hcg := cG_nonneg 𝒩 1
  refine ⟨T * ((1 / 2 + cG 𝒩 1) * (2 * 𝒩.M 1 * Real.exp (max 1 (cG 𝒩 1) * T)) ^ 2 + 1 / 2),
    by positivity, ?_⟩
  intro n n' hn hn' a b h A hA σ h0 hσ
  have hz := (traj_spec hn.nic (a, b)).1
  have hz' := (traj_spec hn'.nic (a, b)).1
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)
  have hfA : ∀ x, |n' x - n x| ≤ A := fun x => by
    have := hA 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Pi.sub_apply] at this
  -- the difference of the trajectories
  have hdz : ∀ s, 0 ≤ s → s ≤ T → ‖traj n' (a, b) s - traj n (a, b) s‖ ≤
      2 * 𝒩.M 1 * Real.exp (max 1 (cG 𝒩 1) * T) * A := fun s hs0 hsT => by
    have := traj_diff hn hn' (T := T) (fun x => GF_diff0 hn hn' hA x) hz hz' hs0 hsT
    rw [(traj_spec hn.nic (a, b)).2, (traj_spec hn'.nic (a, b)).2, sub_self, norm_zero, zero_add]
      at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hcS : ∀ {m : E3 → ℝ} {z : ℝ → E3 × E3}, IsTraj m z → ∀ s,
      HasDerivAt (SS z) (‖(z s).2‖ ^ 2) s := fun {m z} hz s => by
    have hc : Continuous fun s => ‖(z s).2‖ ^ 2 := (hz.cont.snd.norm).pow 2
    exact (hc.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hci : Continuous fun s => n (traj n (a, b) s).1 * (n' - n) (traj n (a, b) s).1 :=
    (hn.nic.cont.comp hz.cont.fst).mul ((hn'.nic.cont.sub hn.nic.cont).comp hz.cont.fst)
  have hd : ∀ s, HasDerivAt (fun s => SS (traj n' (a, b)) s - SS (traj n (a, b)) s +
      ⟪(traj n' (a, b) s).2, (traj n (a, b) s).1 - (traj n' (a, b) s).1⟫ -
      ∫ r in (0:ℝ)..s, n (traj n (a, b) r).1 * (n' - n) (traj n (a, b) r).1)
      (‖(traj n' (a, b) s).2‖ ^ 2 - ‖(traj n (a, b) s).2‖ ^ 2 +
        (⟪(traj n' (a, b) s).2, (traj n (a, b) s).2 - (traj n' (a, b) s).2⟫ +
          ⟪GF n' (traj n' (a, b) s).1, (traj n (a, b) s).1 - (traj n' (a, b) s).1⟫) -
        n (traj n (a, b) s).1 * (n' - n) (traj n (a, b) s).1) s := fun s =>
    (((hcS hz' s).sub (hcS hz s)).add ((hz'.d2 s).inner ℝ ((hz.d1 s).sub (hz'.d1 s)))).sub
      (hci.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hbd : ∀ s ∈ Ico (0:ℝ) T, ‖‖(traj n' (a, b) s).2‖ ^ 2 - ‖(traj n (a, b) s).2‖ ^ 2 +
        (⟪(traj n' (a, b) s).2, (traj n (a, b) s).2 - (traj n' (a, b) s).2⟫ +
          ⟪GF n' (traj n' (a, b) s).1, (traj n (a, b) s).1 - (traj n' (a, b) s).1⟫) -
        n (traj n (a, b) s).1 * (n' - n) (traj n (a, b) s).1‖ ≤
      ((1 / 2 + cG 𝒩 1) * (2 * 𝒩.M 1 * Real.exp (max 1 (cG 𝒩 1) * T)) ^ 2 + 1 / 2) * A ^ 2 := by
    intro s hs
    obtain ⟨x, hx⟩ : ∃ x, x = (traj n (a, b) s).1 := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = (traj n (a, b) s).2 := ⟨_, rfl⟩
    obtain ⟨x', hx'⟩ : ∃ x', x' = (traj n' (a, b) s).1 := ⟨_, rfl⟩
    obtain ⟨p', hp'⟩ : ∃ p', p' = (traj n' (a, b) s).2 := ⟨_, rfl⟩
    have en : ‖p‖ = n x := by rw [hp, hx]; exact h.energy hn s
    have en' : ‖p'‖ = n' x' := by rw [hp', hx']; exact h.energy hn' s
    have hdz' := hdz s hs.1 hs.2.le
    have d1 : ‖x - x'‖ ≤ 2 * 𝒩.M 1 * Real.exp (max 1 (cG 𝒩 1) * T) * A := by
      rw [hx, hx', norm_sub_rev]
      exact (norm_fst_le (traj n' (a, b) s - traj n (a, b) s)).trans hdz'
    have d2 : ‖p - p'‖ ≤ 2 * 𝒩.M 1 * Real.exp (max 1 (cG 𝒩 1) * T) * A := by
      rw [hp, hp', norm_sub_rev]
      exact (norm_snd_le (traj n' (a, b) s - traj n (a, b) s)).trans hdz'
    rw [← hx, ← hp, ← hx', ← hp']
    have tay := taylor1 hn' x' (x - x')
    rw [add_sub_cancel] at tay
    have e1 : ⟪p', p - p'⟫ = ⟪p, p'⟫ - ‖p'‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    have e2 : ‖p - p'‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, p'⟫ + ‖p'‖ ^ 2 := norm_sub_sq_real p p'
    have hf := hfA x
    have hD0 : 0 ≤ 2 * 𝒩.M 1 * Real.exp (max 1 (cG 𝒩 1) * T) * A :=
      (norm_nonneg _).trans d1
    have s1 : ‖x - x'‖ ^ 2 ≤ (2 * 𝒩.M 1 * Real.exp (max 1 (cG 𝒩 1) * T) * A) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) d1 2
    have s2 : ‖p - p'‖ ^ 2 ≤ (2 * 𝒩.M 1 * Real.exp (max 1 (cG 𝒩 1) * T) * A) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) d2 2
    have s3 : (n' x - n x) ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hf 2
    have key : ‖p'‖ ^ 2 - ‖p‖ ^ 2 + (⟪p', p - p'⟫ + ⟪GF n' x', x - x'⟫) -
        n x * (n' - n) x = -(1 / 2) * ‖p - p'‖ ^ 2 -
        (n' x ^ 2 / 2 - n' x' ^ 2 / 2 - ⟪GF n' x', x - x'⟫) + (n' x - n x) ^ 2 / 2 := by
      rw [e1, e2, en, en', Pi.sub_apply]; ring
    rw [key, Real.norm_eq_abs]
    have t3 := mul_le_mul_of_nonneg_left s1 hcg
    rw [abs_le] at tay ⊢
    constructor <;> nlinarith [sq_nonneg ‖p - p'‖, sq_nonneg (n' x - n x), tay.1, tay.2]
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := T)
    (fun s _ => (hd s).hasDerivWithinAt) hbd σ ⟨h0, hσ⟩
  simp only [SS, intervalIntegral.integral_same, sub_self, zero_add, sub_zero, Real.norm_eq_abs]
    at h1
  have e0 : ⟪(traj n' (a, b) 0).2, (traj n (a, b) 0).1 - (traj n' (a, b) 0).1⟫ = 0 := by
    rw [(traj_spec hn.nic (a, b)).2, (traj_spec hn'.nic (a, b)).2, sub_self, inner_zero_right]
  rw [e0, sub_zero] at h1
  refine h1.trans ?_
  have hc0 : 0 ≤ ((1 / 2 + cG 𝒩 1) * (2 * 𝒩.M 1 * Real.exp (max 1 (cG 𝒩 1) * T)) ^ 2 + 1 / 2) *
      A ^ 2 := by positivity
  calc _ ≤ ((1 / 2 + cG 𝒩 1) * (2 * 𝒩.M 1 * Real.exp (max 1 (cG 𝒩 1) * T)) ^ 2 + 1 / 2) * A ^ 2 * T :=
        mul_le_mul_of_nonneg_left hσ hc0
    _ = _ := by ring

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.traj_diff
#print axioms PaperVerify.IM3.lin_diff
#print axioms PaperVerify.IM3.Mm_diff
#print axioms PaperVerify.IM3.AA_diff
#print axioms PaperVerify.IM3.Hs_diff
#print axioms PaperVerify.IM3.action_var
