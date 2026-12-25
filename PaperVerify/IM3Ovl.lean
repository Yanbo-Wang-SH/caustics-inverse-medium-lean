import PaperVerify.IM3Cmp

/-!
# Overlap integrals of the test packet and the truncated wave packet (outside the window)

`I(σ) = ∫ pk k y q N · χ_σψ_σ dx`:
* `ovl_abs`: `|I(σ)| ≤ C k^{−3/2} e^{−ck|y−x(σ)|²}`;
* `ovl_osc`: `|p(σ) + q| · |I(σ)| ≤ C k^{−2} e^{−ck|y−x(σ)|²}` (one integration by parts in `x`).
The momentum of the test packet is `q`, so the difference of the momenta is `p(σ) + q`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## Elementary inequalities -/

lemma t_exp {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    t * Real.exp (-(c * t ^ 2 / 2)) ≤ 1 + 2 / c := by
  have h1 : 1 + c * t ^ 2 / 2 ≤ Real.exp (c * t ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (c * t ^ 2 / 2)]
  have ha := div_pos (by norm_num : (0 : ℝ) < 2) hc
  have hb : 0 ≤ c * t ^ 2 / 2 := by positivity
  have h2 : t ≤ (1 + 2 / c) * (1 + c * t ^ 2 / 2) := by
    have e : (1 + 2 / c) * (1 + c * t ^ 2 / 2) = 1 + 2 / c + c * t ^ 2 / 2 + t ^ 2 := by
      field_simp; ring
    rw [e]; nlinarith [sq_nonneg (t - 1)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

lemma env_le {c a b d : ℝ} (hc : 0 ≤ c) (hd : d ≤ a + b) (hd0 : 0 ≤ d) :
    Real.exp (-(c * (a ^ 2 + b ^ 2))) ≤ Real.exp (-(c / 2 * a ^ 2)) * Real.exp (-(c / 4 * d ^ 2)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : d ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (a - b), pow_le_pow_left₀ hd0 hd 2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_nonneg hc (sq_nonneg b)]

lemma kexp {c k a b : ℝ} (hc : 0 < c) (hk : 0 < k) (ha : 0 ≤ a) :
    k * a * Real.exp (-(c * k * (a ^ 2 + b ^ 2))) ≤
      (1 + 2 / c) * Real.sqrt k * Real.exp (-(c * k / 2 * (a ^ 2 + b ^ 2))) := by
  have hs0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have hss : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
  have h1 := t_exp hc (t := Real.sqrt k * a) (by positivity)
  have e1 : Real.exp (-(c * k * (a ^ 2 + b ^ 2))) = Real.exp (-(c * (Real.sqrt k * a) ^ 2 / 2)) *
      Real.exp (-(c * k / 2 * (a ^ 2 + b ^ 2))) * Real.exp (-(c * k * b ^ 2 / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [mul_pow, hss]; ring
  have e2 : k * a = Real.sqrt k * (Real.sqrt k * a) := by
    rw [← mul_assoc, ← pow_two, hss]
  have h3 : Real.exp (-(c * k * b ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ c * k * b ^ 2 / 2 := by positivity
    linarith)
  have hE := (Real.exp_pos (-(c * k / 2 * (a ^ 2 + b ^ 2)))).le
  rw [e1, e2]
  calc Real.sqrt k * (Real.sqrt k * a) * (Real.exp (-(c * (Real.sqrt k * a) ^ 2 / 2)) *
        Real.exp (-(c * k / 2 * (a ^ 2 + b ^ 2))) * Real.exp (-(c * k * b ^ 2 / 2))) =
      Real.sqrt k * (Real.sqrt k * a * Real.exp (-(c * (Real.sqrt k * a) ^ 2 / 2))) *
        Real.exp (-(c * k / 2 * (a ^ 2 + b ^ 2))) * Real.exp (-(c * k * b ^ 2 / 2)) := by ring
    _ ≤ Real.sqrt k * (1 + 2 / c) * Real.exp (-(c * k / 2 * (a ^ 2 + b ^ 2))) * 1 := by
        gcongr
    _ = _ := by ring

lemma rpow32 {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    (Real.pi / (c * k)) ^ ((3 : ℝ) / 2) =
      (Real.pi / c) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) := by
  have e1 : Real.pi / (c * k) = Real.pi / c * k⁻¹ := by field_simp
  have e2 : k ^ ((3 : ℝ) / 2) = k * Real.sqrt k := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_one]
  rw [e1, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hk.le, e2, mul_inv]

lemma fd_mul {f g : E3 → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x v : E3) :
    fderiv ℝ (fun y => f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-! ## The envelope -/

/-- The integral of `e^{−c(|x−y|² + |x−x₀|²)}` -/
lemma env_int {c : ℝ} (hc : 0 < c) (y x0 : E3) :
    Integrable (fun x : E3 => Real.exp (-(c * (‖x - y‖ ^ 2 + ‖x - x0‖ ^ 2)))) ∧
    ∫ x : E3, Real.exp (-(c * (‖x - y‖ ^ 2 + ‖x - x0‖ ^ 2))) ≤
      (Real.pi / (c / 2)) ^ ((3 : ℝ) / 2) * Real.exp (-(c / 4 * ‖y - x0‖ ^ 2)) := by
  obtain ⟨g1, g2⟩ := gauss_space (by positivity : 0 < c / 2) y
  have hpt : ∀ x : E3, Real.exp (-(c * (‖x - y‖ ^ 2 + ‖x - x0‖ ^ 2))) ≤
      Real.exp (-(c / 2 * ‖x - y‖ ^ 2)) * Real.exp (-(c / 4 * ‖y - x0‖ ^ 2)) := fun x => by
    refine env_le hc.le ?_ (norm_nonneg _)
    have := norm_sub_le (x - x0) (x - y)
    rw [sub_sub_sub_cancel_left] at this
    linarith
  have hi : Integrable (fun x : E3 => Real.exp (-(c * (‖x - y‖ ^ 2 + ‖x - x0‖ ^ 2)))) := by
    refine (g1.mul_const (Real.exp (-(c / 4 * ‖y - x0‖ ^ 2)))).mono'
      (by fun_prop : Continuous fun x : E3 =>
        Real.exp (-(c * (‖x - y‖ ^ 2 + ‖x - x0‖ ^ 2)))).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt x
  refine ⟨hi, ?_⟩
  have := integral_mono hi (g1.mul_const (Real.exp (-(c / 4 * ‖y - x0‖ ^ 2)))) hpt
  rwa [integral_mul_const, g2] at this

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a b : E3} {X Y : ℝ → Mt}

/-- Pointwise bound for the integrand -/
lemma ovl_pt {z : ℝ → E3 × E3} {k σ : ℝ} (hk : 0 ≤ k) {y q : E3} {N : Mt} {C₀ c₁ : ℝ}
    (hc₁ : c₁ ≤ 1 / 2) (hC₀ : 0 ≤ C₀)
    (hψ : ∀ x, ‖wps k z X Y σ x‖ ≤ C₀ * Real.exp (-(c₁ * k * ‖x - (z σ).1‖ ^ 2)))
    (hNp : ∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im)
    (x : E3) :
    ‖pk k y q N x‖ ≤ Real.exp (-(c₁ * k * ‖x - y‖ ^ 2)) ∧
    ‖gp k 1 0 y q N x‖ ≤ Real.exp (-(c₁ * k * ‖x - y‖ ^ 2)) ∧
    ‖bm k z X Y σ x‖ ≤ C₀ * Real.exp (-(c₁ * k * ‖x - (z σ).1‖ ^ 2)) := by
  have h0 : Real.exp (-(1 / 2 * k * ‖x - y‖ ^ 2)) ≤ Real.exp (-(c₁ * k * ‖x - y‖ ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have : c₁ * (k * ‖x - y‖ ^ 2) ≤ 1 / 2 * (k * ‖x - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hc₁ (by positivity)
    linarith
  refine ⟨(pk_norm_le hk y q hNp x).trans h0, ?_, ?_⟩
  · rw [norm_gp, norm_one, one_mul]
    refine le_trans (Real.exp_le_exp.2 ?_) h0
    have := mul_le_mul_of_nonneg_left (qf_im_of_pos hNp (x - y)) hk
    linarith
  · rw [bm, norm_mul]
    calc _ ≤ 1 * ‖wps k z X Y σ x‖ :=
          mul_le_mul_of_nonneg_right (chc_norm_le _ _) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hψ x

/-- The bound after integration by parts -/
lemma ovl_ibp {z : ℝ → E3 × E3} {k σ : ℝ} (hk : 1 ≤ k) {y q : E3} {N : Mt} {B C₀ c₁ E w₁ : ℝ}
    (hB : 0 ≤ B)
    (hBd : ∀ x0 x : E3, ‖fderiv ℝ (chc x0) x‖ ≤ B ∧ ‖Δ (chc x0) x‖ ≤ B ∧ ‖fderiv ℝ ch x‖ ≤ B)
    (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 2) (hC₀ : 0 ≤ C₀)
    (hψ : ∀ x, ‖wps k z X Y σ x‖ ≤ C₀ * Real.exp (-(c₁ * k * ‖x - (z σ).1‖ ^ 2)))
    (hE : ‖Mm X Y σ‖ ≤ E)
    (hNp : ∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im)
    (hNn : ‖N‖ ≤ w₁) :
    k * ‖(z σ).2 + q‖ ^ 2 * ‖∫ x, pk k y q N x * bm k z X Y σ x‖ ≤
      ‖(z σ).2 + q‖ * ((2 * B * C₀ + C₀ * (E + w₁) * (1 + 2 / c₁)) * Real.sqrt k) *
        ∫ x, Real.exp (-(c₁ * k / 2 * (‖x - y‖ ^ 2 + ‖x - (z σ).1‖ ^ 2))) := by
  have hk0 : 0 < k := by linarith
  have hs1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE
  have hw0 : 0 ≤ w₁ := (norm_nonneg _).trans hNn
  obtain ⟨e, he⟩ : ∃ e, e = (z σ).2 + q := ⟨_, rfl⟩
  rw [← he]
  have hpS : ContDiff ℝ ∞ (pk k y q N) := (chc_smooth y).mul (gp_smooth k 1 0 y q N)
  have hbS : ContDiff ℝ ∞ (bm k z X Y σ) := (chc_smooth _).mul (wps_smooth k z X Y σ)
  have hbs : HasCompactSupport (bm k z X Y σ) := (bm_Sr k z X Y σ).cs
  have hpd : Differentiable ℝ (pk k y q N) := hpS.differentiable (by simp)
  have hbd : Differentiable ℝ (bm k z X Y σ) := hbS.differentiable (by simp)
  have cfp : Continuous fun x => fderiv ℝ (pk k y q N) x e :=
    (hpS.continuous_fderiv (by simp)).clm_apply continuous_const
  have cfb : Continuous fun x => fderiv ℝ (bm k z X Y σ) x e :=
    (hbS.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable fun x => pk k y q N x * fderiv ℝ (bm k z X Y σ) x e :=
    (hpS.continuous.mul cfb).integrable_of_hasCompactSupport
      ((hbs.fderiv_apply (𝕜 := ℝ) e).mul_left)
  have i2 : Integrable fun x => fderiv ℝ (pk k y q N) x e * bm k z X Y σ x :=
    (cfp.mul hbS.continuous).integrable_of_hasCompactSupport hbs.mul_left
  have iP : Integrable fun x => pk k y q N x * bm k z X Y σ x :=
    (hpS.continuous.mul hbS.continuous).integrable_of_hasCompactSupport hbs.mul_left
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
    (f := pk k y q N) (g := bm k z X Y σ) (v := e) i2 i1 iP (fun x _ => hpd x) (fun x _ => hbd x)
  -- the remainder
  have iR : Integrable fun x => pk k y q N x * fderiv ℝ (bm k z X Y σ) x e +
      fderiv ℝ (pk k y q N) x e * bm k z X Y σ x -
      Complex.I * k * ((‖e‖ ^ 2 : ℝ) : ℂ) * (pk k y q N x * bm k z X Y σ x) :=
    (i1.add i2).sub (iP.const_mul _)
  have hR : ∫ x, (pk k y q N x * fderiv ℝ (bm k z X Y σ) x e +
      fderiv ℝ (pk k y q N) x e * bm k z X Y σ x -
      Complex.I * k * ((‖e‖ ^ 2 : ℝ) : ℂ) * (pk k y q N x * bm k z X Y σ x)) =
      -(Complex.I * k * ((‖e‖ ^ 2 : ℝ) : ℂ) * ∫ x, pk k y q N x * bm k z X Y σ x) := by
    have i12 : Integrable fun x => pk k y q N x * fderiv ℝ (bm k z X Y σ) x e +
        fderiv ℝ (pk k y q N) x e * bm k z X Y σ x := i1.add i2
    have icP : Integrable fun x => Complex.I * k * ((‖e‖ ^ 2 : ℝ) : ℂ) *
        (pk k y q N x * bm k z X Y σ x) := iP.const_mul _
    rw [integral_sub i12 icP, integral_add i1 i2, ibp, integral_const_mul]
    ring
  -- pointwise
  have hdot : (∑ i, (((z σ).2 i : ℝ) : ℂ) * ((e i : ℝ) : ℂ)) + ∑ i, ((q i : ℝ) : ℂ) * ((e i : ℝ) : ℂ) =
      ((‖e‖ ^ 2 : ℝ) : ℂ) := by
    rw [dot_c, dot_c, ← Complex.ofReal_add, ← inner_add_left, ← he, real_inner_self_eq_norm_sq]
  have env_int' := (env_int (by positivity : 0 < c₁ * k / 2) y (z σ).1).1
  have hpt : ∀ x, ‖pk k y q N x * fderiv ℝ (bm k z X Y σ) x e +
      fderiv ℝ (pk k y q N) x e * bm k z X Y σ x -
      Complex.I * k * ((‖e‖ ^ 2 : ℝ) : ℂ) * (pk k y q N x * bm k z X Y σ x)‖ ≤
      ‖e‖ * ((2 * B * C₀ + C₀ * (E + w₁) * (1 + 2 / c₁)) * Real.sqrt k) *
        Real.exp (-(c₁ * k / 2 * (‖x - y‖ ^ 2 + ‖x - (z σ).1‖ ^ 2))) := by
    intro x
    obtain ⟨p1, p2, p3⟩ := ovl_pt (X := X) (Y := Y) (z := z) (σ := σ) hk0.le (q := q) hc₁' hC₀ hψ hNp x
    have fb : fderiv ℝ (bm k z X Y σ) x e = fderiv ℝ (chc (z σ).1) x e * wps k z X Y σ x +
        chc (z σ).1 x * (wps k z X Y σ x * (Complex.I * k *
          ((∑ i, (((z σ).2 i : ℝ) : ℂ) * ((e i : ℝ) : ℂ)) +
            (bf (Mm X Y σ) e (x - (z σ).1) + bf (Mm X Y σ) (x - (z σ).1) e) / 2))) := by
      have h1 := fd_mul ((chc_smooth (z σ).1).differentiable (by simp))
        ((wps_smooth k z X Y σ).differentiable (by simp)) x e
      have h2 : fderiv ℝ (wps k z X Y σ) x e = _ := gp_fderiv k _ _ _ _ _ x e
      rw [h2] at h1
      exact h1
    have fp : fderiv ℝ (pk k y q N) x e = fderiv ℝ (chc y) x e * gp k 1 0 y q N x +
        chc y x * (gp k 1 0 y q N x * (Complex.I * k *
          ((∑ i, ((q i : ℝ) : ℂ) * ((e i : ℝ) : ℂ)) +
            (bf N e (x - y) + bf N (x - y) e) / 2))) := by
      have h1 := fd_mul ((chc_smooth y).differentiable (by simp))
        ((gp_smooth k 1 0 y q N).differentiable (by simp)) x e
      rw [gp_fderiv] at h1
      exact h1
    have key : pk k y q N x * fderiv ℝ (bm k z X Y σ) x e +
        fderiv ℝ (pk k y q N) x e * bm k z X Y σ x -
        Complex.I * k * ((‖e‖ ^ 2 : ℝ) : ℂ) * (pk k y q N x * bm k z X Y σ x) =
        pk k y q N x * (fderiv ℝ (chc (z σ).1) x e * wps k z X Y σ x) +
        fderiv ℝ (chc y) x e * gp k 1 0 y q N x * bm k z X Y σ x +
        pk k y q N x * bm k z X Y σ x * (Complex.I * k *
          ((bf (Mm X Y σ) e (x - (z σ).1) + bf (Mm X Y σ) (x - (z σ).1) e) / 2 +
            (bf N e (x - y) + bf N (x - y) e) / 2)) := by
      rw [fb, fp]
      simp only [pk, bm]
      linear_combination (chc y x * gp k 1 0 y q N x * (chc (z σ).1 x * wps k z X Y σ x) *
        Complex.I * k) * hdot
    rw [key]
    obtain ⟨b1, -, -⟩ := hBd (z σ).1 x
    obtain ⟨b1', -, -⟩ := hBd y x
    have d1 : ‖fderiv ℝ (chc (z σ).1) x e‖ ≤ B * ‖e‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right b1 (norm_nonneg _))
    have d2 : ‖fderiv ℝ (chc y) x e‖ ≤ B * ‖e‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right b1' (norm_nonneg _))
    have hψx := hψ x
    obtain ⟨ra, hra⟩ : ∃ ra, ra = ‖x - y‖ := ⟨_, rfl⟩
    obtain ⟨rb, hrb⟩ : ∃ rb, rb = ‖x - (z σ).1‖ := ⟨_, rfl⟩
    have hra0 : 0 ≤ ra := by rw [hra]; exact norm_nonneg _
    have hrb0 : 0 ≤ rb := by rw [hrb]; exact norm_nonneg _
    rw [← hra] at p1 p2 ⊢
    rw [← hrb] at p3 hψx ⊢
    have hG : Real.exp (-(c₁ * k * ra ^ 2)) * Real.exp (-(c₁ * k * rb ^ 2)) =
        Real.exp (-(c₁ * k * (ra ^ 2 + rb ^ 2))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hG2 : Real.exp (-(c₁ * k * (ra ^ 2 + rb ^ 2))) ≤
        Real.exp (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2))) := by
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ c₁ * k * (ra ^ 2 + rb ^ 2) := by positivity
      linarith
    have hen := norm_nonneg e
    have hEv := (Real.exp_pos (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2)))).le
    -- three terms
    have t1 : ‖pk k y q N x * (fderiv ℝ (chc (z σ).1) x e * wps k z X Y σ x)‖ ≤
        B * C₀ * ‖e‖ * Real.exp (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2))) := by
      rw [norm_mul, norm_mul]
      calc _ ≤ Real.exp (-(c₁ * k * ra ^ 2)) * (B * ‖e‖ * (C₀ * Real.exp (-(c₁ * k * rb ^ 2)))) := by
            gcongr
        _ = B * C₀ * ‖e‖ * (Real.exp (-(c₁ * k * ra ^ 2)) * Real.exp (-(c₁ * k * rb ^ 2))) := by ring
        _ ≤ _ := by rw [hG]; exact mul_le_mul_of_nonneg_left hG2 (by positivity)
    have t2 : ‖fderiv ℝ (chc y) x e * gp k 1 0 y q N x * bm k z X Y σ x‖ ≤
        B * C₀ * ‖e‖ * Real.exp (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2))) := by
      rw [norm_mul, norm_mul]
      calc _ ≤ B * ‖e‖ * Real.exp (-(c₁ * k * ra ^ 2)) * (C₀ * Real.exp (-(c₁ * k * rb ^ 2))) := by
            gcongr
        _ = B * C₀ * ‖e‖ * (Real.exp (-(c₁ * k * ra ^ 2)) * Real.exp (-(c₁ * k * rb ^ 2))) := by ring
        _ ≤ _ := by rw [hG]; exact mul_le_mul_of_nonneg_left hG2 (by positivity)
    have a5 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hβ : ‖(bf (Mm X Y σ) e (x - (z σ).1) + bf (Mm X Y σ) (x - (z σ).1) e) / 2 +
        (bf N e (x - y) + bf N (x - y) e) / 2‖ ≤ ‖e‖ * (E * rb + w₁ * ra) := by
      have m1 := bf_norm (Mm X Y σ) e (x - (z σ).1)
      have m2 := bf_norm (Mm X Y σ) (x - (z σ).1) e
      have m3 := bf_norm N e (x - y)
      have m4 := bf_norm N (x - y) e
      rw [← hrb] at m1 m2
      rw [← hra] at m3 m4
      have u1 : ‖Mm X Y σ‖ * ‖e‖ * rb ≤ E * ‖e‖ * rb := by gcongr
      have u2 : ‖Mm X Y σ‖ * rb * ‖e‖ ≤ E * rb * ‖e‖ := by gcongr
      have u3 : ‖N‖ * ‖e‖ * ra ≤ w₁ * ‖e‖ * ra := by gcongr
      have u4 : ‖N‖ * ra * ‖e‖ ≤ w₁ * ra * ‖e‖ := by gcongr
      have n1 := norm_add_le ((bf (Mm X Y σ) e (x - (z σ).1) + bf (Mm X Y σ) (x - (z σ).1) e) / 2)
        ((bf N e (x - y) + bf N (x - y) e) / 2)
      have n2 := norm_add_le (bf (Mm X Y σ) e (x - (z σ).1)) (bf (Mm X Y σ) (x - (z σ).1) e)
      have n3 := norm_add_le (bf N e (x - y)) (bf N (x - y) e)
      rw [norm_div, a5] at n1
      rw [norm_div, a5] at n1
      have : ‖bf (Mm X Y σ) e (x - (z σ).1) + bf (Mm X Y σ) (x - (z σ).1) e‖ / 2 +
          ‖bf N e (x - y) + bf N (x - y) e‖ / 2 ≤ ‖e‖ * (E * rb + w₁ * ra) := by
        nlinarith
      exact n1.trans this
    have t3 : ‖pk k y q N x * bm k z X Y σ x * (Complex.I * k *
        ((bf (Mm X Y σ) e (x - (z σ).1) + bf (Mm X Y σ) (x - (z σ).1) e) / 2 +
          (bf N e (x - y) + bf N (x - y) e) / 2))‖ ≤
        C₀ * (E + w₁) * (1 + 2 / c₁) * Real.sqrt k * ‖e‖ *
          Real.exp (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2))) := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hk0.le]
      have k1 := kexp (b := rb) hc₁ hk0 hra0
      have k2 := kexp (b := ra) hc₁ hk0 hrb0
      rw [add_comm (rb ^ 2) (ra ^ 2)] at k2
      calc _ ≤ Real.exp (-(c₁ * k * ra ^ 2)) * (C₀ * Real.exp (-(c₁ * k * rb ^ 2))) *
            (k * (‖e‖ * (E * rb + w₁ * ra))) := by gcongr
        _ = C₀ * ‖e‖ * (E * (k * rb * (Real.exp (-(c₁ * k * ra ^ 2)) * Real.exp (-(c₁ * k * rb ^ 2)))) +
            w₁ * (k * ra * (Real.exp (-(c₁ * k * ra ^ 2)) * Real.exp (-(c₁ * k * rb ^ 2))))) := by ring
        _ ≤ C₀ * ‖e‖ * (E * ((1 + 2 / c₁) * Real.sqrt k * Real.exp (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2)))) +
            w₁ * ((1 + 2 / c₁) * Real.sqrt k * Real.exp (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2))))) := by
            rw [hG]; gcongr
        _ = _ := by ring
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3).trans ?_)
    have hc2 : 0 ≤ 2 / c₁ := by positivity
    have h5 : B * C₀ * ‖e‖ * Real.exp (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2))) ≤
        B * C₀ * ‖e‖ * Real.exp (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2))) * Real.sqrt k :=
      le_mul_of_one_le_right (by positivity) hs1
    calc _ ≤ B * C₀ * ‖e‖ * Real.exp (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2))) * Real.sqrt k +
          B * C₀ * ‖e‖ * Real.exp (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2))) * Real.sqrt k +
          C₀ * (E + w₁) * (1 + 2 / c₁) * Real.sqrt k * ‖e‖ *
            Real.exp (-(c₁ * k / 2 * (ra ^ 2 + rb ^ 2))) := by linarith
      _ = _ := by ring
  have h3 := norm_integral_le_of_norm_le (env_int'.const_mul
    (‖e‖ * ((2 * B * C₀ + C₀ * (E + w₁) * (1 + 2 / c₁)) * Real.sqrt k))) (Eventually.of_forall hpt)
  rw [hR, integral_const_mul, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk0.le,
    Real.norm_of_nonneg (sq_nonneg _)] at h3
  exact h3

/-- **Bound for the absolute value** -/
theorem ovl_abs (𝒩 : CausticClass) (w₀ : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 𝒩.mem n → ∀ a b,
    St a b → ∀ X Y, LinSys (Wr n a b) w₀ X Y → ∀ k : ℝ, 1 ≤ k → ∀ (y q : E3) (N : Mt),
    (∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im) →
    ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 →
      ‖∫ x, pk k y q N x * bm k (traj n (a, b)) X Y σ x‖ ≤
        C * (k⁻¹ * (Real.sqrt k)⁻¹) * gt n a b (c * k) σ y := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨c₀, C₀, hc₀, hC₀, H⟩ := wps_bound 𝒩 w₀ hT
  have hm : 0 < min (1 / 2) c₀ := lt_min (by norm_num) hc₀
  refine ⟨min (1 / 2) c₀ / 4, C₀ * (Real.pi / (min (1 / 2) c₀ / 2)) ^ ((3 : ℝ) / 2), by positivity,
    by positivity, ?_⟩
  intro n hn a b h X Y hL k hk y q N hNp σ h0 hσ
  have hk0 : 0 < k := by linarith
  have hψ : ∀ x, ‖wps k (traj n (a, b)) X Y σ x‖ ≤
      C₀ * Real.exp (-(min (1 / 2) c₀ * k * ‖x - (traj n (a, b) σ).1‖ ^ 2)) := fun x => by
    refine (H n hn a b X Y hL k hk0.le σ h0 hσ x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) hC₀.le)
    have : min (1 / 2) c₀ * (k * ‖x - (traj n (a, b) σ).1‖ ^ 2) ≤
        c₀ * (k * ‖x - (traj n (a, b) σ).1‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith
  obtain ⟨ei, eb⟩ := env_int (by positivity : 0 < min (1 / 2) c₀ * k) y (traj n (a, b) σ).1
  have hpt : ∀ x, ‖pk k y q N x * bm k (traj n (a, b)) X Y σ x‖ ≤
      C₀ * Real.exp (-(min (1 / 2) c₀ * k * (‖x - y‖ ^ 2 + ‖x - (traj n (a, b) σ).1‖ ^ 2))) := by
    intro x
    obtain ⟨p1, -, p3⟩ := ovl_pt (X := X) (Y := Y) (z := traj n (a, b)) (σ := σ) hk0.le (q := q)
      (min_le_left _ _) hC₀.le hψ hNp x
    rw [norm_mul]
    calc _ ≤ Real.exp (-(min (1 / 2) c₀ * k * ‖x - y‖ ^ 2)) *
          (C₀ * Real.exp (-(min (1 / 2) c₀ * k * ‖x - (traj n (a, b) σ).1‖ ^ 2))) := by gcongr
      _ = _ := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have h3 := norm_integral_le_of_norm_le (ei.const_mul C₀) (Eventually.of_forall hpt)
  rw [integral_const_mul] at h3
  refine h3.trans ?_
  have e1 : min (1 / 2) c₀ * k / 2 = min (1 / 2) c₀ / 2 * k := by ring
  have e2 : min (1 / 2) c₀ * k / 4 = min (1 / 2) c₀ / 4 * k := by ring
  rw [e1, rpow32 (by positivity) hk0, e2] at eb
  rw [gt_eq]
  calc _ ≤ C₀ * ((Real.pi / (min (1 / 2) c₀ / 2)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) *
        Real.exp (-(min (1 / 2) c₀ / 4 * k * ‖y - (traj n (a, b) σ).1‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left eb hC₀.le
    _ = _ := by ring

/-- **Bound when the momenta do not match** -/
theorem ovl_osc (𝒩 : CausticClass) (w₀ w₁ : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n, 𝒩.mem n → ∀ a b,
    St a b → ∀ X Y, LinSys (Wr n a b) w₀ X Y → ∀ k : ℝ, 1 ≤ k → ∀ (y q : E3) (N : Mt),
    (∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im) →
    ‖N‖ ≤ w₁ → ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 →
      ‖(traj n (a, b) σ).2 + q‖ * ‖∫ x, pk k y q N x * bm k (traj n (a, b)) X Y σ x‖ ≤
        C * k⁻¹ ^ 2 * gt n a b (c * k) σ y := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨c₀, C₀, hc₀, hC₀, H⟩ := wps_bound 𝒩 w₀ hT
  obtain ⟨B, hB, hBd⟩ := ch_bd
  have hm : 0 < min (1 / 2) c₀ := lt_min (by norm_num) hc₀
  have he := eT_ge w₀ hT
  refine ⟨min (1 / 2) c₀ / 8, (2 * B * C₀ + C₀ * (eT w₀ (Tb 𝒩) ^ 2 + |w₁|) *
    (1 + 2 / min (1 / 2) c₀)) * (Real.pi / (min (1 / 2) c₀ / 4)) ^ ((3 : ℝ) / 2) + 1,
    by positivity, by positivity, ?_⟩
  intro n hn a b h X Y hL k hk y q N hNp hNn σ h0 hσ
  have hk0 : 0 < k := by linarith
  have hψ : ∀ x, ‖wps k (traj n (a, b)) X Y σ x‖ ≤
      C₀ * Real.exp (-(min (1 / 2) c₀ * k * ‖x - (traj n (a, b) σ).1‖ ^ 2)) := fun x => by
    refine (H n hn a b X Y hL k hk0.le σ h0 hσ x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) hC₀.le)
    have : min (1 / 2) c₀ * (k * ‖x - (traj n (a, b) σ).1‖ ^ 2) ≤
        c₀ * (k * ‖x - (traj n (a, b) σ).1‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith
  have h1 := ovl_ibp (z := traj n (a, b)) (σ := σ) hk (y := y) (q := q) hB hBd hm (min_le_left _ _)
    hC₀.le hψ (XY_le hL h0 hσ).2.2 hNp (hNn.trans (le_abs_self w₁))
  obtain ⟨ei, eb⟩ := env_int (by positivity : 0 < min (1 / 2) c₀ * k / 2) y (traj n (a, b) σ).1
  have e1 : min (1 / 2) c₀ * k / 2 / 2 = min (1 / 2) c₀ / 4 * k := by ring
  have e2 : min (1 / 2) c₀ * k / 2 / 4 = min (1 / 2) c₀ / 8 * k := by ring
  rw [e1, rpow32 (by positivity) hk0, e2] at eb
  obtain ⟨en, hen⟩ : ∃ en, en = ‖(traj n (a, b) σ).2 + q‖ := ⟨_, rfl⟩
  obtain ⟨In, hIn⟩ : ∃ In, In = ‖∫ x, pk k y q N x * bm k (traj n (a, b)) X Y σ x‖ := ⟨_, rfl⟩
  rw [← hen, ← hIn] at h1 ⊢
  have hen0 : 0 ≤ en := by rw [hen]; exact norm_nonneg _
  have hIn0 : 0 ≤ In := by rw [hIn]; exact norm_nonneg _
  rw [gt_eq]
  obtain ⟨G, hG⟩ : ∃ G, G = Real.exp (-(min (1 / 2) c₀ / 8 * k * ‖y - (traj n (a, b) σ).1‖ ^ 2)) :=
    ⟨_, rfl⟩
  rw [← hG] at eb ⊢
  have hG0 : 0 ≤ G := by rw [hG]; exact (Real.exp_pos _).le
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hsk : Real.sqrt k * (Real.sqrt k)⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  have hkk : k * k⁻¹ = 1 := mul_inv_cancel₀ hk0.ne'
  set Cb := 2 * B * C₀ + C₀ * (eT w₀ (Tb 𝒩) ^ 2 + |w₁|) * (1 + 2 / min (1 / 2) c₀) with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set P3 := (Real.pi / (min (1 / 2) c₀ / 4)) ^ ((3 : ℝ) / 2) with hP3
  have hP30 : 0 ≤ P3 := by positivity
  -- h1 : k * en^2 * In ≤ en * (Cb * √k) * ∫ env ;  eb : ∫ env ≤ P3 * (k⁻¹ * (√k)⁻¹) * G
  have h2 : k * en ^ 2 * In ≤ en * (Cb * P3 * k⁻¹ * G) := by
    refine h1.trans ?_
    calc _ ≤ en * (Cb * Real.sqrt k) * (P3 * (k⁻¹ * (Real.sqrt k)⁻¹) * G) :=
          mul_le_mul_of_nonneg_left eb (by positivity)
      _ = en * (Cb * P3 * k⁻¹ * G) * (Real.sqrt k * (Real.sqrt k)⁻¹) := by ring
      _ = _ := by rw [hsk, mul_one]
  rcases hen0.eq_or_lt with hz | hpos
  · rw [← hz, zero_mul]; positivity
  · have h3 : k * (en * In) ≤ Cb * P3 * k⁻¹ * G := by
      refine le_of_mul_le_mul_left ?_ hpos
      calc en * (k * (en * In)) = k * en ^ 2 * In := by ring
        _ ≤ _ := h2
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hk0.le)
    have e5 : k⁻¹ * (k * (en * In)) = en * In := by
      rw [← mul_assoc, inv_mul_cancel₀ hk0.ne', one_mul]
    rw [e5] at h4
    calc en * In ≤ k⁻¹ * (Cb * P3 * k⁻¹ * G) := h4
      _ = Cb * P3 * k⁻¹ ^ 2 * G := by ring
      _ ≤ (Cb * P3 + 1) * k⁻¹ ^ 2 * G := by
          have : 0 ≤ k⁻¹ ^ 2 * G := by positivity
          nlinarith

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.ovl_abs
#print axioms PaperVerify.IM3.ovl_osc
