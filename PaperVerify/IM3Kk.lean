import PaperVerify.IM3Exit

/-!
# Constants of the model integral

* `mv_norm_le`, `q0_norm`: upper bounds of the coefficients; `q0_re_le`: `Re q₀ ≤ −c₂/8`;
* `Kk`: the prefactor of the model integral; `Kk_norm`: `|K_k| = (2π/λ)^{3/2}(π/|q₀|)^{1/2}k^{−2}`;
* `Qm`: the quadratic expression in the exponent; `mdl_K`: `∫mF = K_k e^{kQ}`; `mdl_K0`: `∫mF = K_k` when
  `D₀ = 0` and `e = 0`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

lemma sum3_le {f : Fin 3 → ℂ} {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) : ‖∑ i, f i‖ ≤ 3 * B := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

lemma mv_norm_le (M : Mt) (D : E3) (i : Fin 3) : ‖mv M D i‖ ≤ 3 * (‖M‖ * ‖D‖) := by
  rw [mv]
  refine sum3_le fun j => ?_
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul (Matrix.norm_apply_le_l2_opNorm M i j) (PiLp.norm_apply_le D j) (norm_nonneg _)
    (norm_nonneg _)

lemma q0_norm {M : Mt} {E lam : ℝ} (hM : ‖M‖ ≤ E) (hl : 1 ≤ lam) {ps : E3} (hp : ‖ps‖ = 1) :
    ‖q0 lam M ps‖ ≤ 9 / 2 * E + 27 / 2 * E ^ 2 := by
  have hE : 0 ≤ E := (norm_nonneg _).trans hM
  have hm : ∀ i, ‖mv M ps i‖ ≤ 3 * E := fun i => (mv_norm_le M ps i).trans (by
    rw [hp, mul_one]; exact mul_le_mul_of_nonneg_left hM (by norm_num))
  have hpi : ∀ i, ‖((ps i : ℝ) : ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real]; exact (PiLp.norm_apply_le ps i).trans hp.le
  have t1 : ‖∑ i, ((ps i : ℝ) : ℂ) * mv M ps i‖ ≤ 3 * (1 * (3 * E)) := sum3_le fun i => by
    rw [norm_mul]; exact mul_le_mul (hpi i) (hm i) (norm_nonneg _) zero_le_one
  have t2 : ‖∑ i, mv M ps i ^ 2‖ ≤ 3 * ((3 * E) ^ 2) := sum3_le fun i => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hm i) 2
  have hc : ‖(1 : ℂ) / (2 * (lam : ℂ))‖ ≤ 1 / 2 := by
    have e : (1 : ℂ) / (2 * (lam : ℂ)) = ((1 / (2 * lam) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 1 / (2 * lam) by positivity),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hI : ‖Complex.I / 2‖ = 1 / 2 := by simp
  rw [q0]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hI]
  have s1 := mul_le_mul_of_nonneg_left t1 (by norm_num : (0:ℝ) ≤ 1 / 2)
  have s2 := mul_le_mul hc t2 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1 / 2)
  nlinarith

/-- `Re q₀ ≤ −c₂/8` -/
lemma q0_re_le {c₂ E0 lam : ℝ} (hc₂ : 0 < c₂) (hc₂' : c₂ ≤ 1) {M0 : Mt}
    (hs : ∀ i j, M0 i j = M0 j i) (hM0 : ‖M0‖ ≤ E0) (hE0 : 0 ≤ E0) (hl : E0 + 1 ≤ lam)
    (h0 : ∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf M0 v).im) {ps : E3} (hp : ‖ps‖ = 1) :
    (q0 lam M0 ps).re ≤ -(c₂ / 8) := by
  have hlam : 0 < lam := by linarith
  by_contra hc
  push Not at hc
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = ((1 : ℝ) : ℂ) * q0 lam M0 ps := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = ((1 : ℝ) : ℂ) * q1 lam M0 0 0 ps := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℂ, Cc = ((1 : ℝ) : ℂ) * q2 lam M0 0 0 := ⟨_, rfl⟩
  have hAre : 0 < A.re + c₂ / 8 := by
    rw [hA, Complex.re_ofReal_mul, one_mul]; linarith
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℂ,
      Kc = ((Real.pi : ℂ) / ((1 * lam / 2 : ℝ) : ℂ)) ^ ((3 : ℂ) / 2) := ⟨_, rfl⟩
  have hK : 0 < ‖Kc‖ := by
    rw [hKc, norm_pos_iff, Complex.cpow_def_of_ne_zero (div_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) (Complex.ofReal_ne_zero.2 (by positivity)))]
    exact Complex.exp_ne_zero _
  obtain ⟨R, hR⟩ : ∃ R : ℝ,
      R = (Real.pi / (c₂ / 4)) ^ ((3 : ℝ) / 2) * ((1 : ℝ)⁻¹ * (Real.sqrt 1)⁻¹) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have key : ∀ s : ℝ, ‖Kc‖ * Real.exp (A.re * s ^ 2 + B.re * s + Cc.re) ≤
      R * Real.exp (-(c₂ / 8 * s ^ 2)) := by
    intro s
    have h1 := mF_norm hc₂ hc₂' hM0 hl h0 one_pos (0 : E3) 0 ps s
    rw [mF_eq hs one_pos hlam, ← hKc, ← hA, ← hB, ← hCc, norm_mul, Complex.norm_exp, re_quad,
      ← hR] at h1
    have h2 : ‖(0 : E3) - s • ps‖ ^ 2 = s ^ 2 := by
      rw [zero_sub, norm_neg, norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs]
    have h3 : c₂ / 8 * 1 * s ^ 2 = c₂ / 8 * s ^ 2 := by ring
    rw [h2, h3] at h1
    exact h1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ‖Kc‖ * Real.exp Cc.re := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  have key2 : ∀ s : ℝ, P * ((A.re + c₂ / 8) * s ^ 2 + 1) ≤ R := by
    intro s
    have hA2 := mul_nonneg hAre.le (sq_nonneg s)
    have k1 : ‖Kc‖ * Real.exp (A.re * s ^ 2 + Cc.re) ≤ R * Real.exp (-(c₂ / 8 * s ^ 2)) := by
      rcases le_total 0 (B.re * s) with hb | hb
      · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le) (key s)
        linarith
      · have h1 := key (-s)
        rw [neg_sq] at h1
        have e : B.re * (-s) = -(B.re * s) := by ring
        refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le) h1
        linarith
    have k2 := mul_le_mul_of_nonneg_right k1 (Real.exp_pos (c₂ / 8 * s ^ 2)).le
    have e1 : R * Real.exp (-(c₂ / 8 * s ^ 2)) * Real.exp (c₂ / 8 * s ^ 2) = R := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have e2 : ‖Kc‖ * Real.exp (A.re * s ^ 2 + Cc.re) * Real.exp (c₂ / 8 * s ^ 2) =
        P * Real.exp ((A.re + c₂ / 8) * s ^ 2) := by
      rw [hP, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [e1, e2] at k2
    exact (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hP0.le).trans k2
  obtain ⟨s, hs1⟩ : ∃ s : ℝ, s = max 1 (R / (P * (A.re + c₂ / 8))) := ⟨_, rfl⟩
  have hs1' : 1 ≤ s := by rw [hs1]; exact le_max_left _ _
  have hs2 : R / (P * (A.re + c₂ / 8)) ≤ s := by rw [hs1]; exact le_max_right _ _
  have hss : s ≤ s ^ 2 := by nlinarith
  have ht : R ≤ P * ((A.re + c₂ / 8) * s ^ 2) := by
    have h1 := hs2.trans hss
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have := key2 s
  nlinarith

/-- The prefactor of the model integral -/
noncomputable def Kk (k lam : ℝ) (M : Mt) (ps : E3) : ℂ :=
  ((Real.pi : ℂ) / ((k * lam / 2 : ℝ) : ℂ)) ^ ((3 : ℂ) / 2) *
    ((Real.pi : ℂ) / -(k * q0 lam M ps)) ^ ((1 : ℂ) / 2)

/-- The quadratic expression in the exponent -/
noncomputable def Qm (lam : ℝ) (M : Mt) (e D0 ps : E3) : ℂ :=
  q2 lam M e D0 - q1 lam M e D0 ps ^ 2 / (4 * q0 lam M ps)

lemma exp_arg {k q0 q1 q2 : ℂ} (hk : k ≠ 0) (hq : q0 ≠ 0) :
    k * q2 - (k * q1) ^ 2 / (4 * (k * q0)) = k * (q2 - q1 ^ 2 / (4 * q0)) := by
  first
    | (field_simp; ring)
    | field_simp

theorem mdl_K {M : Mt} (hs : ∀ a b, M a b = M b a) {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam)
    (e D0 ps : E3) (hq : (q0 lam M ps).re < 0) :
    ∫ s : ℝ, mF k lam M e D0 ps s = Kk k lam M ps * Complex.exp (k * Qm lam M e D0 ps) := by
  have hq0 : q0 lam M ps ≠ 0 := fun h => by rw [h] at hq; simp at hq
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  rw [mdl_total hs hk hl e D0 ps hq, Kk, Qm, exp_arg hk0 hq0]

lemma q1_zero (lam : ℝ) (M : Mt) (ps : E3) : q1 lam M 0 0 ps = 0 := by
  simp [q1, mv]

lemma q2_zero (lam : ℝ) (M : Mt) : q2 lam M 0 0 = 0 := by
  simp [q2, mv]

lemma Qm_zero (lam : ℝ) (M : Mt) (ps : E3) : Qm lam M 0 0 ps = 0 := by
  rw [Qm, q1_zero, q2_zero]; simp

theorem mdl_K0 {M : Mt} (hs : ∀ a b, M a b = M b a) {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam)
    (ps : E3) (hq : (q0 lam M ps).re < 0) :
    ∫ s : ℝ, mF k lam M 0 0 ps s = Kk k lam M ps := by
  rw [mdl_K hs hk hl 0 0 ps hq, Qm_zero, mul_zero, Complex.exp_zero, mul_one]

lemma Kk_norm {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {M : Mt} {ps : E3}
    (hq : q0 lam M ps ≠ 0) :
    ‖Kk k lam M ps‖ = (Real.pi / (lam / 2)) ^ ((3 : ℝ) / 2) *
      Real.sqrt (Real.pi / ‖q0 lam M ps‖) * k⁻¹ ^ 2 := by
  have e1 : ((Real.pi : ℂ) / ((k * lam / 2 : ℝ) : ℂ)) = ((Real.pi / (lam / 2 * k) : ℝ) : ℂ) := by
    push_cast; ring
  have e3 : ((3 : ℂ) / 2) = ((3 / 2 : ℝ) : ℂ) := by simp
  have e2 : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by simp
  have hrr : (Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹ = k⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hk.le]
  have n1 : ‖((Real.pi : ℂ) / ((k * lam / 2 : ℝ) : ℂ)) ^ ((3 : ℂ) / 2)‖ =
      (Real.pi / (lam / 2)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) := by
    rw [e1, e3, Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0:ℝ) < Real.pi / (lam / 2 * k) by positivity), rpow32 (by positivity) hk]
  have n2 : ‖((Real.pi : ℂ) / -(k * q0 lam M ps)) ^ ((1 : ℂ) / 2)‖ =
      Real.sqrt (Real.pi / ‖q0 lam M ps‖) * (Real.sqrt k)⁻¹ := by
    rw [e2, Complex.norm_cpow_real, norm_div, norm_neg, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hk,
      ← Real.sqrt_eq_rpow, mul_comm k, sqrt_div_k (norm_pos_iff.2 hq) hk]
  rw [Kk, norm_mul, n1, n2]
  calc _ = (Real.pi / (lam / 2)) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.pi / ‖q0 lam M ps‖) *
        (k⁻¹ * ((Real.sqrt k)⁻¹ * (Real.sqrt k)⁻¹)) := by ring
    _ = _ := by rw [hrr]; ring

/-- `|K_k| ≥ c k^{−2}` -/
lemma Kk_ge {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam) {M : Mt} {ps : E3}
    (hq : q0 lam M ps ≠ 0) {Cq : ℝ} (hCq : ‖q0 lam M ps‖ ≤ Cq) :
    (Real.pi / (lam / 2)) ^ ((3 : ℝ) / 2) * Real.sqrt (Real.pi / Cq) * k⁻¹ ^ 2 ≤
      ‖Kk k lam M ps‖ := by
  rw [Kk_norm hk hl hq]
  have h1 : Real.pi / Cq ≤ Real.pi / ‖q0 lam M ps‖ :=
    div_le_div_of_nonneg_left Real.pi_pos.le (norm_pos_iff.2 hq) hCq
  have h2 := Real.sqrt_le_sqrt h1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)

end PaperVerify.IM3

#print axioms PaperVerify.IM3.q0_re_le
#print axioms PaperVerify.IM3.mdl_K
#print axioms PaperVerify.IM3.Kk_ge
