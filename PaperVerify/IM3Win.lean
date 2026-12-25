import PaperVerify.IM3Ovl
import PaperVerify.IM3Mod
import PaperVerify.IM3Pert

/-!
# Pointwise comparison inside the window

Inside the free-flight window `σ = T* + s` we have `x(σ) = x* + s p*`, `|p*| = 1`. The test matrix is
`N = Nl λ M° = iλ − M°`.
* `phase_id`: the true phase equals the model phase plus `½ qf (M_σ − M°)(x − x(σ))`;
* `win_pt`: `|pk·χψ_σ − A°·e^{ik(S*+p*·D₀+mph)}| ≤ (…)·e^{−ck(|x−y|²+|x−x(σ)|²)}`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## Algebra of `qf` -/

lemma sum_sq_c (u : E3) : (∑ i, ((u i : ℝ) : ℂ) ^ 2) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]

lemma qf_sub (A B : Mt) (v : E3) : qf (A - B) v = qf A v - qf B v := by
  simp only [qf, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma qf_cI (c : ℂ) (u : E3) : qf (c • (1 : Mt)) u = c * ∑ i, ((u i : ℝ) : ℂ) ^ 2 := by
  simp only [qf, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The test matrix `iλ − M` -/
noncomputable def Nl (lam : ℝ) (M : Mt) : Mt := (Complex.I * lam) • (1 : Mt) - M

lemma qf_Nl (lam : ℝ) (M : Mt) (u : E3) :
    qf (Nl lam M) u = Complex.I * lam * ((‖u‖ ^ 2 : ℝ) : ℂ) - qf M u := by
  rw [Nl, qf_sub, qf_cI, sum_sq_c]

lemma Nl_T {M : Mt} (hM : Mᵀ = M) (lam : ℝ) : (Nl lam M)ᵀ = Nl lam M := by
  rw [Nl, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hM]

lemma Nl_pos {M : Mt} {lam E : ℝ} (hM : ‖M‖ ≤ E) (hl : E + 1 ≤ lam)
    (v : EuclideanSpace ℂ (Fin 3)) :
    ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (Nl lam M) v)).im := by
  have e : Matrix.toEuclideanCLM (𝕜 := ℂ) (Nl lam M) v =
      (Complex.I * lam) • v - Matrix.toEuclideanCLM (𝕜 := ℂ) M v := by simp [Nl]
  have h1 : (inner ℂ v ((Complex.I * (lam : ℂ)) • v)).im = lam * ‖v‖ ^ 2 := by
    rw [inner_smul_right, mul_assoc, Complex.I_mul_im, Complex.re_ofReal_mul]
    congr 1
    exact inner_self_eq_norm_sq (𝕜 := ℂ) v
  have h2 : |(inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) M v)).im| ≤ E * ‖v‖ ^ 2 := by
    refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm v
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h
    calc _ ≤ ‖v‖ * (E * ‖v‖) :=
          mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)))
            (norm_nonneg _)
      _ = _ := by ring
  rw [e, inner_sub_right, Complex.sub_im, h1]
  have h3 := (abs_le.1 h2).2
  nlinarith [sq_nonneg ‖v‖]

lemma Nl_norm {M : Mt} {lam E : ℝ} (hM : ‖M‖ ≤ E) (hl : 0 ≤ lam) : ‖Nl lam M‖ ≤ 9 * lam + E := by
  have h1 : ‖(Complex.I * (lam : ℂ)) • (1 : Mt)‖ ≤ 9 * lam := by
    refine mat_norm_le hl fun i j => ?_
    rw [Matrix.smul_apply, Matrix.one_apply]
    split_ifs
    · simp [abs_of_nonneg hl]
    · simp [hl]
  exact (norm_sub_le _ _).trans (add_le_add h1 hM)

lemma im_half (z : ℂ) : (z / 2).im = z.im / 2 := by simp

lemma ph_im (S : ℝ) (p : E3) (M : Mt) (y : E3) : (ph S p M y).im = (qf M y).im / 2 := by
  rw [ph, dot_c, Complex.add_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_im, im_half]
  ring

lemma mph_im (lam : ℝ) (M : Mt) (e D u : E3) :
    (mph lam M e D u).im = (qf M (u + D)).im / 2 - (qf M u).im / 2 + lam * ‖u‖ ^ 2 / 2 := by
  have h1 : (Complex.I * (lam : ℂ) * ((‖u‖ ^ 2 : ℝ) : ℂ) / 2).im = lam * ‖u‖ ^ 2 / 2 := by
    rw [im_half, mul_assoc, Complex.I_mul_im, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [mph, dot_c, sum_sq_c, Complex.add_im, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
    im_half, im_half, h1]
  ring

/-! ## The phase identity -/

lemma phase_id (lam : ℝ) (M0 Ms : Mt) (q y xs ps : E3) (hp : ‖ps‖ = 1) (Ss s : ℝ) (x : E3) :
    ph 0 q (Nl lam M0) (x - y) + ph (Ss + s) ps Ms (x - (xs + s • ps)) =
      (Ss : ℂ) + (∑ i, ((ps i : ℝ) : ℂ) * (((y - xs) i : ℝ) : ℂ)) +
        mph lam M0 (ps + q) (y - xs - s • ps) (x - y) +
        qf (Ms - M0) (x - (xs + s • ps)) / 2 := by
  have e1 : x - (xs + s • ps) = (x - y) + (y - xs - s • ps) := by abel
  have hp1 : ((ps 0 : ℝ) : ℂ) ^ 2 + ((ps 1 : ℝ) : ℂ) ^ 2 + ((ps 2 : ℝ) : ℂ) ^ 2 = 1 := by
    have := sum_sq_c ps
    rw [hp, Fin.sum_univ_three] at this
    rw [this]; norm_num
  rw [e1, ph, ph, mph, qf_Nl, ← sum_sq_c, qf_sub]
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  linear_combination (-(s : ℂ)) * hp1

/-! ## A general comparison -/

lemma cmp_exp {χ : ℝ} (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1) (As A0 Θt Θm : ℂ) {k R : ℝ} (hk : 0 ≤ k)
    (ht : R ≤ k * Θt.im) (hm : R ≤ k * Θm.im) :
    ‖(χ : ℂ) * As * Complex.exp (Complex.I * k * Θt) - A0 * Complex.exp (Complex.I * k * Θm)‖ ≤
      Real.exp (-R) * ((1 - χ) * ‖A0‖ + ‖As - A0‖ + ‖As‖ * (k * ‖Θt - Θm‖)) := by
  have hre : ∀ Θ : ℂ, (Complex.I * k * Θ).re = -(k * Θ.im) := fun Θ => by
    rw [mul_comm Complex.I, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
  have nt : (Complex.I * k * Θt).re ≤ -R := by rw [hre]; linarith
  have nm : (Complex.I * k * Θm).re ≤ -R := by rw [hre]; linarith
  have hZm : ‖Complex.exp (Complex.I * k * Θm)‖ ≤ Real.exp (-R) := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.2 nm
  have hd := cexp_sub_le nt nm
  have e1 : Complex.I * k * Θt - Complex.I * k * Θm = Complex.I * k * (Θt - Θm) := by ring
  rw [e1, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hk] at hd
  have e : (χ : ℂ) * As * Complex.exp (Complex.I * k * Θt) - A0 * Complex.exp (Complex.I * k * Θm) =
      ((χ - 1 : ℝ) : ℂ) * A0 * Complex.exp (Complex.I * k * Θm) +
      (χ : ℂ) * (As - A0) * Complex.exp (Complex.I * k * Θm) +
      (χ : ℂ) * As * (Complex.exp (Complex.I * k * Θt) - Complex.exp (Complex.I * k * Θm)) := by
    push_cast; ring
  rw [e]
  have hχn : ‖(χ : ℂ)‖ = χ := by rw [Complex.norm_real, Real.norm_of_nonneg hχ0]
  have hχm : ‖((χ - 1 : ℝ) : ℂ)‖ = 1 - χ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hE := (Real.exp_pos (-R)).le
  have t1 : ‖((χ - 1 : ℝ) : ℂ) * A0 * Complex.exp (Complex.I * k * Θm)‖ ≤
      (1 - χ) * ‖A0‖ * Real.exp (-R) := by
    rw [norm_mul, norm_mul, hχm]
    exact mul_le_mul_of_nonneg_left hZm (mul_nonneg (by linarith) (norm_nonneg _))
  have t2 : ‖(χ : ℂ) * (As - A0) * Complex.exp (Complex.I * k * Θm)‖ ≤
      1 * ‖As - A0‖ * Real.exp (-R) := by
    rw [norm_mul, norm_mul, hχn]
    gcongr
  have t3 : ‖(χ : ℂ) * As * (Complex.exp (Complex.I * k * Θt) - Complex.exp (Complex.I * k * Θm))‖ ≤
      1 * ‖As‖ * (Real.exp (-R) * (k * ‖Θt - Θm‖)) := by
    rw [norm_mul, norm_mul, hχn]
    gcongr
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add t1 t2)) t3).trans
    (le_of_eq ?_))
  ring

/-- A bound in real variables -/
lemma win_real {c : ℝ} (hc : 0 < c) : ∃ D : ℝ, 0 < D ∧ ∀ k : ℝ, 1 ≤ k → ∀ r : ℝ, 0 ≤ r →
    r ^ 2 * Real.exp (-(c * k * r ^ 2)) ≤ D * k⁻¹ * Real.exp (-(c * k / 2 * r ^ 2)) ∧
    r * Real.exp (-(c * k * r ^ 2)) ≤ D * (Real.sqrt k)⁻¹ * Real.exp (-(c * k / 2 * r ^ 2)) ∧
    k * r ^ 2 * Real.exp (-(c * k * r ^ 2)) ≤ D * Real.exp (-(c * k / 2 * r ^ 2)) ∧
    k * r ^ 3 * Real.exp (-(c * k * r ^ 2)) ≤
      D * (Real.sqrt k)⁻¹ * Real.exp (-(c * k / 2 * r ^ 2)) := by
  obtain ⟨D3, hD3, H3⟩ := cube_exp (by positivity : 0 < c / 2)
  refine ⟨(1 + 2 / c) + D3 + 1, by positivity, fun k hk r hr => ?_⟩
  have hk0 : 0 < k := by linarith
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hss : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk0.le
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt k * r := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have htt : t ^ 2 = k * r ^ 2 := by rw [ht, mul_pow, hss]
  have hr' : r = t * (Real.sqrt k)⁻¹ := by rw [ht]; field_simp
  have hki : k⁻¹ = (Real.sqrt k)⁻¹ ^ 2 := by rw [inv_pow, hss]
  -- the exponent
  have eE : Real.exp (-(c * k * r ^ 2)) = Real.exp (-(c * t ^ 2 / 2)) * Real.exp (-(c * k / 2 * r ^ 2)) := by
    rw [← Real.exp_add]; congr 1; rw [htt]; ring
  have hE := (Real.exp_pos (-(c * k / 2 * r ^ 2))).le
  have b1 := t_exp hc ht0
  have b3 : t ^ 3 * Real.exp (-(c * t ^ 2 / 2)) ≤ D3 := by
    have h := H3 t ht0
    have e1 : c / 2 * t ^ 2 = c * t ^ 2 / 2 := by ring
    have e2 : Real.exp (-(c / 2 / 2 * t ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ c / 2 / 2 * t ^ 2 := by positivity
      linarith)
    rw [e1] at h
    exact h.trans (mul_le_of_le_one_right hD3.le e2)
  have hEt := (Real.exp_pos (-(c * t ^ 2 / 2))).le
  have b2 : t ^ 2 * Real.exp (-(c * t ^ 2 / 2)) ≤ (1 + 2 / c) + D3 := by
    have : t ^ 2 ≤ t + t ^ 3 := by nlinarith [sq_nonneg (t - 1), mul_nonneg ht0 (sq_nonneg (t - 1))]
    calc _ ≤ (t + t ^ 3) * Real.exp (-(c * t ^ 2 / 2)) := mul_le_mul_of_nonneg_right this hEt
      _ = t * Real.exp (-(c * t ^ 2 / 2)) + t ^ 3 * Real.exp (-(c * t ^ 2 / 2)) := by ring
      _ ≤ _ := add_le_add b1 b3
  have hc2 : 0 < 2 / c := by positivity
  have hsi : 0 < (Real.sqrt k)⁻¹ := inv_pos.2 hs
  rw [eE]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc r ^ 2 * (Real.exp (-(c * t ^ 2 / 2)) * Real.exp (-(c * k / 2 * r ^ 2))) =
          (t ^ 2 * Real.exp (-(c * t ^ 2 / 2))) * k⁻¹ * Real.exp (-(c * k / 2 * r ^ 2)) := by
          rw [hr', hki]; ring
      _ ≤ ((1 + 2 / c) + D3 + 1) * k⁻¹ * Real.exp (-(c * k / 2 * r ^ 2)) := by
          gcongr; linarith
  · calc r * (Real.exp (-(c * t ^ 2 / 2)) * Real.exp (-(c * k / 2 * r ^ 2))) =
          (t * Real.exp (-(c * t ^ 2 / 2))) * (Real.sqrt k)⁻¹ * Real.exp (-(c * k / 2 * r ^ 2)) := by
          rw [hr']; ring
      _ ≤ ((1 + 2 / c) + D3 + 1) * (Real.sqrt k)⁻¹ * Real.exp (-(c * k / 2 * r ^ 2)) := by
          gcongr; linarith
  · calc k * r ^ 2 * (Real.exp (-(c * t ^ 2 / 2)) * Real.exp (-(c * k / 2 * r ^ 2))) =
          (t ^ 2 * Real.exp (-(c * t ^ 2 / 2))) * Real.exp (-(c * k / 2 * r ^ 2)) := by
          rw [← htt]; ring
      _ ≤ ((1 + 2 / c) + D3 + 1) * Real.exp (-(c * k / 2 * r ^ 2)) := by
          gcongr; linarith
  · have e3 : k * r ^ 3 = t ^ 3 * (Real.sqrt k)⁻¹ := by
      rw [ht, mul_pow]
      have : Real.sqrt k ^ 3 = k * Real.sqrt k := by
        calc Real.sqrt k ^ 3 = Real.sqrt k ^ 2 * Real.sqrt k := by ring
          _ = _ := by rw [hss]
      rw [this]; field_simp
    calc k * r ^ 3 * (Real.exp (-(c * t ^ 2 / 2)) * Real.exp (-(c * k / 2 * r ^ 2))) =
          (t ^ 3 * Real.exp (-(c * t ^ 2 / 2))) * (Real.sqrt k)⁻¹ * Real.exp (-(c * k / 2 * r ^ 2)) := by
          rw [e3]; ring
      _ ≤ ((1 + 2 / c) + D3 + 1) * (Real.sqrt k)⁻¹ * Real.exp (-(c * k / 2 * r ^ 2)) := by
          gcongr; linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.phase_id
#print axioms PaperVerify.IM3.cmp_exp
#print axioms PaperVerify.IM3.win_real
