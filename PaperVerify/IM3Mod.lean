import PaperVerify.IM3WpPde
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The model integral (a Gaussian integral)

With frozen matrix `M`, test matrix `N = iλ − M` and `D = D₀ − s·p`:
`mph = e·u + ½qf M (u+D) − ½qf M u + (iλ/2)|u|²`.
* `mdl_inner`: `∫ e^{ik·mph} du = (2π/(kλ))^{3/2} exp(ik·½qf M D − (k/2λ)(e+MD)²)`;
* `mdl_total`: a further integration over `s ∈ ℝ` gives
  `(2π/(kλ))^{3/2} (π/(−kq₀))^{1/2} exp(k q₂ − (kq₁)²/(4kq₀))`.
-/

open Set Filter Topology MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- `(MD)_i` -/
noncomputable def mv (M : Mt) (D : E3) (i : Fin 3) : ℂ := ∑ j, M i j * (D j : ℂ)

lemma gauss3 {b : ℂ} (hb : 0 < b.re) (c : Fin 3 → ℂ) :
    Integrable (fun u : E3 => Complex.exp (-b * ∑ i, ((u i : ℝ) : ℂ) ^ 2 +
      ∑ i, c i * ((u i : ℝ) : ℂ))) ∧
    ∫ u : E3, Complex.exp (-b * ∑ i, ((u i : ℝ) : ℂ) ^ 2 + ∑ i, c i * ((u i : ℝ) : ℂ)) =
      ((Real.pi : ℂ) / b) ^ ((3 : ℂ) / 2) * Complex.exp ((∑ i, c i ^ 2) / (4 * b)) := by
  constructor
  · rw [← (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    exact GaussianFourier.integrable_cexp_neg_mul_sum_add hb c
  · rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
    have h := GaussianFourier.integral_cexp_neg_mul_sum_add hb c
    calc _ = ((Real.pi : ℂ) / b) ^ ((Fintype.card (Fin 3) : ℂ) / 2) *
          Complex.exp ((∑ i, c i ^ 2) / (4 * b)) := h
      _ = _ := by rw [Fintype.card_fin]; norm_num

/-- The model phase -/
noncomputable def mph (lam : ℝ) (M : Mt) (e D : E3) (u : E3) : ℂ :=
  (∑ i, (e i : ℂ) * (u i : ℂ)) + qf M (u + D) / 2 - qf M u / 2 +
    Complex.I * lam * (∑ i, ((u i : ℝ) : ℂ) ^ 2) / 2

lemma mph_eq {M : Mt} (hs : ∀ a b, M a b = M b a) (k lam : ℝ) (e D u : E3) :
    Complex.I * k * mph lam M e D u = -((k * lam / 2 : ℝ) : ℂ) * ∑ i, ((u i : ℝ) : ℂ) ^ 2 +
      ∑ i, (Complex.I * k * ((e i : ℂ) + mv M D i)) * ((u i : ℝ) : ℂ) +
      Complex.I * k * qf M D / 2 := by
  simp only [mph, qf, mv, Fin.sum_univ_three, PiLp.add_apply]
  push_cast
  rw [hs 1 0, hs 2 0, hs 2 1]
  linear_combination ((k : ℂ) * lam * (((u 0 : ℝ) : ℂ) ^ 2 + ((u 1 : ℝ) : ℂ) ^ 2 +
    ((u 2 : ℝ) : ℂ) ^ 2) / 2) * Complex.I_sq

lemma mdl_inner {M : Mt} (hs : ∀ a b, M a b = M b a) {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam)
    (e D : E3) :
    Integrable (fun u : E3 => Complex.exp (Complex.I * k * mph lam M e D u)) ∧
    ∫ u : E3, Complex.exp (Complex.I * k * mph lam M e D u) =
      ((Real.pi : ℂ) / ((k * lam / 2 : ℝ) : ℂ)) ^ ((3 : ℂ) / 2) *
        Complex.exp (Complex.I * k * qf M D / 2 -
          ((k : ℂ) / (2 * lam)) * ∑ i, ((e i : ℂ) + mv M D i) ^ 2) := by
  have hb : 0 < (((k * lam / 2 : ℝ) : ℂ)).re := by rw [Complex.ofReal_re]; positivity
  obtain ⟨g1, g2⟩ := gauss3 hb (fun i => Complex.I * k * ((e i : ℂ) + mv M D i))
  have e1 : ∀ u : E3, Complex.exp (Complex.I * k * mph lam M e D u) =
      Complex.exp (-((k * lam / 2 : ℝ) : ℂ) * ∑ i, ((u i : ℝ) : ℂ) ^ 2 +
        ∑ i, (Complex.I * k * ((e i : ℂ) + mv M D i)) * ((u i : ℝ) : ℂ)) *
      Complex.exp (Complex.I * k * qf M D / 2) := fun u => by
    rw [← Complex.exp_add, mph_eq hs]
  simp_rw [e1]
  refine ⟨g1.mul_const _, ?_⟩
  rw [integral_mul_const, g2, mul_assoc, ← Complex.exp_add]
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have hl' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have e2 : (∑ i, (Complex.I * k * ((e i : ℂ) + mv M D i)) ^ 2) / (4 * ((k * lam / 2 : ℝ) : ℂ)) =
      -((k : ℂ) / (2 * lam)) * ∑ i, ((e i : ℂ) + mv M D i) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : (Complex.I * k * ((e i : ℂ) + mv M D i)) ^ 2 =
        -((k : ℂ) ^ 2 * ((e i : ℂ) + mv M D i) ^ 2) := by
      rw [mul_pow, mul_pow, Complex.I_sq]; ring
    rw [h3]
    push_cast
    first
      | (field_simp; ring)
      | field_simp
  rw [e2]
  congr 2
  ring

/-- The coefficients of the quadratic expression in `s` -/
noncomputable def q0 (lam : ℝ) (M : Mt) (pS : E3) : ℂ :=
  Complex.I / 2 * (∑ i, (pS i : ℂ) * mv M pS i) - 1 / (2 * lam) * ∑ i, mv M pS i ^ 2

noncomputable def q1 (lam : ℝ) (M : Mt) (e D0 pS : E3) : ℂ :=
  -Complex.I * (∑ i, (pS i : ℂ) * mv M D0 i) +
    1 / lam * ∑ i, ((e i : ℂ) + mv M D0 i) * mv M pS i

noncomputable def q2 (lam : ℝ) (M : Mt) (e D0 : E3) : ℂ :=
  Complex.I / 2 * (∑ i, (D0 i : ℂ) * mv M D0 i) -
    1 / (2 * lam) * ∑ i, ((e i : ℂ) + mv M D0 i) ^ 2

lemma outer_eq {M : Mt} (hs : ∀ a b, M a b = M b a) (k lam : ℝ) (e D0 pS : E3) (s : ℝ) :
    Complex.I * k * qf M (D0 - s • pS) / 2 -
      ((k : ℂ) / (2 * lam)) * ∑ i, ((e i : ℂ) + mv M (D0 - s • pS) i) ^ 2 =
      (k * q0 lam M pS) * (s : ℂ) ^ 2 + (k * q1 lam M e D0 pS) * s + k * q2 lam M e D0 := by
  simp only [qf, mv, q0, q1, q2, Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  rw [hs 1 0, hs 2 0, hs 2 1]
  ring

/-- The integrand in `s` -/
noncomputable def mF (k lam : ℝ) (M : Mt) (e D0 pS : E3) (s : ℝ) : ℂ :=
  ∫ u : E3, Complex.exp (Complex.I * k * mph lam M e (D0 - s • pS) u)

lemma mF_eq {M : Mt} (hs : ∀ a b, M a b = M b a) {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam)
    (e D0 pS : E3) (s : ℝ) : mF k lam M e D0 pS s =
      ((Real.pi : ℂ) / ((k * lam / 2 : ℝ) : ℂ)) ^ ((3 : ℂ) / 2) *
        Complex.exp ((k * q0 lam M pS) * (s : ℂ) ^ 2 + (k * q1 lam M e D0 pS) * s +
          k * q2 lam M e D0) := by
  rw [mF, (mdl_inner hs hk hl e _).2, outer_eq hs]

lemma mF_int {M : Mt} (hs : ∀ a b, M a b = M b a) {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam)
    (e D0 pS : E3) (hq : (q0 lam M pS).re < 0) : Integrable (mF k lam M e D0 pS) := by
  have hb : ((k : ℂ) * q0 lam M pS).re < 0 := by
    rw [Complex.re_ofReal_mul]; exact mul_neg_of_pos_of_neg hk hq
  have e : mF k lam M e D0 pS = fun s : ℝ =>
      ((Real.pi : ℂ) / ((k * lam / 2 : ℝ) : ℂ)) ^ ((3 : ℂ) / 2) *
        Complex.exp ((k * q0 lam M pS) * (s : ℂ) ^ 2 + (k * q1 lam M e D0 pS) * s +
          k * q2 lam M e D0) := funext fun s => mF_eq hs hk hl e D0 pS s
  rw [e]
  exact (integrable_cexp_quadratic' hb _ _).const_mul _

/-- **The model integral** -/
theorem mdl_total {M : Mt} (hs : ∀ a b, M a b = M b a) {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam)
    (e D0 pS : E3) (hq : (q0 lam M pS).re < 0) :
    ∫ s : ℝ, mF k lam M e D0 pS s =
      ((Real.pi : ℂ) / ((k * lam / 2 : ℝ) : ℂ)) ^ ((3 : ℂ) / 2) *
        ((Real.pi : ℂ) / -(k * q0 lam M pS)) ^ ((1 : ℂ) / 2) *
        Complex.exp (k * q2 lam M e D0 - (k * q1 lam M e D0 pS) ^ 2 / (4 * (k * q0 lam M pS))) := by
  have hb : ((k : ℂ) * q0 lam M pS).re < 0 := by
    rw [Complex.re_ofReal_mul]; exact mul_neg_of_pos_of_neg hk hq
  simp_rw [mF_eq hs hk hl]
  rw [integral_const_mul, integral_cexp_quadratic hb]
  ring

end PaperVerify.IM3

#print axioms PaperVerify.IM3.mdl_inner
#print axioms PaperVerify.IM3.mdl_total
