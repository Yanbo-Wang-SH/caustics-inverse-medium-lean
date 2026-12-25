import PaperVerify.IM3Dat

/-!
# Complex algebra

The square of the ratio of the main terms is `(T₂/T₁)² = γ·e^{2E}` with `γ ≈ 1`; `|T₂ − T₁| ≤ η|T₁|` gives
`|e^{2E} − 1| ≤ 2(3η + |γ−1|)`. We take squares so that the branches of the complex square roots in `K_k` need
not be compared.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

lemma tri3 {J₁ J₂ T₁ T₂ : ℂ} {e₁ e₂ e₃ : ℝ} (b1 : ‖J₁ - T₁‖ ≤ e₁) (b2 : ‖J₂ - T₂‖ ≤ e₂)
    (b3 : ‖J₁ - J₂‖ ≤ e₃) : ‖T₂ - T₁‖ ≤ e₁ + e₂ + e₃ := by
  have e : T₂ - T₁ = (J₁ - T₁) - (J₁ - J₂) - (J₂ - T₂) := by ring
  rw [e]
  have h1 := norm_sub_le ((J₁ - T₁) - (J₁ - J₂)) (J₂ - T₂)
  have h2 := norm_sub_le (J₁ - T₁) (J₁ - J₂)
  linarith

lemma norm3 {A P K : ℂ} (hP : ‖P‖ = 1) {cA cK : ℝ} (hA : cA ≤ ‖A‖) (hK : cK ≤ ‖K‖)
    (hcK : 0 ≤ cK) : cA * cK ≤ ‖A * P * K‖ := by
  rw [norm_mul, norm_mul, hP, mul_one]
  exact mul_le_mul hA hK hcK (norm_nonneg _)

lemma small_mul {X D m x : ℝ} (hXD : X ≤ D) (hD : 0 < D) (hm : 0 ≤ m) (hx : x ≤ m / D)
    (hx0 : 0 ≤ x) : X * x ≤ m := by
  have h1 : X * x ≤ D * x := mul_le_mul_of_nonneg_right hXD hx0
  have h2 : D * x ≤ D * (m / D) := mul_le_mul_of_nonneg_left hx hD.le
  have h3 : D * (m / D) = m := by field_simp
  linarith

lemma exp_id (k φ₁ φ₂ Q : ℂ) :
    Complex.exp (Complex.I * k * φ₂) ^ 2 * Complex.exp (k * Q) ^ 2 =
      Complex.exp (2 * (Complex.I * k * (φ₂ - φ₁) + k * Q)) * Complex.exp (Complex.I * k * φ₁) ^ 2 := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma sq_id {a₁ a₂ c₁ c₂ K₁ K₂ eQ w r : ℂ} (ha : a₁ ≠ 0) (hc : c₂ ^ 2 * eQ ^ 2 = w * c₁ ^ 2)
    (hK : K₂ ^ 2 = r * K₁ ^ 2) :
    (a₂ * c₂ * (K₂ * eQ)) ^ 2 = (a₂ / a₁) ^ 2 * r * w * (a₁ * c₁ * K₁) ^ 2 := by
  have e1 : (a₂ * c₂ * (K₂ * eQ)) ^ 2 = a₂ ^ 2 * (c₂ ^ 2 * eQ ^ 2) * K₂ ^ 2 := by ring
  have e2 : (a₂ / a₁) ^ 2 * r * w * (a₁ * c₁ * K₁) ^ 2 = a₂ ^ 2 * (w * c₁ ^ 2) * (r * K₁ ^ 2) := by
    have e3 : (a₂ / a₁) ^ 2 * a₁ ^ 2 = a₂ ^ 2 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 ha)]
    calc (a₂ / a₁) ^ 2 * r * w * (a₁ * c₁ * K₁) ^ 2
        = ((a₂ / a₁) ^ 2 * a₁ ^ 2) * (w * c₁ ^ 2) * (r * K₁ ^ 2) := by ring
      _ = _ := by rw [e3]
  rw [e1, e2, hc, hK]

lemma gam_est {x y : ℂ} {α β : ℝ} (hx : ‖x - 1‖ ≤ α) (hy : ‖y - 1‖ ≤ β) (hα1 : α ≤ 1)
    (hβ1 : β ≤ 1) : ‖x ^ 2 * y - 1‖ ≤ 6 * α + β := by
  have e : x ^ 2 * y - 1 = (x - 1) * (x + 1) * y + (y - 1) := by ring
  have h1 : ‖x + 1‖ ≤ 3 := by
    have e1 : x + 1 = (x - 1) + 2 := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]; linarith
  have h2 : ‖y‖ ≤ 2 := by
    have e1 : y = (y - 1) + 1 := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; linarith
  have hα0 : 0 ≤ α := (norm_nonneg _).trans hx
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have h3 : ‖x - 1‖ * ‖x + 1‖ ≤ α * 3 := mul_le_mul hx h1 (norm_nonneg _) hα0
  have h4 : ‖x - 1‖ * ‖x + 1‖ * ‖y‖ ≤ α * 3 * 2 :=
    mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
  linarith

lemma sq_ratio {T₁ T₂ γ w : ℂ} {η g : ℝ} (hT₁ : T₁ ≠ 0) (h : ‖T₂ - T₁‖ ≤ η * ‖T₁‖)
    (hη : η ≤ 1) (hsq : T₂ ^ 2 = γ * w * T₁ ^ 2) (hγ : ‖γ - 1‖ ≤ g) (hg : g ≤ 1 / 2) :
    ‖w - 1‖ ≤ 2 * (3 * η + g) := by
  have hn : 0 < ‖T₁‖ := norm_pos_iff.2 hT₁
  have hη0 : 0 ≤ η := by
    by_contra hc
    push Not at hc
    have := (norm_nonneg (T₂ - T₁)).trans h
    nlinarith
  have e1 : (γ * w - 1) * T₁ ^ 2 = (T₂ - T₁) * (T₂ + T₁) := by
    have : (T₂ - T₁) * (T₂ + T₁) = T₂ ^ 2 - T₁ ^ 2 := by ring
    rw [this, hsq]; ring
  have h2 : ‖T₂ + T₁‖ ≤ 3 * ‖T₁‖ := by
    have e2 : T₂ + T₁ = (T₂ - T₁) + 2 * T₁ := by ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    have : ‖(2 : ℂ) * T₁‖ = 2 * ‖T₁‖ := by simp
    rw [this]; nlinarith
  have h3 : ‖γ * w - 1‖ * ‖T₁‖ ^ 2 ≤ 3 * η * ‖T₁‖ ^ 2 := by
    have := congrArg norm e1
    rw [norm_mul, norm_mul, norm_pow] at this
    rw [this]
    calc ‖T₂ - T₁‖ * ‖T₂ + T₁‖ ≤ (η * ‖T₁‖) * (3 * ‖T₁‖) :=
          mul_le_mul h h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h4 : ‖γ * w - 1‖ ≤ 3 * η := le_of_mul_le_mul_right h3 (by positivity)
  have e5 : γ * (w - 1) = (γ * w - 1) - (γ - 1) := by ring
  have h5 : ‖γ‖ * ‖w - 1‖ ≤ 3 * η + g := by
    rw [← norm_mul, e5]
    exact (norm_sub_le _ _).trans (add_le_add h4 hγ)
  have h6 : 1 / 2 ≤ ‖γ‖ := by
    have := norm_sub_norm_le (1 : ℂ) γ
    rw [norm_one, norm_sub_rev] at this
    linarith
  have h7 : 1 / 2 * ‖w - 1‖ ≤ ‖γ‖ * ‖w - 1‖ := mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
  linarith

/-- Conclusion -/
lemma ray_alg {a₁ a₂ c₁ c₂ K₁ K₂ eQ w rr : ℂ} {η α β : ℝ}
    (hd : ‖a₂ * c₂ * (K₂ * eQ) - a₁ * c₁ * K₁‖ ≤ η * ‖a₁ * c₁ * K₁‖) (hT : a₁ * c₁ * K₁ ≠ 0)
    (ha : a₁ ≠ 0) (hc : c₂ ^ 2 * eQ ^ 2 = w * c₁ ^ 2) (hK : K₂ ^ 2 = rr * K₁ ^ 2)
    (hα : ‖a₂ / a₁ - 1‖ ≤ α) (hβ : ‖rr - 1‖ ≤ β) (hη : η ≤ 1) (hα1 : α ≤ 1 / 24)
    (hβ1 : β ≤ 1 / 4) : ‖w - 1‖ ≤ 2 * (3 * η + (6 * α + β)) := by
  have hsq := sq_id (a₂ := a₂) (c₂ := c₂) (K₂ := K₂) (eQ := eQ) (c₁ := c₁) (K₁ := K₁) ha hc hK
  have hγ := gam_est hα hβ (by linarith) (by linarith)
  exact sq_ratio hT hd hη hsq hγ (by linarith)

/-! ## The square of `K_k`, and Lipschitz continuity of `q₀` in the direction -/

lemma Kk_sq (k lam : ℝ) (M : Mt) (ps : E3) :
    Kk k lam M ps ^ 2 = (((Real.pi : ℂ) / ((k * lam / 2 : ℝ) : ℂ)) ^ ((3 : ℂ) / 2)) ^ 2 *
      ((Real.pi : ℂ) / -(k * q0 lam M ps)) := by
  have e : (((Real.pi : ℂ) / -(k * q0 lam M ps)) ^ ((1 : ℂ) / 2)) ^ 2 =
      (Real.pi : ℂ) / -(k * q0 lam M ps) := by
    have h2 : ((1 : ℂ) / 2) = (((2 : ℕ) : ℂ))⁻¹ := by norm_num
    rw [h2]
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  rw [Kk, mul_pow, e]

lemma Kk_ratio {k lam : ℝ} (hk : 0 < k) {M : Mt} {p p' : E3} (hq : q0 lam M p ≠ 0)
    (hq' : q0 lam M p' ≠ 0) :
    Kk k lam M p' ^ 2 = (q0 lam M p / q0 lam M p') * Kk k lam M p ^ 2 := by
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  rw [Kk_sq, Kk_sq]
  field_simp

lemma mv_sub (M : Mt) (p p' : E3) (i : Fin 3) : mv M (p - p') i = mv M p i - mv M p' i := by
  rw [mv, mv, mv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PiLp.sub_apply]; push_cast; ring

lemma q0_lip {M : Mt} {E lam : ℝ} (hM : ‖M‖ ≤ E) (hl : 1 ≤ lam) {p p' : E3} (hp : ‖p‖ = 1)
    (hp' : ‖p'‖ = 1) : ‖q0 lam M p - q0 lam M p'‖ ≤ (9 * E + 27 * E ^ 2) * ‖p - p'‖ := by
  have hE : 0 ≤ E := (norm_nonneg _).trans hM
  have hd := norm_nonneg (p - p')
  have s1 : (∑ i, ((p i : ℝ) : ℂ) * mv M p i) - ∑ i, ((p' i : ℝ) : ℂ) * mv M p' i =
      ∑ i, ((((p - p') i : ℝ) : ℂ) * mv M p i + ((p' i : ℝ) : ℂ) * mv M (p - p') i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mv_sub, PiLp.sub_apply]; push_cast; ring
  have s2 : (∑ i, mv M p i ^ 2) - ∑ i, mv M p' i ^ 2 =
      ∑ i, mv M (p - p') i * (mv M p i + mv M p' i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mv_sub]; ring
  have e : q0 lam M p - q0 lam M p' =
      Complex.I / 2 * (∑ i, ((((p - p') i : ℝ) : ℂ) * mv M p i +
        ((p' i : ℝ) : ℂ) * mv M (p - p') i)) -
      1 / (2 * (lam : ℂ)) * ∑ i, mv M (p - p') i * (mv M p i + mv M p' i) := by
    rw [q0, q0, ← s1, ← s2]; ring
  have hm : ∀ {v : E3}, ‖v‖ = 1 → ∀ i, ‖mv M v i‖ ≤ 3 * E := fun {v} hv i =>
    (mv_norm_le M v i).trans (by
      rw [hv, mul_one]; exact mul_le_mul_of_nonneg_left hM (by norm_num))
  have hmd : ∀ i, ‖mv M (p - p') i‖ ≤ 3 * (E * ‖p - p'‖) := fun i =>
    (mv_norm_le M (p - p') i).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hd) (by norm_num))
  have hdi : ∀ i, ‖(((p - p') i : ℝ) : ℂ)‖ ≤ ‖p - p'‖ := fun i => by
    rw [Complex.norm_real]; exact PiLp.norm_apply_le (p - p') i
  have hpi : ∀ i, ‖((p' i : ℝ) : ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real]; exact (PiLp.norm_apply_le p' i).trans hp'.le
  have t1 : ‖∑ i, ((((p - p') i : ℝ) : ℂ) * mv M p i + ((p' i : ℝ) : ℂ) * mv M (p - p') i)‖ ≤
      3 * (‖p - p'‖ * (3 * E) + 1 * (3 * (E * ‖p - p'‖))) := sum3_le fun i => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]; exact mul_le_mul (hdi i) (hm hp i) (norm_nonneg _) hd
    · rw [norm_mul]; exact mul_le_mul (hpi i) (hmd i) (norm_nonneg _) zero_le_one
  have t2 : ‖∑ i, mv M (p - p') i * (mv M p i + mv M p' i)‖ ≤
      3 * (3 * (E * ‖p - p'‖) * (3 * E + 3 * E)) := sum3_le fun i => by
    rw [norm_mul]
    exact mul_le_mul (hmd i) ((norm_add_le _ _).trans (add_le_add (hm hp i) (hm hp' i)))
      (norm_nonneg _) (by positivity)
  have hc : ‖(1 : ℂ) / (2 * (lam : ℂ))‖ ≤ 1 / 2 := by
    have e1 : (1 : ℂ) / (2 * (lam : ℂ)) = ((1 / (2 * lam) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0:ℝ) < 1 / (2 * lam) by positivity),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hI : ‖Complex.I / 2‖ = 1 / 2 := by simp
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hI]
  have u1 := mul_le_mul_of_nonneg_left t1 (by norm_num : (0:ℝ) ≤ 1 / 2)
  have u2 := mul_le_mul hc t2 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1 / 2)
  nlinarith [mul_nonneg hE hd, mul_nonneg (mul_nonneg hE hE) hd]

end PaperVerify.IM3

#print axioms PaperVerify.IM3.ray_alg
#print axioms PaperVerify.IM3.Kk_ratio
#print axioms PaperVerify.IM3.q0_lip
