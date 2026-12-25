import PaperVerify.IM3Win

/-!
# Pointwise comparison inside the window (continued)

* `win_pt`: a pointwise bound for the difference between the true integrand and the model;
* `win_pt2`: after inserting `|A_σ − A°| ≤ L_A|s|`, `‖M_σ − M°‖ ≤ L_M|s| + m₀` and `|s| ≤ r + d₀`, the bound is
  `≤ C((√k)⁻¹ + d₀ + m₀) e^{−ck(|x−y|² + |x−x(σ)|²)}`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

set_option maxHeartbeats 1000000 in
lemma win_pt {k : ℝ} (hk : 1 ≤ k) {lam E0 c₂ : ℝ} {M0 Ms : Mt} (hM0 : ‖M0‖ ≤ E0) (hl : E0 + 1 ≤ lam)
    (hc₂ : 0 < c₂) (hc₂' : c₂ ≤ 1) (h0 : ∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf M0 v).im)
    (hs : ∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf Ms v).im) (q y xs ps : E3) (hp : ‖ps‖ = 1) (Ss s : ℝ)
    (As A0 : ℂ) (x : E3) :
    ‖pk k y q (Nl lam M0) x * (chc (xs + s • ps) x * gp k As (Ss + s) (xs + s • ps) ps Ms x) -
      A0 * Complex.exp (Complex.I * k * ((Ss : ℂ) + (∑ i, ((ps i : ℝ) : ℂ) * (((y - xs) i : ℝ) : ℂ)) +
        mph lam M0 (ps + q) (y - xs - s • ps) (x - y)))‖ ≤
      Real.exp (-(c₂ / 4 * k * (‖x - y‖ + ‖x - (xs + s • ps)‖) ^ 2)) *
        (16 * ‖A0‖ * (‖x - y‖ + ‖x - (xs + s • ps)‖) ^ 2 + ‖As - A0‖ +
          ‖As‖ * (k * (‖Ms - M0‖ * (‖x - y‖ + ‖x - (xs + s • ps)‖) ^ 2 / 2))) := by
  have hk0 : 0 < k := by linarith
  obtain ⟨ra, hra⟩ : ∃ ra, ra = ‖x - y‖ := ⟨_, rfl⟩
  obtain ⟨rb, hrb⟩ : ∃ rb, rb = ‖x - (xs + s • ps)‖ := ⟨_, rfl⟩
  have hra0 : 0 ≤ ra := by rw [hra]; exact norm_nonneg _
  have hrb0 : 0 ≤ rb := by rw [hrb]; exact norm_nonneg _
  have c1 := ch_range (x - y)
  have c2 := ch_range (x - (xs + s • ps))
  have hχ0 : 0 ≤ ch (x - y) * ch (x - (xs + s • ps)) := mul_nonneg c1.1 c2.1
  have hχ1 : ch (x - y) * ch (x - (xs + s • ps)) ≤ 1 := by nlinarith [c1.1, c1.2, c2.1, c2.2]
  have e0 : pk k y q (Nl lam M0) x * (chc (xs + s • ps) x * gp k As (Ss + s) (xs + s • ps) ps Ms x) =
      ((ch (x - y) * ch (x - (xs + s • ps)) : ℝ) : ℂ) * As *
        Complex.exp (Complex.I * k * (ph 0 q (Nl lam M0) (x - y) +
          ph (Ss + s) ps Ms (x - (xs + s • ps)))) := by
    rw [pk, gp, gp, chc, chc, mul_add, Complex.exp_add]
    push_cast; ring
  have hpid := phase_id lam M0 Ms q y xs ps hp Ss s x
  -- the imaginary part
  have hN := qf_im_of_pos (Nl_pos hM0 hl) (x - y)
  have him_t : (ph 0 q (Nl lam M0) (x - y) + ph (Ss + s) ps Ms (x - (xs + s • ps))).im =
      (qf (Nl lam M0) (x - y)).im / 2 + (qf Ms (x - (xs + s • ps))).im / 2 := by
    rw [Complex.add_im, ph_im, ph_im]
  have e1 : (x - y) + (y - xs - s • ps) = x - (xs + s • ps) := by abel
  have him_m : ((Ss : ℂ) + (∑ i, ((ps i : ℝ) : ℂ) * (((y - xs) i : ℝ) : ℂ)) +
      mph lam M0 (ps + q) (y - xs - s • ps) (x - y)).im =
      (qf M0 (x - (xs + s • ps))).im / 2 - (qf M0 (x - y)).im / 2 + lam * ‖x - y‖ ^ 2 / 2 := by
    rw [Complex.add_im, Complex.add_im, dot_c, Complex.ofReal_im, Complex.ofReal_im, mph_im, e1]
    ring
  have hq0 : (qf M0 (x - y)).im ≤ E0 * ‖x - y‖ ^ 2 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans ((qf_norm M0 (x - y)).trans
      (mul_le_mul_of_nonneg_right hM0 (by positivity)))
  have hs' := hs (x - (xs + s • ps))
  have h0' := h0 (x - (xs + s • ps))
  rw [← hra] at hN hq0 him_m
  rw [← hrb] at hs' h0'
  have ht : c₂ / 2 * k * (ra ^ 2 + rb ^ 2) ≤
      k * (ph 0 q (Nl lam M0) (x - y) + ph (Ss + s) ps Ms (x - (xs + s • ps))).im := by
    rw [him_t]
    have : c₂ / 2 * (ra ^ 2 + rb ^ 2) ≤
        (qf (Nl lam M0) (x - y)).im / 2 + (qf Ms (x - (xs + s • ps))).im / 2 := by
      nlinarith [sq_nonneg ra, sq_nonneg rb]
    calc _ = k * (c₂ / 2 * (ra ^ 2 + rb ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hk0.le
  have hm : c₂ / 2 * k * (ra ^ 2 + rb ^ 2) ≤
      k * ((Ss : ℂ) + (∑ i, ((ps i : ℝ) : ℂ) * (((y - xs) i : ℝ) : ℂ)) +
        mph lam M0 (ps + q) (y - xs - s • ps) (x - y)).im := by
    rw [him_m]
    have : c₂ / 2 * (ra ^ 2 + rb ^ 2) ≤
        (qf M0 (x - (xs + s • ps))).im / 2 - (qf M0 (x - y)).im / 2 + lam * ra ^ 2 / 2 := by
      nlinarith [sq_nonneg ra, sq_nonneg rb]
    calc _ = k * (c₂ / 2 * (ra ^ 2 + rb ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hk0.le
  have key := cmp_exp hχ0 hχ1 As A0 _ _ hk0.le ht hm
  rw [e0]
  refine key.trans ?_
  rw [← hra, ← hrb]
  -- simplify the right-hand side
  have hd : ‖ph 0 q (Nl lam M0) (x - y) + ph (Ss + s) ps Ms (x - (xs + s • ps)) -
      ((Ss : ℂ) + (∑ i, ((ps i : ℝ) : ℂ) * (((y - xs) i : ℝ) : ℂ)) +
        mph lam M0 (ps + q) (y - xs - s • ps) (x - y))‖ ≤ ‖Ms - M0‖ * (ra + rb) ^ 2 / 2 := by
    rw [hpid, add_sub_cancel_left, norm_div]
    have a5 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [a5]
    have h1 := qf_norm (Ms - M0) (x - (xs + s • ps))
    rw [← hrb] at h1
    have h2 : ‖Ms - M0‖ * rb ^ 2 ≤ ‖Ms - M0‖ * (ra + rb) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrb0 (by linarith) 2) (norm_nonneg _)
    linarith
  have hχ : 1 - ch (x - y) * ch (x - (xs + s • ps)) ≤ 16 * (ra + rb) ^ 2 := by
    by_cases hin : ra ≤ 1 / 4 ∧ rb ≤ 1 / 4
    · rw [ch_one (by rw [← hra]; exact hin.1), ch_one (by rw [← hrb]; exact hin.2)]
      have : 0 ≤ 16 * (ra + rb) ^ 2 := by positivity
      linarith
    · have h3 : 1 / 4 < ra + rb := by
        by_contra hc
        push Not at hc
        exact hin ⟨by linarith, by linarith⟩
      nlinarith
  have hE : Real.exp (-(c₂ / 2 * k * (ra ^ 2 + rb ^ 2))) ≤
      Real.exp (-(c₂ / 4 * k * (ra + rb) ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have h4 : (ra + rb) ^ 2 ≤ 2 * (ra ^ 2 + rb ^ 2) := by nlinarith [sq_nonneg (ra - rb)]
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ c₂ / 4 * k)
    linarith
  have hA0 := norm_nonneg A0
  have hAs := norm_nonneg As
  have hr2 : 0 ≤ (ra + rb) ^ 2 := sq_nonneg _
  have hin : (1 - ch (x - y) * ch (x - (xs + s • ps))) * ‖A0‖ + ‖As - A0‖ +
      ‖As‖ * (k * ‖ph 0 q (Nl lam M0) (x - y) + ph (Ss + s) ps Ms (x - (xs + s • ps)) -
        ((Ss : ℂ) + (∑ i, ((ps i : ℝ) : ℂ) * (((y - xs) i : ℝ) : ℂ)) +
          mph lam M0 (ps + q) (y - xs - s • ps) (x - y))‖) ≤
      16 * ‖A0‖ * (ra + rb) ^ 2 + ‖As - A0‖ + ‖As‖ * (k * (‖Ms - M0‖ * (ra + rb) ^ 2 / 2)) := by
    have t1 : (1 - ch (x - y) * ch (x - (xs + s • ps))) * ‖A0‖ ≤ 16 * ‖A0‖ * (ra + rb) ^ 2 := by
      calc _ ≤ 16 * (ra + rb) ^ 2 * ‖A0‖ := mul_le_mul_of_nonneg_right hχ hA0
        _ = _ := by ring
    have t2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hk0.le) hAs
    linarith
  have hpos : 0 ≤ 16 * ‖A0‖ * (ra + rb) ^ 2 + ‖As - A0‖ +
      ‖As‖ * (k * (‖Ms - M0‖ * (ra + rb) ^ 2 / 2)) := by positivity
  exact (mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right hE hpos)

set_option maxHeartbeats 1000000 in
/-- After inserting the Lipschitz bounds in time -/
lemma win_pt2 {c₂ CA LA LM : ℝ} (hc₂ : 0 < c₂) (hc₂' : c₂ ≤ 1) (hCA : 0 ≤ CA) (hLA : 0 ≤ LA)
    (hLM : 0 ≤ LM) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k → ∀ (lam E0 : ℝ) (M0 Ms : Mt), ‖M0‖ ≤ E0 →
    E0 + 1 ≤ lam → (∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf M0 v).im) →
    (∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf Ms v).im) → ∀ (q y xs ps : E3), ‖ps‖ = 1 → ∀ (Ss s : ℝ)
    (As A0 : ℂ), ‖A0‖ ≤ CA → ‖As‖ ≤ CA → ‖As - A0‖ ≤ LA * |s| → ∀ m₀ : ℝ, 0 ≤ m₀ →
    ‖Ms - M0‖ ≤ LM * |s| + m₀ → ∀ x : E3,
    ‖pk k y q (Nl lam M0) x * (chc (xs + s • ps) x * gp k As (Ss + s) (xs + s • ps) ps Ms x) -
      A0 * Complex.exp (Complex.I * k * ((Ss : ℂ) + (∑ i, ((ps i : ℝ) : ℂ) * (((y - xs) i : ℝ) : ℂ)) +
        mph lam M0 (ps + q) (y - xs - s • ps) (x - y)))‖ ≤
      C * ((Real.sqrt k)⁻¹ + ‖y - xs‖ + m₀) *
        Real.exp (-(c₂ / 8 * k * (‖x - y‖ ^ 2 + ‖x - (xs + s • ps)‖ ^ 2))) := by
  obtain ⟨D, hD, HD⟩ := win_real (by positivity : 0 < c₂ / 4)
  refine ⟨D * (16 * CA + LA + CA * LM / 2 + CA * (LM + 1) / 2) + LA + 1, by positivity, ?_⟩
  intro k hk lam E0 M0 Ms hM0 hl h0 hs q y xs ps hp Ss s As A0 hA0 hAs hdA m₀ hm₀ hdM x
  have hk0 : 0 < k := by linarith
  have h1 := win_pt hk hM0 hl hc₂ hc₂' h0 hs q y xs ps hp Ss s As A0 x
  refine h1.trans ?_
  obtain ⟨ra, hra⟩ : ∃ ra, ra = ‖x - y‖ := ⟨_, rfl⟩
  obtain ⟨rb, hrb⟩ : ∃ rb, rb = ‖x - (xs + s • ps)‖ := ⟨_, rfl⟩
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, d₀ = ‖y - xs‖ := ⟨_, rfl⟩
  have hra0 : 0 ≤ ra := by rw [hra]; exact norm_nonneg _
  have hrb0 : 0 ≤ rb := by rw [hrb]; exact norm_nonneg _
  have hd0 : 0 ≤ d₀ := by rw [hd₀]; exact norm_nonneg _
  -- |s| ≤ r + d₀
  have hsb : |s| ≤ ra + rb + d₀ := by
    have e : s • ps = (x - y) + (y - xs) - (x - (xs + s • ps)) := by abel
    have h2 : ‖s • ps‖ = |s| := by rw [norm_smul, hp, mul_one, Real.norm_eq_abs]
    have n1 := norm_sub_le ((x - y) + (y - xs)) (x - (xs + s • ps))
    have n2 := norm_add_le (x - y) (y - xs)
    rw [← hrb] at n1
    rw [← hra, ← hd₀] at n2
    have h3 : ‖s • ps‖ ≤ ra + rb + d₀ := by
      rw [e]; linarith
    rw [← h2]; exact h3
  rw [← hra, ← hrb, ← hd₀]
  obtain ⟨r, hr⟩ : ∃ r, r = ra + rb := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  rw [← hr]
  have hsb' : |s| ≤ r + d₀ := by rw [hr]; exact hsb
  obtain ⟨w1, w2, w3, w4⟩ := HD k hk r hr0
  have hm0 : 0 ≤ LM * |s| + m₀ := (norm_nonneg _).trans hdM
  obtain ⟨Ex, hEx⟩ : ∃ Ex, Ex = Real.exp (-(c₂ / 4 * k * r ^ 2)) := ⟨_, rfl⟩
  obtain ⟨Ey, hEy⟩ : ∃ Ey, Ey = Real.exp (-(c₂ / 4 * k / 2 * r ^ 2)) := ⟨_, rfl⟩
  rw [← hEx, ← hEy] at w1 w2 w3 w4
  rw [← hEx]
  have hEx0 : 0 ≤ Ex := by rw [hEx]; exact (Real.exp_pos _).le
  have hEy0 : 0 ≤ Ey := by rw [hEy]; exact (Real.exp_pos _).le
  have hExy : Ex ≤ Ey := by
    rw [hEx, hEy]; refine Real.exp_le_exp.2 ?_
    have : 0 ≤ c₂ / 4 * k / 2 * r ^ 2 := by positivity
    linarith
  have hEyf : Ey ≤ Real.exp (-(c₂ / 8 * k * (ra ^ 2 + rb ^ 2))) := by
    rw [hEy]; refine Real.exp_le_exp.2 ?_
    have h4 : ra ^ 2 + rb ^ 2 ≤ r ^ 2 := by rw [hr]; nlinarith
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ c₂ / 8 * k)
    linarith
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hsi : 0 < (Real.sqrt k)⁻¹ := inv_pos.2 hs
  have hki : k⁻¹ ≤ (Real.sqrt k)⁻¹ := by
    have hsk : Real.sqrt k ≤ k := by
      have := Real.mul_self_sqrt hk0.le
      nlinarith [Real.one_le_sqrt.2 hk]
    exact inv_anti₀ hs hsk
  have hsi1 : (Real.sqrt k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hk)
  -- the terms multiplied by Ex
  have hbr : Ex * (16 * ‖A0‖ * r ^ 2 + ‖As - A0‖ + ‖As‖ * (k * (‖Ms - M0‖ * r ^ 2 / 2))) ≤
      Ex * (16 * CA * r ^ 2 + LA * (r + d₀) + CA * (k * ((LM * (r + d₀) + m₀) * r ^ 2 / 2))) := by
    refine mul_le_mul_of_nonneg_left ?_ hEx0
    have u1 : 16 * ‖A0‖ * r ^ 2 ≤ 16 * CA * r ^ 2 := by gcongr
    have u2 : ‖As - A0‖ ≤ LA * (r + d₀) := hdA.trans (mul_le_mul_of_nonneg_left hsb' hLA)
    have u3 : ‖Ms - M0‖ ≤ LM * (r + d₀) + m₀ :=
      hdM.trans (by linarith [mul_le_mul_of_nonneg_left hsb' hLM])
    have u4 : ‖As‖ * (k * (‖Ms - M0‖ * r ^ 2 / 2)) ≤
        CA * (k * ((LM * (r + d₀) + m₀) * r ^ 2 / 2)) := by gcongr
    linarith
  refine hbr.trans ?_
  have e : Ex * (16 * CA * r ^ 2 + LA * (r + d₀) + CA * (k * ((LM * (r + d₀) + m₀) * r ^ 2 / 2))) =
      16 * CA * (r ^ 2 * Ex) + LA * (r * Ex) + LA * d₀ * Ex + CA * LM / 2 * (k * r ^ 3 * Ex) +
        CA / 2 * (LM * d₀ + m₀) * (k * r ^ 2 * Ex) := by ring
  rw [e]
  have v1 : 16 * CA * (r ^ 2 * Ex) ≤ 16 * CA * (D * (Real.sqrt k)⁻¹ * Ey) := by
    refine mul_le_mul_of_nonneg_left (w1.trans ?_) (by positivity)
    gcongr
  have v2 : LA * (r * Ex) ≤ LA * (D * (Real.sqrt k)⁻¹ * Ey) := mul_le_mul_of_nonneg_left w2 hLA
  have v3 : LA * d₀ * Ex ≤ LA * d₀ * Ey := mul_le_mul_of_nonneg_left hExy (by positivity)
  have v4 : CA * LM / 2 * (k * r ^ 3 * Ex) ≤ CA * LM / 2 * (D * (Real.sqrt k)⁻¹ * Ey) :=
    mul_le_mul_of_nonneg_left w4 (by positivity)
  have v5 : CA / 2 * (LM * d₀ + m₀) * (k * r ^ 2 * Ex) ≤ CA / 2 * (LM * d₀ + m₀) * (D * Ey) :=
    mul_le_mul_of_nonneg_left w3 (by positivity)
  have p1 : 0 ≤ D * (16 * CA + LA + CA * LM / 2) * (d₀ + m₀) * Ey := by positivity
  have p2 : 0 ≤ D * (CA * (LM + 1) / 2) * (Real.sqrt k)⁻¹ * Ey := by positivity
  have p3 : 0 ≤ D * CA * (d₀ + LM * m₀) / 2 * Ey := by positivity
  have p4 : 0 ≤ (LA + 1) * ((Real.sqrt k)⁻¹ + m₀) * Ey := by positivity
  have p5 : 0 ≤ d₀ * Ey := by positivity
  have tot : 16 * CA * (r ^ 2 * Ex) + LA * (r * Ex) + LA * d₀ * Ex + CA * LM / 2 * (k * r ^ 3 * Ex) +
      CA / 2 * (LM * d₀ + m₀) * (k * r ^ 2 * Ex) ≤
      (D * (16 * CA + LA + CA * LM / 2 + CA * (LM + 1) / 2) + LA + 1) *
        ((Real.sqrt k)⁻¹ + d₀ + m₀) * Ey := by linarith
  refine tot.trans (mul_le_mul_of_nonneg_left hEyf (by positivity))

end PaperVerify.IM3

#print axioms PaperVerify.IM3.win_pt
#print axioms PaperVerify.IM3.win_pt2
