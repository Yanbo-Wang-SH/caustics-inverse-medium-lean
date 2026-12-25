import PaperVerify.IM3Low

/-!
# The difference of the wave-packet data in two media

* `near_data`: if `A₁ ≤ A₂` are `C¹` and `C²` bounds of `n₂ − n₁`, then on `[0,T]` the trajectories differ
  by `≤ CA₁`, and `M` and the amplitudes differ by `≤ CA₂`;
* `q1_norm`, `q2_norm`, `Qm_norm`: the model exponent `Q` is quadratic in `(D₀, e)`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

set_option maxHeartbeats 1000000 in
theorem near_data (𝒩 : CausticClass) : ∃ C : ℝ, 0 < C ∧ ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ A₁ A₂ : ℝ, CjBound 1 (n₂ - n₁) A₁ → CjBound 2 (n₂ - n₁) A₂ → A₁ ≤ A₂ → ∀ a b, St a b →
    ∀ X₁ Y₁ X₂ Y₂, LinSys (Wr n₁ a b) (wL 𝒩) X₁ Y₁ → LinSys (Wr n₂ a b) (wL 𝒩) X₂ Y₂ →
    Y₁ 0 = N0 → Y₂ 0 = N0 → ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 →
      ‖traj n₂ (a, b) σ - traj n₁ (a, b) σ‖ ≤ C * A₁ ∧
      ‖Mm X₂ Y₂ σ - Mm X₁ Y₁ σ‖ ≤ C * A₂ ∧ ‖AA X₂ Y₂ σ - AA X₁ Y₁ σ‖ ≤ C * A₂ := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨eV, heV⟩ : ∃ eV : ℝ, eV = eT (wL 𝒩) (Tb 𝒩) := ⟨_, rfl⟩
  have he1 : 1 ≤ eV := by rw [heV]; exact eT_ge _ hT
  obtain ⟨Ct, hCtd⟩ : ∃ Ct : ℝ, Ct = 2 * |𝒩.M 1| * Real.exp (max 1 (cG 𝒩 1) * Tb 𝒩) := ⟨_, rfl⟩
  have hCt : 0 ≤ Ct := by rw [hCtd]; positivity
  have hcg := cG_nonneg 𝒩 2
  obtain ⟨Cw, hCwd⟩ : ∃ Cw : ℝ, Cw = 9 * (cG 𝒩 2 * Ct + 4 * |𝒩.M 2|) := ⟨_, rfl⟩
  have hCw : 0 ≤ Cw := by rw [hCwd]; positivity
  obtain ⟨Cd, hCdd⟩ : ∃ Cd : ℝ, Cd = Cw * eV * Real.exp (max 1 (wL 𝒩) * Tb 𝒩) := ⟨_, rfl⟩
  have hCd : 0 ≤ Cd := by rw [hCdd]; positivity
  obtain ⟨Cm, hCmd⟩ : ∃ Cm : ℝ, Cm = (eV + eV ^ 3) * Cd := ⟨_, rfl⟩
  have hCm : 0 ≤ Cm := by rw [hCmd]; positivity
  obtain ⟨Ca, hCad⟩ : ∃ Ca : ℝ, Ca = Real.exp (3 / 2 * eV ^ 2 * Tb 𝒩) * (3 / 2 * Cm * Tb 𝒩) :=
    ⟨_, rfl⟩
  have hCa : 0 ≤ Ca := by rw [hCad]; positivity
  refine ⟨Ct + Cm + Ca + 1, by positivity, ?_⟩
  intro n₁ n₂ h₁ h₂ A₁ A₂ c1 c2 hA a b hSt X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂ σ h0 hσ
  have hA1 : 0 ≤ A₁ := (norm_nonneg _).trans (c1 0 (Nat.zero_le _) 0)
  have hA2 : 0 ≤ A₂ := hA1.trans hA
  have hGF : ∀ x, ‖GF n₂ x - GF n₁ x‖ ≤ 2 * (A₁ * |𝒩.M 1|) := fun x =>
    (GF_diff0 h₁ h₂ c1 x).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_abs_self _) hA1) (by norm_num))
  have hz : ∀ s, 0 ≤ s → s ≤ Tb 𝒩 → ‖traj n₂ (a, b) s - traj n₁ (a, b) s‖ ≤ Ct * A₁ := by
    intro s hs0 hs
    have := traj_diff h₁ h₂ hGF (traj_spec h₁.nic (a, b)).1 (traj_spec h₂.nic (a, b)).1 hs0 hs
    rw [(traj_spec h₁.nic (a, b)).2, (traj_spec h₂.nic (a, b)).2, sub_self, norm_zero, zero_add]
      at this
    refine this.trans (le_of_eq ?_)
    rw [hCtd]; ring
  have hW : ∀ s, 0 ≤ s → s ≤ Tb 𝒩 → ‖Wr n₂ a b s - Wr n₁ a b s‖ ≤ Cw * A₂ := by
    intro s hs0 hs
    have h3 := Hs_diff h₁ h₂ c2 (traj n₁ (a, b) s).1 (traj n₂ (a, b) s).1
    have h4 : ‖(traj n₂ (a, b) s).1 - (traj n₁ (a, b) s).1‖ ≤ Ct * A₂ :=
      ((norm_fst_le (traj n₂ (a, b) s - traj n₁ (a, b) s)).trans (hz s hs0 hs)).trans
        (mul_le_mul_of_nonneg_left hA hCt)
    have h5 : A₂ * 𝒩.M 2 ≤ A₂ * |𝒩.M 2| := mul_le_mul_of_nonneg_left (le_abs_self _) hA2
    have h6 := mul_le_mul_of_nonneg_left h4 hcg
    refine (show ‖Wr n₂ a b s - Wr n₁ a b s‖ ≤ _ from h3).trans ?_
    rw [hCwd]; nlinarith
  have hXY : ∀ s, 0 ≤ s → s ≤ Tb 𝒩 → ‖X₂ s - X₁ s‖ ≤ Cd * A₂ ∧ ‖Y₂ s - Y₁ s‖ ≤ Cd * A₂ := by
    intro s hs0 hs
    have h3 := lin_diff hL₁ hL₂ hT hW hs0 hs
    rw [hY₁, hY₂, sub_self, norm_zero, zero_add, ← heV] at h3
    have e : Cw * A₂ * eV * Real.exp (max 1 (wL 𝒩) * Tb 𝒩) = Cd * A₂ := by rw [hCdd]; ring
    rw [e] at h3
    exact h3
  have hM : ∀ s, 0 ≤ s → s ≤ Tb 𝒩 → ‖Mm X₂ Y₂ s - Mm X₁ Y₁ s‖ ≤ Cm * A₂ := by
    intro s hs0 hs
    obtain ⟨dx, dy⟩ := hXY s hs0 hs
    have b1 := (XY_le hL₁ hs0 hs).2.1
    have b2 := (XY_le hL₂ hs0 hs).2.1
    rw [← heV] at b1 b2
    have := Mm_diff hL₁ hL₂ s b1 b2 dx dy
    refine this.trans (le_of_eq ?_)
    rw [hCmd]; ring
  refine ⟨(hz σ h0 hσ).trans (mul_le_mul_of_nonneg_right (by linarith) hA1),
    (hM σ h0 hσ).trans (mul_le_mul_of_nonneg_right (by linarith) hA2), ?_⟩
  have b1 : ∀ s, 0 ≤ s → s ≤ σ → ‖Mm X₁ Y₁ s‖ ≤ eV ^ 2 := fun s hs0 hs => by
    rw [heV]; exact (XY_le hL₁ hs0 (hs.trans hσ)).2.2
  have b2 : ∀ s, 0 ≤ s → s ≤ σ → ‖Mm X₂ Y₂ s‖ ≤ eV ^ 2 := fun s hs0 hs => by
    rw [heV]; exact (XY_le hL₂ hs0 (hs.trans hσ)).2.2
  have h7 := AA_diff hL₁ hL₂ h0 b1 b2 (fun s hs0 hs => hM s hs0 (hs.trans hσ))
  have h8 : Real.exp (3 / 2 * eV ^ 2 * σ) * (3 / 2 * (Cm * A₂) * σ) ≤
      Real.exp (3 / 2 * eV ^ 2 * Tb 𝒩) * (3 / 2 * (Cm * A₂) * Tb 𝒩) := by
    refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hσ (by positivity)))
      (mul_le_mul_of_nonneg_left hσ (by positivity)) (by positivity) (Real.exp_pos _).le
  have e : Real.exp (3 / 2 * eV ^ 2 * Tb 𝒩) * (3 / 2 * (Cm * A₂) * Tb 𝒩) = Ca * A₂ := by
    rw [hCad]; ring
  rw [e] at h8
  exact (h7.trans h8).trans (mul_le_mul_of_nonneg_right (by linarith) hA2)

/-! ## Bounds for `Q` -/

lemma q1_norm {M : Mt} {E lam : ℝ} (hM : ‖M‖ ≤ E) (hl : 1 ≤ lam) (e D0 : E3) {ps : E3}
    (hp : ‖ps‖ = 1) : ‖q1 lam M e D0 ps‖ ≤ (9 * E + 9 * E * (1 + 3 * E)) * (‖e‖ + ‖D0‖) := by
  have hE : 0 ≤ E := (norm_nonneg _).trans hM
  have hmD : ∀ i, ‖mv M D0 i‖ ≤ 3 * (E * ‖D0‖) := fun i => (mv_norm_le M D0 i).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (by norm_num))
  have hmp : ∀ i, ‖mv M ps i‖ ≤ 3 * E := fun i => (mv_norm_le M ps i).trans (by
    rw [hp, mul_one]; exact mul_le_mul_of_nonneg_left hM (by norm_num))
  have hpi : ∀ i, ‖((ps i : ℝ) : ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real]; exact (PiLp.norm_apply_le ps i).trans hp.le
  have hei : ∀ i, ‖((e i : ℝ) : ℂ)‖ ≤ ‖e‖ := fun i => by
    rw [Complex.norm_real]; exact PiLp.norm_apply_le e i
  have t1 : ‖∑ i, ((ps i : ℝ) : ℂ) * mv M D0 i‖ ≤ 3 * (1 * (3 * (E * ‖D0‖))) := sum3_le fun i => by
    rw [norm_mul]; exact mul_le_mul (hpi i) (hmD i) (norm_nonneg _) zero_le_one
  have t2 : ‖∑ i, (((e i : ℝ) : ℂ) + mv M D0 i) * mv M ps i‖ ≤
      3 * ((‖e‖ + 3 * (E * ‖D0‖)) * (3 * E)) := sum3_le fun i => by
    rw [norm_mul]
    exact mul_le_mul ((norm_add_le _ _).trans (add_le_add (hei i) (hmD i))) (hmp i)
      (norm_nonneg _) (by positivity)
  have hc : ‖(1 : ℂ) / (lam : ℂ)‖ ≤ 1 := by
    have e1 : (1 : ℂ) / (lam : ℂ) = ((1 / lam : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 1 / lam by positivity),
      div_le_one (by linarith)]
    exact hl
  rw [q1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
  have s2 := mul_le_mul hc t2 (norm_nonneg _) zero_le_one
  have hD := norm_nonneg D0
  have he := norm_nonneg e
  nlinarith [mul_nonneg hE hD, mul_nonneg hE he, mul_nonneg (mul_nonneg hE hE) hD]

lemma q2_norm {M : Mt} {E lam : ℝ} (hM : ‖M‖ ≤ E) (hl : 1 ≤ lam) (e D0 : E3) :
    ‖q2 lam M e D0‖ ≤ (9 / 2 * E + 3 / 2 * (1 + 3 * E) ^ 2) * (‖e‖ + ‖D0‖) ^ 2 := by
  have hE : 0 ≤ E := (norm_nonneg _).trans hM
  have hD := norm_nonneg D0
  have he := norm_nonneg e
  have hmD : ∀ i, ‖mv M D0 i‖ ≤ 3 * (E * ‖D0‖) := fun i => (mv_norm_le M D0 i).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (by norm_num))
  have hDi : ∀ i, ‖((D0 i : ℝ) : ℂ)‖ ≤ ‖D0‖ := fun i => by
    rw [Complex.norm_real]; exact PiLp.norm_apply_le D0 i
  have hei : ∀ i, ‖((e i : ℝ) : ℂ)‖ ≤ ‖e‖ := fun i => by
    rw [Complex.norm_real]; exact PiLp.norm_apply_le e i
  have t1 : ‖∑ i, ((D0 i : ℝ) : ℂ) * mv M D0 i‖ ≤ 3 * (‖D0‖ * (3 * (E * ‖D0‖))) :=
    sum3_le fun i => by
      rw [norm_mul]; exact mul_le_mul (hDi i) (hmD i) (norm_nonneg _) hD
  have t2 : ‖∑ i, (((e i : ℝ) : ℂ) + mv M D0 i) ^ 2‖ ≤ 3 * ((‖e‖ + 3 * (E * ‖D0‖)) ^ 2) :=
    sum3_le fun i => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le _ _).trans (add_le_add (hei i) (hmD i))) 2
  have hc : ‖(1 : ℂ) / (2 * (lam : ℂ))‖ ≤ 1 / 2 := by
    have e1 : (1 : ℂ) / (2 * (lam : ℂ)) = ((1 / (2 * lam) : ℝ) : ℂ) := by push_cast; ring
    rw [e1, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0:ℝ) < 1 / (2 * lam) by positivity),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hI : ‖Complex.I / 2‖ = 1 / 2 := by simp
  rw [q2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hI]
  have s1 := mul_le_mul_of_nonneg_left t1 (by norm_num : (0:ℝ) ≤ 1 / 2)
  have s2 := mul_le_mul hc t2 (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1 / 2)
  have k1 : ‖e‖ + 3 * (E * ‖D0‖) ≤ (1 + 3 * E) * (‖e‖ + ‖D0‖) := by nlinarith [mul_nonneg hE he]
  have k2 : (‖e‖ + 3 * (E * ‖D0‖)) ^ 2 ≤ ((1 + 3 * E) * (‖e‖ + ‖D0‖)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) k1 2
  have k3 : ‖D0‖ * (3 * (E * ‖D0‖)) ≤ 3 * E * (‖e‖ + ‖D0‖) ^ 2 := by
    nlinarith [mul_nonneg hE (mul_nonneg he hD), mul_nonneg hE (mul_nonneg he he)]
  nlinarith

/-- `|Q| ≤ C(|e|+|D₀|)²` -/
lemma Qm_norm {M : Mt} {E lam c : ℝ} (hM : ‖M‖ ≤ E) (hl : 1 ≤ lam) (e D0 : E3) {ps : E3}
    (hp : ‖ps‖ = 1) (hc : 0 < c) (hq : (q0 lam M ps).re ≤ -c) :
    ‖Qm lam M e D0 ps‖ ≤ (9 / 2 * E + 3 / 2 * (1 + 3 * E) ^ 2 +
      (9 * E + 9 * E * (1 + 3 * E)) ^ 2 / (4 * c)) * (‖e‖ + ‖D0‖) ^ 2 := by
  have h1 := q1_norm hM hl e D0 hp
  have h2 := q2_norm hM hl e D0
  have hE : 0 ≤ E := (norm_nonneg _).trans hM
  have h0 : c ≤ ‖q0 lam M ps‖ := by
    have := Complex.abs_re_le_norm (q0 lam M ps)
    have h3 : c ≤ |(q0 lam M ps).re| := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  rw [Qm]
  refine (norm_sub_le _ _).trans ?_
  have h4 : ‖q1 lam M e D0 ps ^ 2 / (4 * q0 lam M ps)‖ ≤
      ((9 * E + 9 * E * (1 + 3 * E)) * (‖e‖ + ‖D0‖)) ^ 2 / (4 * c) := by
    rw [norm_div, norm_pow, norm_mul]
    have h5 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h5]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity)
      (by linarith)
  have e5 : ((9 * E + 9 * E * (1 + 3 * E)) * (‖e‖ + ‖D0‖)) ^ 2 / (4 * c) =
      (9 * E + 9 * E * (1 + 3 * E)) ^ 2 / (4 * c) * (‖e‖ + ‖D0‖) ^ 2 := by ring
  rw [e5] at h4
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.near_data
#print axioms PaperVerify.IM3.Qm_norm
