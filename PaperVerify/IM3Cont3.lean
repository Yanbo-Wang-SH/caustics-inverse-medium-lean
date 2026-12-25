import PaperVerify.IM3Cont2

/-!
# Preparation for removing the `2π` ambiguity

* `Eph_contOn`: `Eph` is continuous in all its arguments (where `q₀ ≠ 0`); `Eph_self`;
* `two_pi`: if `F` is continuous, `F(t₁) = 0` and `|e^F − 1| ≤ 1/8`, then `|F(t₀)| ≤ 2|e^{F(t₀)} − 1|`;
* `cont_of_lip`; `exists_perp`; the family of rays `apath`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

section

variable {I : Set ℝ} {M : ℝ → Mt} {v w e D : ℝ → E3}

lemma cOn_sum {f : Fin 3 → ℝ → ℂ} (h : ∀ i, ContinuousOn (f i) I) :
    ContinuousOn (fun t => ∑ i, f i t) I := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

lemma c_coord (hv : ContinuousOn v I) (i : Fin 3) :
    ContinuousOn (fun t => ((v t i : ℝ) : ℂ)) I :=
  Complex.continuous_ofReal.comp_continuousOn
    ((EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).continuous.comp_continuousOn hv)

lemma c_entry (hM : ContinuousOn M I) (i j : Fin 3) : ContinuousOn (fun t => M t i j) I :=
  (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hM)

lemma c_mv (hM : ContinuousOn M I) (hv : ContinuousOn v I) (i : Fin 3) :
    ContinuousOn (fun t => mv (M t) (v t) i) I := by
  unfold mv
  exact cOn_sum fun j => (c_entry hM i j).mul (c_coord hv j)

lemma c_q0 (lam : ℝ) (hM : ContinuousOn M I) (hv : ContinuousOn v I) :
    ContinuousOn (fun t => q0 lam (M t) (v t)) I := by
  unfold q0
  exact (continuousOn_const.mul (cOn_sum fun i =>
    (c_coord hv i).mul (c_mv hM hv i))).sub
    (continuousOn_const.mul (cOn_sum fun i => (c_mv hM hv i).pow 2))

lemma c_q1 (lam : ℝ) (hM : ContinuousOn M I) (he : ContinuousOn e I) (hD : ContinuousOn D I)
    (hv : ContinuousOn v I) : ContinuousOn (fun t => q1 lam (M t) (e t) (D t) (v t)) I := by
  unfold q1
  exact (continuousOn_const.mul (cOn_sum fun i =>
    (c_coord hv i).mul (c_mv hM hD i))).add
    (continuousOn_const.mul (cOn_sum fun i =>
      ((c_coord he i).add (c_mv hM hD i)).mul (c_mv hM hv i)))

lemma c_q2 (lam : ℝ) (hM : ContinuousOn M I) (he : ContinuousOn e I) (hD : ContinuousOn D I) :
    ContinuousOn (fun t => q2 lam (M t) (e t) (D t)) I := by
  unfold q2
  exact (continuousOn_const.mul (cOn_sum fun i =>
    (c_coord hD i).mul (c_mv hM hD i))).sub
    (continuousOn_const.mul (cOn_sum fun i =>
      ((c_coord he i).add (c_mv hM hD i)).pow 2))

lemma c_Qm (lam : ℝ) (hM : ContinuousOn M I) (he : ContinuousOn e I) (hD : ContinuousOn D I)
    (hv : ContinuousOn v I) (hq : ∀ t ∈ I, q0 lam (M t) (v t) ≠ 0) :
    ContinuousOn (fun t => Qm lam (M t) (e t) (D t) (v t)) I := by
  unfold Qm
  exact (c_q2 lam hM he hD).sub (((c_q1 lam hM he hD hv).pow 2).div
    (continuousOn_const.mul (c_q0 lam hM hv)) fun t ht => mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) (hq t ht))

lemma c_ph {s : ℝ → ℝ} {p d : ℝ → E3} (hs : ContinuousOn s I) (hp : ContinuousOn p I)
    (hd : ContinuousOn d I) :
    ContinuousOn (fun t => ((s t : ℝ) : ℂ) + ∑ i, ((p t i : ℝ) : ℂ) * ((d t i : ℝ) : ℂ)) I :=
  (Complex.continuous_ofReal.comp_continuousOn hs).add
    (cOn_sum fun i => (c_coord hp i).mul (c_coord hd i))

lemma Eph_contOn (k lam : ℝ) {u₁ u₂ : ℝ → E3 × E3} {s₁ s₂ : ℝ → ℝ} (hu₁ : ContinuousOn u₁ I)
    (hu₂ : ContinuousOn u₂ I) (hs₁ : ContinuousOn s₁ I) (hs₂ : ContinuousOn s₂ I)
    (hM : ContinuousOn M I) (hq : ∀ t ∈ I, q0 lam (M t) (u₂ t).2 ≠ 0) :
    ContinuousOn (fun t => Eph k lam (u₁ t) (u₂ t) (s₁ t) (s₂ t) (M t)) I := by
  have x1 : ContinuousOn (fun t => (u₁ t).1) I := continuous_fst.comp_continuousOn hu₁
  have p1 : ContinuousOn (fun t => (u₁ t).2) I := continuous_snd.comp_continuousOn hu₁
  have x2 : ContinuousOn (fun t => (u₂ t).1) I := continuous_fst.comp_continuousOn hu₂
  have p2 : ContinuousOn (fun t => (u₂ t).2) I := continuous_snd.comp_continuousOn hu₂
  have d12 : ContinuousOn (fun t => (u₁ t).1 - (u₂ t).1) I := x1.sub x2
  have d11 : ContinuousOn (fun t => (u₁ t).1 - (u₁ t).1) I := x1.sub x1
  have e21 : ContinuousOn (fun t => (u₂ t).2 + -(u₁ t).2) I := p2.add p1.neg
  have A := c_ph hs₂ p2 d12
  have B := c_ph hs₁ p1 d11
  have Q := c_Qm lam hM e21 d12 p2 hq
  have R := ((continuousOn_const (c := Complex.I * (k : ℂ))).mul (A.sub B)).add
    ((continuousOn_const (c := (k : ℂ))).mul Q)
  refine R.congr fun t _ => ?_
  simp only [Eph, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]

end

lemma Eph_self (k lam : ℝ) (z : E3 × E3) (S : ℝ) (M0 : Mt) : Eph k lam z z S S M0 = 0 := by
  simp only [Eph, sub_self, add_neg_cancel, Qm_zero, mul_zero, add_zero]

lemma two_pi {F : ℝ → ℂ} {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁) (hc : ContinuousOn F (Icc t₀ t₁))
    (h1 : F t₁ = 0) (hb : ∀ t ∈ Icc t₀ t₁, ‖Complex.exp (F t) - 1‖ ≤ 1 / 8) :
    ‖F t₀‖ ≤ 2 * ‖Complex.exp (F t₀) - 1‖ := by
  have key : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z‖ ≤ ‖Complex.exp z - 1‖ + ‖z‖ ^ 2 := by
    intro z hz
    have h2 := Complex.norm_exp_sub_one_sub_id_le hz
    have e : z = (Complex.exp z - 1) - (Complex.exp z - 1 - z) := by ring
    have h3 := norm_sub_le (Complex.exp z - 1) (Complex.exp z - 1 - z)
    rw [← e] at h3
    linarith
  have claim : ∀ t ∈ Icc t₀ t₁, ‖F t‖ < 1 / 2 := by
    intro t ht
    by_contra hcon
    push Not at hcon
    have hc' : ContinuousOn (fun s => ‖F s‖) (Icc t t₁) :=
      (hc.mono (Icc_subset_Icc_left ht.1)).norm
    have hmem : (1 / 2 : ℝ) ∈ Icc ‖F t₁‖ ‖F t‖ := ⟨by rw [h1, norm_zero]; norm_num, hcon⟩
    obtain ⟨s, hs, hFs⟩ := intermediate_value_Icc' ht.2 hc' hmem
    have hFs' : ‖F s‖ = 1 / 2 := hFs
    have h4 := key (F s) (by rw [hFs']; norm_num)
    have h5 := hb s ⟨ht.1.trans hs.1, hs.2⟩
    rw [hFs'] at h4
    norm_num at h4
    linarith
  have h6 := claim t₀ ⟨le_rfl, h01⟩
  have h7 := key (F t₀) (by linarith)
  have h8 : ‖F t₀‖ ^ 2 ≤ ‖F t₀‖ / 2 := by nlinarith [norm_nonneg (F t₀)]
  linarith

lemma cont_of_lip {X : Type*} [NormedAddCommGroup X] {f : ℝ → X} {g : ℝ → ℝ} {h : ℝ → E3}
    {I : Set ℝ} {C : ℝ} (hg : ContinuousOn g I) (hh : ContinuousOn h I)
    (hb : ∀ t ∈ I, ∀ t' ∈ I, ‖f t' - f t‖ ≤ C * (|g t' - g t| + ‖h t' - h t‖)) :
    ContinuousOn f I := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hC : 0 < |C| + 1 := by positivity
  obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.continuousOn_iff.1 hg t ht (ε / (2 * (|C| + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.continuousOn_iff.1 hh t ht (ε / (2 * (|C| + 1))) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t' ht' hd => ?_⟩
  have h1 := H₁ t' ht' (hd.trans_le (min_le_left _ _))
  have h2 := H₂ t' ht' (hd.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at h1
  rw [dist_eq_norm] at h2 ⊢
  have h3 := hb t ht t' ht'
  have h4 : |g t' - g t| + ‖h t' - h t‖ < ε / (|C| + 1) := by
    have e : ε / (|C| + 1) = ε / (2 * (|C| + 1)) + ε / (2 * (|C| + 1)) := by field_simp; ring
    linarith
  have h5 : 0 ≤ |g t' - g t| + ‖h t' - h t‖ := by positivity
  have h6 : C * (|g t' - g t| + ‖h t' - h t‖) ≤ (|C| + 1) * (|g t' - g t| + ‖h t' - h t‖) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) h5
  have h7 : (|C| + 1) * (|g t' - g t| + ‖h t' - h t‖) < ε := by
    rwa [lt_div_iff₀ hC, mul_comm] at h4
  linarith

/-- A unit vector orthogonal to `b` -/
lemma exists_perp (b : E3) : ∃ e : E3, ‖e‖ = 1 ∧ ⟪e, b⟫ = 0 := by
  have i0 : ∀ v : E3, ⟪(EuclideanSpace.single 0 (1:ℝ) : E3), v⟫ = v 0 := fun v => by
    simp [EuclideanSpace.inner_single_left]
  have i1 : ∀ v : E3, ⟪(EuclideanSpace.single 1 (1:ℝ) : E3), v⟫ = v 1 := fun v => by
    simp [EuclideanSpace.inner_single_left]
  by_cases hs : b 0 ^ 2 + b 1 ^ 2 = 0
  · have hb0 : b 0 = 0 := by nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]
    exact ⟨EuclideanSpace.single 0 1, by rw [norm_sgl, norm_one], by rw [i0, hb0]⟩
  · have hpos : 0 < b 0 ^ 2 + b 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hs)
    obtain ⟨w, hw⟩ : ∃ w : E3, w = (-b 1) • (EuclideanSpace.single 0 (1:ℝ) : E3) +
        (b 0) • (EuclideanSpace.single 1 (1:ℝ) : E3) := ⟨_, rfl⟩
    have w0 : w 0 = -b 1 := by rw [hw]; simp
    have w1 : w 1 = b 0 := by rw [hw]; simp
    have hwb : ⟪w, b⟫ = 0 := by
      rw [hw, inner_add_left, real_inner_smul_left, real_inner_smul_left, i0, i1]; ring
    have hww : ‖w‖ ^ 2 = b 0 ^ 2 + b 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rewrite 1 [hw]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, i0, i1, w0, w1]; ring
    have hwn : ‖w‖ = Real.sqrt (b 0 ^ 2 + b 1 ^ 2) := by
      rw [← hww, Real.sqrt_sq (norm_nonneg _)]
    have hsq : 0 < Real.sqrt (b 0 ^ 2 + b 1 ^ 2) := Real.sqrt_pos.2 hpos
    refine ⟨(Real.sqrt (b 0 ^ 2 + b 1 ^ 2))⁻¹ • w, ?_, ?_⟩
    · rw [norm_smul, hwn, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsq), inv_mul_cancel₀ hsq.ne']
    · rw [real_inner_smul_left, hwb, mul_zero]

/-- The starting points of the family of rays -/
noncomputable def apath (e b : E3) (t : ℝ) : E3 := t • e - Real.sqrt (9 / 4 - t ^ 2) • b

lemma apath_cont (e b : E3) : Continuous (apath e b) := by
  unfold apath
  exact (continuous_id.smul continuous_const).sub
    ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).smul continuous_const)

lemma apath_St {e b : E3} (he : ‖e‖ = 1) (hb : ‖b‖ = 1) (heb : ⟪e, b⟫ = 0) {t : ℝ}
    (ht : t ^ 2 ≤ 5 / 4) :
    St (apath e b t) b ∧ ⟪apath e b t, b⟫ = -Real.sqrt (9 / 4 - t ^ 2) ∧
      ⟪apath e b t, b⟫ ≤ -1 := by
  have h1 : (0:ℝ) ≤ 9 / 4 - t ^ 2 := by linarith
  have hs := Real.sq_sqrt h1
  have e1 : ⟪apath e b t, b⟫ = -Real.sqrt (9 / 4 - t ^ 2) := by
    rw [apath, inner_sub_left, real_inner_smul_left, real_inner_smul_left, heb,
      real_inner_self_eq_norm_sq, hb]; ring
  have h2 : 1 ≤ Real.sqrt (9 / 4 - t ^ 2) := by
    rw [Real.one_le_sqrt]; linarith
  refine ⟨⟨?_, hb⟩, e1, by rw [e1]; linarith⟩
  have h3 : ‖apath e b t‖ ^ 2 = 9 / 4 := by
    rw [apath, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, heb, norm_smul,
      norm_smul, he, hb, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs, hs]
    ring
  have := norm_nonneg (apath e b t)
  nlinarith

/-- A straight line that does not meet `Ω₀`: the trajectories in the two media agree -/
lemma free_same {𝒩 : CausticClass} {n₁ n₂ : E3 → ℝ} (h₁ : 𝒩.mem n₁) (h₂ : 𝒩.mem n₂) {a b : E3}
    (hSt : St a b) (hq : 9 / 4 - ⟪a, b⟫ ^ 2 > 𝒩.r₀ ^ 2) :
    traj n₂ (a, b) = traj n₁ (a, b) := by
  have hl : ∀ σ : ℝ, 𝒩.r₀ < ‖a + σ • b‖ := fun σ => by
    have e : ‖a + σ • b‖ ^ 2 = 9 / 4 - ⟪a, b⟫ ^ 2 + (σ + ⟪a, b⟫) ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hSt.a1, hSt.b1, Real.norm_eq_abs,
        mul_one, sq_abs]
      ring
    have h3 : 𝒩.r₀ ^ 2 < ‖a + σ • b‖ ^ 2 := by
      rw [e]; nlinarith [sq_nonneg (σ + ⟪a, b⟫)]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3
  have e1 := traj_eq h₁.nic (line_traj h₁.nic hl)
  have e2 := traj_eq h₂.nic (line_traj h₂.nic hl)
  simp only [zero_smul, add_zero] at e1 e2
  rw [e1, e2]

end PaperVerify.IM3

#print axioms PaperVerify.IM3.Eph_contOn
#print axioms PaperVerify.IM3.two_pi
#print axioms PaperVerify.IM3.exists_perp
#print axioms PaperVerify.IM3.free_same
