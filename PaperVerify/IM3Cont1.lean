import PaperVerify.IM3RayC

/-!
# Continuity of the exit time in the starting point (used to remove the `2π` ambiguity)

* `exit_unique_T`: the time `σ > 0` with `|x(σ)| = 3/2` is unique;
* `TsF`: the exit time (as a chosen function); `TsF_cont`: it is continuous in the starting point `a`
  (with `b` fixed);
* `traj_lip_a`: trajectories are Lipschitz in the starting point.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

open Classical in
/-- The exit time -/
noncomputable def TsF (𝒩 : CausticClass) (n : E3 → ℝ) (a b : E3) : ℝ :=
  if h : ∃ Ts, ExitT 𝒩 n a b Ts then h.choose else 0

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a a' b : E3}

lemma TsF_spec (hSt : St a b) (hn : 𝒩.mem n) (hab : ⟪a, b⟫ ≤ -1) :
    ExitT 𝒩 n a b (TsF 𝒩 n a b) := by
  rw [TsF, dif_pos (exit_exists hSt hn hab)]
  exact (exit_exists hSt hn hab).choose_spec

lemma two_roots (hSt : St a b) (hn : 𝒩.mem n) {s₁ s₂ : ℝ} (h1 : 0 < s₁) (h12 : s₁ < s₂)
    (g1 : ‖(traj n (a, b) s₁).1‖ = 3 / 2) (g2 : ‖(traj n (a, b) s₂).1‖ = 3 / 2) : False := by
  have hz := (traj_spec hn.nic (a, b)).1
  have hc : Continuous fun s => ‖(traj n (a, b) s).1‖ ^ 2 :=
    continuous_iff_continuousAt.2 fun s => (hz.dsq s).continuousAt
  have hg0 : ‖(traj n (a, b) 0).1‖ ^ 2 = ‖(traj n (a, b) s₁).1‖ ^ 2 := by
    rw [(St.zero hn).1, hSt.a1, g1]
  have hg1 : ‖(traj n (a, b) s₁).1‖ ^ 2 = ‖(traj n (a, b) s₂).1‖ ^ 2 := by rw [g1, g2]
  obtain ⟨c₁, hc₁, e₁⟩ := exists_hasDerivAt_eq_zero h1 hc.continuousOn hg0
    (fun x _ => hz.dsq x)
  obtain ⟨c₂, hc₂, e₂⟩ := exists_hasDerivAt_eq_zero h12 hc.continuousOn hg1
    (fun x _ => hz.dsq x)
  have h3 := qq_mono hSt hn (by linarith [hc₁.2, hc₂.1] : c₁ ≤ c₂)
  rw [qq, qq] at h3
  have hμ := 𝒩.μ_pos
  have h4 : 0 < 𝒩.μ / 2 * (c₂ - c₁) := mul_pos (by positivity) (by linarith [hc₁.2, hc₂.1])
  linarith

lemma exit_unique_T (hSt : St a b) (hn : 𝒩.mem n) {σ : ℝ} (hσ : 0 < σ)
    (hg : ‖(traj n (a, b) σ).1‖ = 3 / 2) {Ts : ℝ} (hE : ExitT 𝒩 n a b Ts) : σ = Ts := by
  have hTs : 0 < Ts := (tauE_pos hn).trans_le hE.1
  rcases lt_trichotomy σ Ts with h | h | h
  · exact (two_roots hSt hn hσ h hg hE.2.2.1).elim
  · exact h
  · exact (two_roots hSt hn hTs h hE.2.2.1 hg).elim

lemma traj_lip_a (hn : 𝒩.mem n) (a a' b : E3) {σ : ℝ} (h0 : 0 ≤ σ) (hσ : σ ≤ Tb 𝒩) :
    ‖traj n (a', b) σ - traj n (a, b) σ‖ ≤
      ‖a' - a‖ * Real.exp (max 1 (cG 𝒩 1) * Tb 𝒩) := by
  have h1 := traj_diff hn hn (ε := 0) (fun x => by rw [sub_self, norm_zero])
    (traj_spec hn.nic (a, b)).1 (traj_spec hn.nic (a', b)).1 h0 hσ
  rw [(traj_spec hn.nic (a, b)).2, (traj_spec hn.nic (a', b)).2, add_zero] at h1
  have e : ‖((a', b) : E3 × E3) - (a, b)‖ = ‖a' - a‖ := by
    rw [Prod.norm_def]
    simp
  rw [e] at h1
  exact h1

set_option maxHeartbeats 1000000 in
theorem TsF_cont (hn : 𝒩.mem n) (ha : St a b) (hab : ⟪a, b⟫ ≤ -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a', St a' b → ⟪a', b⟫ ≤ -1 → ‖a' - a‖ < δ →
      |TsF 𝒩 n a' b - TsF 𝒩 n a b| ≤ ε := by
  have hE := TsF_spec ha hn hab
  obtain ⟨Ts, hTsd⟩ : ∃ Ts : ℝ, Ts = TsF 𝒩 n a b := ⟨_, rfl⟩
  rw [← hTsd] at hE ⊢
  have hτ := tauE_pos hn
  have hμ := 𝒩.μ_pos
  have hM := M0_ge hn
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨hlo, hhi, hfree, -, -⟩ := cross_self ha hn hE
  obtain ⟨hp1, hwin⟩ := win_free hn ha hτ.le hfree
  have hE' := hE
  obtain ⟨-, -, hnT, hqT⟩ := hE'
  have hTs : 0 < Ts := hτ.trans_le hlo
  obtain ⟨q, hqd⟩ : ∃ q : ℝ, q = qq n a b Ts := ⟨_, rfl⟩
  rw [← hqd] at hqT
  have hq : 0 < q := lt_of_lt_of_le (by positivity) hqT
  obtain ⟨ε', hε'd⟩ : ∃ ε' : ℝ, ε' = min ε (min (tauE 𝒩) q) := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [hε'd]; exact lt_min hε (lt_min hτ hq)
  have hε1 : ε' ≤ ε := by rw [hε'd]; exact min_le_left _ _
  have hε2 : ε' ≤ tauE 𝒩 := by rw [hε'd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε' ≤ q := by rw [hε'd]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R, hRd⟩ : ∃ R : ℝ, R = 3 / 2 + 𝒩.M 0 * Tb 𝒩 := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRd]; positivity
  obtain ⟨eK, heKd⟩ : ∃ eK : ℝ, eK = Real.exp (max 1 (cG 𝒩 1) * Tb 𝒩) := ⟨_, rfl⟩
  have heK : 0 < eK := by rw [heKd]; positivity
  refine ⟨ε' * q / (2 * R * eK + 1), by positivity, ?_⟩
  intro a' ha' hab' hd
  have hgs : ∀ s, |s| ≤ tauE 𝒩 → ‖(traj n (a, b) (Ts + s)).1‖ ^ 2 = 9 / 4 + 2 * s * q + s ^ 2 := by
    intro s hs
    rw [(hwin s hs).1]
    show ‖(traj n (a, b) Ts).1 + s • (traj n (a, b) Ts).2‖ ^ 2 = _
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, hp1, hnT, Real.norm_eq_abs, mul_one,
      sq_abs, hqd, qq]
    ring
  have hcmp : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 →
      |‖(traj n (a', b) σ).1‖ ^ 2 - ‖(traj n (a, b) σ).1‖ ^ 2| < ε' * q := by
    intro σ h0 hσ
    have b1 := ha.x_bd hn h0 hσ
    have b2 := ha'.x_bd hn h0 hσ
    rw [← hRd] at b1 b2
    have b3 : ‖(traj n (a', b) σ).1 - (traj n (a, b) σ).1‖ ≤ ‖a' - a‖ * eK := by
      rw [heKd]
      exact (norm_fst_le (traj n (a', b) σ - traj n (a, b) σ)).trans (traj_lip_a hn a a' b h0 hσ)
    have b4 := abs_norm_sub_norm_le (traj n (a', b) σ).1 (traj n (a, b) σ).1
    have e : ‖(traj n (a', b) σ).1‖ ^ 2 - ‖(traj n (a, b) σ).1‖ ^ 2 =
        (‖(traj n (a', b) σ).1‖ - ‖(traj n (a, b) σ).1‖) *
          (‖(traj n (a', b) σ).1‖ + ‖(traj n (a, b) σ).1‖) := by ring
    rw [e, abs_mul]
    have b5 : |‖(traj n (a', b) σ).1‖ + ‖(traj n (a, b) σ).1‖| ≤ 2 * R := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have b6 := mul_le_mul (b4.trans b3) b5 (abs_nonneg _) (by positivity)
    have b7 : ‖a' - a‖ * eK * (2 * R) < ε' * q := by
      have h1 : ‖a' - a‖ * (2 * R * eK + 1) < ε' * q := by
        rwa [lt_div_iff₀ (by positivity)] at hd
      nlinarith [norm_nonneg (a' - a)]
    linarith
  have hT1 : 0 ≤ Ts - ε' := by linarith
  have hT2 : Ts + ε' ≤ Tb 𝒩 := by linarith
  have gm := hgs (-ε') (by rw [abs_neg, abs_of_pos hε']; exact hε2)
  have gp := hgs ε' (by rw [abs_of_pos hε']; exact hε2)
  rw [← sub_eq_add_neg] at gm
  have cm := abs_lt.1 (hcmp (Ts - ε') hT1 (by linarith))
  have cp := abs_lt.1 (hcmp (Ts + ε') (by linarith) hT2)
  have lo : ‖(traj n (a', b) (Ts - ε')).1‖ ^ 2 < 9 / 4 := by nlinarith
  have hi : 9 / 4 < ‖(traj n (a', b) (Ts + ε')).1‖ ^ 2 := by nlinarith
  have hz' := (traj_spec hn.nic (a', b)).1
  have hc' : Continuous fun s => ‖(traj n (a', b) s).1‖ ^ 2 :=
    continuous_iff_continuousAt.2 fun s => (hz'.dsq s).continuousAt
  obtain ⟨σs, hσs, hgσ⟩ := intermediate_value_Icc (by linarith : Ts - ε' ≤ Ts + ε')
    hc'.continuousOn ⟨lo.le, hi.le⟩
  have hgσ' : ‖(traj n (a', b) σs).1‖ ^ 2 = 9 / 4 := hgσ
  have hne : σs ≠ Ts - ε' := fun h => by rw [h] at hgσ'; linarith
  have hσpos : 0 < σs := lt_of_le_of_lt hT1 (lt_of_le_of_ne hσs.1 (Ne.symm hne))
  have hnσ : ‖(traj n (a', b) σs).1‖ = 3 / 2 := by
    have := norm_nonneg (traj n (a', b) σs).1
    nlinarith
  have := exit_unique_T ha' hn hσpos hnσ (TsF_spec ha' hn hab')
  rw [← this, abs_le]
  exact ⟨by linarith [hσs.1], by linarith [hσs.2]⟩

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.TsF_cont
