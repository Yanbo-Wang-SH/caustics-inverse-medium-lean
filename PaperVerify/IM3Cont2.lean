import PaperVerify.IM3Cont1

/-!
# Lipschitz continuity of the action and of `M` in the starting point and in time
(used to remove the `2π` ambiguity)

* `SS_lip`;
* `MF`: the chosen `M(σ)` (initial value `iI`); `MF_eq`: it agrees on `[0,T]` with the `Mm` given by any
  pair `(X,Y)`; `MF_lip`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

open Classical in
/-- The chosen `M(σ)` -/
noncomputable def MF (𝒩 : CausticClass) (n : E3 → ℝ) (a b : E3) (σ : ℝ) : Mt :=
  if h : ∃ X Y, LinSys (Wr n a b) (wL 𝒩) X Y ∧ Y 0 = N0 then
    Mm h.choose h.choose_spec.choose σ else 0

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a a' b : E3} {X Y : ℝ → Mt}

lemma SS_lip (hn : 𝒩.mem n) (ha : St a b) (ha' : St a' b) {σ σ' : ℝ} (h0 : 0 ≤ σ)
    (hσ : σ ≤ Tb 𝒩) :
    |SS (traj n (a', b)) σ' - SS (traj n (a, b)) σ| ≤ 𝒩.M 0 ^ 2 * |σ' - σ| +
      2 * 𝒩.M 0 * Real.exp (max 1 (cG 𝒩 1) * Tb 𝒩) * ‖a' - a‖ * Tb 𝒩 := by
  have hM := M0_ge hn
  have hc : ∀ c : E3, Continuous fun s => ‖(traj n (c, b) s).2‖ ^ 2 := fun c =>
    ((traj_spec hn.nic (c, b)).1.cont.snd.norm).pow 2
  have eA : SS (traj n (a', b)) σ' - SS (traj n (a', b)) σ =
      ∫ s in σ..σ', ‖(traj n (a', b) s).2‖ ^ 2 := by
    rw [SS, SS]
    exact intervalIntegral.integral_interval_sub_left ((hc a').intervalIntegrable _ _)
      ((hc a').intervalIntegrable _ _)
  have eB : SS (traj n (a', b)) σ - SS (traj n (a, b)) σ =
      ∫ s in (0:ℝ)..σ, (‖(traj n (a', b) s).2‖ ^ 2 - ‖(traj n (a, b) s).2‖ ^ 2) := by
    rw [SS, SS, intervalIntegral.integral_sub ((hc a').intervalIntegrable _ _)
      ((hc a).intervalIntegrable _ _)]
  have bA : |SS (traj n (a', b)) σ' - SS (traj n (a', b)) σ| ≤ 𝒩.M 0 ^ 2 * |σ' - σ| := by
    rw [eA, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (ha'.p_bd hn s).2 2
  have bB : |SS (traj n (a', b)) σ - SS (traj n (a, b)) σ| ≤
      2 * 𝒩.M 0 * Real.exp (max 1 (cG 𝒩 1) * Tb 𝒩) * ‖a' - a‖ * Tb 𝒩 := by
    rw [eB, ← Real.norm_eq_abs]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := σ)
      (f := fun s => ‖(traj n (a', b) s).2‖ ^ 2 - ‖(traj n (a, b) s).2‖ ^ 2)
      (C := 2 * 𝒩.M 0 * Real.exp (max 1 (cG 𝒩 1) * Tb 𝒩) * ‖a' - a‖) (fun s hs => by
        rw [uIoc_of_le h0] at hs
        have b1 := (ha.p_bd hn s).2
        have b2 := (ha'.p_bd hn s).2
        have b3 := (norm_snd_le (traj n (a', b) s - traj n (a, b) s)).trans
          (traj_lip_a hn a a' b hs.1.le (hs.2.trans hσ))
        have b4 := abs_norm_sub_norm_le (traj n (a', b) s).2 (traj n (a, b) s).2
        have e : ‖(traj n (a', b) s).2‖ ^ 2 - ‖(traj n (a, b) s).2‖ ^ 2 =
            (‖(traj n (a', b) s).2‖ - ‖(traj n (a, b) s).2‖) *
              (‖(traj n (a', b) s).2‖ + ‖(traj n (a, b) s).2‖) := by ring
        rw [Real.norm_eq_abs, e, abs_mul]
        have b5 : |‖(traj n (a', b) s).2‖ + ‖(traj n (a, b) s).2‖| ≤ 2 * 𝒩.M 0 := by
          rw [abs_of_nonneg (by positivity)]; linarith
        have b6 := mul_le_mul (b4.trans b3) b5 (abs_nonneg _) (by positivity)
        linarith)
    rw [sub_zero, abs_of_nonneg h0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left hσ (by positivity))
  have := abs_sub_le (SS (traj n (a', b)) σ') (SS (traj n (a', b)) σ) (SS (traj n (a, b)) σ)
  linarith

lemma MF_eq (hn : 𝒩.mem n) (hL : LinSys (Wr n a b) (wL 𝒩) X Y) (hY : Y 0 = N0) {σ : ℝ}
    (h0 : 0 ≤ σ) (hσ : σ ≤ Tb 𝒩) : Mm X Y σ = MF 𝒩 n a b σ := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have hex := exists_lin hn a b
  rw [MF, dif_pos hex]
  obtain ⟨hL', hY'⟩ := hex.choose_spec.choose_spec
  have h1 := lin_diff hL' hL hT (ε := 0) (fun s _ _ => by rw [sub_self, norm_zero]) h0 hσ
  rw [hY, hY', sub_self, norm_zero, zero_mul, add_zero, zero_mul] at h1
  have e1 : X σ = hex.choose σ := sub_eq_zero.1 (norm_le_zero_iff.1 h1.1)
  have e2 : Y σ = hex.choose_spec.choose σ := sub_eq_zero.1 (norm_le_zero_iff.1 h1.2)
  rw [Mm, Mm, e1, e2]

set_option maxHeartbeats 1000000 in
theorem MF_lip (𝒩 : CausticClass) : ∃ C : ℝ, 0 < C ∧ ∀ n, 𝒩.mem n → ∀ a a' b, St a b →
    St a' b → ∀ σ σ', 0 ≤ σ → σ ≤ Tb 𝒩 → 0 ≤ σ' → σ' ≤ Tb 𝒩 →
    ‖MF 𝒩 n a' b σ' - MF 𝒩 n a b σ‖ ≤ C * (|σ' - σ| + ‖a' - a‖) := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨eV, heV⟩ : ∃ eV : ℝ, eV = eT (wL 𝒩) (Tb 𝒩) := ⟨_, rfl⟩
  have he1 : 1 ≤ eV := by rw [heV]; exact eT_ge _ hT
  obtain ⟨eK, heKd⟩ : ∃ eK : ℝ, eK = Real.exp (max 1 (cG 𝒩 1) * Tb 𝒩) := ⟨_, rfl⟩
  have heK : 0 < eK := by rw [heKd]; positivity
  have hcg := cG_nonneg 𝒩 2
  have hw9 : (9 : ℝ) ≤ wL 𝒩 := le_max_left _ _
  obtain ⟨C1, hC1d⟩ : ∃ C1 : ℝ, C1 = wL 𝒩 + eV ^ 2 * eV ^ 2 := ⟨_, rfl⟩
  have hC1 : 0 < C1 := by rw [hC1d]; positivity
  obtain ⟨C2, hC2d⟩ : ∃ C2 : ℝ, C2 = (eV + eV ^ 3) *
      (9 * cG 𝒩 2 * eK * eV * Real.exp (max 1 (wL 𝒩) * Tb 𝒩)) := ⟨_, rfl⟩
  have hC2 : 0 ≤ C2 := by rw [hC2d]; positivity
  refine ⟨C1 + C2 + 1, by positivity, ?_⟩
  intro n hn a a' b ha ha' σ σ' h0 hσ h0' hσ'
  obtain ⟨X, Y, hL, hY⟩ := exists_lin hn a b
  obtain ⟨X', Y', hL', hY'⟩ := exists_lin hn a' b
  rw [← MF_eq hn hL hY h0 hσ, ← MF_eq hn hL' hY' h0' hσ']
  have hd := norm_nonneg (a' - a)
  have s1 := Mm_lip hL' hT ⟨h0', hσ'⟩ ⟨h0, hσ⟩
  rw [← heV, ← hC1d] at s1
  have hW : ∀ s, 0 ≤ s → s ≤ Tb 𝒩 → ‖Wr n a' b s - Wr n a b s‖ ≤
      9 * cG 𝒩 2 * eK * ‖a' - a‖ := by
    intro s hs0 hs
    have h3 : ‖Hs n (traj n (a', b) s).1 - Hs n (traj n (a, b) s).1‖ ≤
        9 * (cG 𝒩 2 * ‖(traj n (a', b) s).1 - (traj n (a, b) s).1‖) :=
      Hs_sub_le (DGF_lip hn _ _)
    have h4 : ‖(traj n (a', b) s).1 - (traj n (a, b) s).1‖ ≤ ‖a' - a‖ * eK := by
      rw [heKd]
      exact (norm_fst_le (traj n (a', b) s - traj n (a, b) s)).trans (traj_lip_a hn a a' b hs0 hs)
    have h6 := mul_le_mul_of_nonneg_left h4 hcg
    refine (show ‖Wr n a' b s - Wr n a b s‖ ≤ _ from h3).trans ?_
    nlinarith
  obtain ⟨dx, dy⟩ := lin_diff hL hL' hT hW h0 hσ
  rw [hY, hY', sub_self, norm_zero, zero_add, ← heV] at dx dy
  have b1 := (XY_le hL h0 hσ).2.1
  have b2 := (XY_le hL' h0 hσ).2.1
  rw [← heV] at b1 b2
  have s2 := Mm_diff hL hL' σ b1 b2 dx dy
  have e : (eV + eV ^ 3) * (9 * cG 𝒩 2 * eK * ‖a' - a‖ * eV * Real.exp (max 1 (wL 𝒩) * Tb 𝒩)) =
      C2 * ‖a' - a‖ := by rw [hC2d]; ring
  rw [e] at s2
  have s3 := norm_sub_le_norm_sub_add_norm_sub (Mm X' Y' σ') (Mm X' Y' σ) (Mm X Y σ)
  have hs := abs_nonneg (σ' - σ)
  nlinarith

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.SS_lip
#print axioms PaperVerify.IM3.MF_lip
