import PaperVerify.IM3RayB

/-!
# The ray integral from the exponent `E`

* `Eph_eq`: `E = i·k𝒢 + kQ`, where `𝒢 = S₂ − S₁ + p₂·(x₁−x₂)` is real;
* `Xr_ray`: `X_n h = ∫₀^{Ts} n h dσ` (before the starting point and after the exit point the ray is in
  `|x| ≥ 3/2`);
* `ray_X`: `|X_{n₁}(n₂−n₁)| ≤ |E|/k + C·A₁²` (the first variation `action_var` and `|Q| ≤ C A₁²`).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

lemma Eph_eq (k lam : ℝ) (z₁ z₂ : E3 × E3) (S₁ S₂ : ℝ) (M0 : Mt) :
    Eph k lam z₁ z₂ S₁ S₂ M0 =
      Complex.I * ((k * (S₂ - S₁ + ⟪z₂.2, z₁.1 - z₂.1⟫) : ℝ) : ℂ) +
        k * Qm lam M0 (z₂.2 + -z₁.2) (z₁.1 - z₂.1) z₂.2 := by
  rw [Eph, dot_c, dot_c, sub_self z₁.1, inner_zero_right]
  push_cast
  ring

lemma Eph_bound {k : ℝ} (hk : 0 < k) (lam : ℝ) (z₁ z₂ : E3 × E3) (S₁ S₂ : ℝ) (M0 : Mt) :
    |S₂ - S₁ + ⟪z₂.2, z₁.1 - z₂.1⟫| ≤ ‖Eph k lam z₁ z₂ S₁ S₂ M0‖ / k +
      ‖Qm lam M0 (z₂.2 + -z₁.2) (z₁.1 - z₂.1) z₂.2‖ := by
  have e : (Eph k lam z₁ z₂ S₁ S₂ M0).im = k * (S₂ - S₁ + ⟪z₂.2, z₁.1 - z₂.1⟫) +
      k * (Qm lam M0 (z₂.2 + -z₁.2) (z₁.1 - z₂.1) z₂.2).im := by
    rw [Eph_eq, Complex.add_im, Complex.I_mul_im, Complex.ofReal_re, Complex.im_ofReal_mul]
  have h1 := Complex.abs_im_le_norm (Eph k lam z₁ z₂ S₁ S₂ M0)
  have h2 := Complex.abs_im_le_norm (Qm lam M0 (z₂.2 + -z₁.2) (z₁.1 - z₂.1) z₂.2)
  rw [e] at h1
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = S₂ - S₁ + ⟪z₂.2, z₁.1 - z₂.1⟫ := ⟨_, rfl⟩
  obtain ⟨qi, hqi⟩ : ∃ qi : ℝ, qi = (Qm lam M0 (z₂.2 + -z₁.2) (z₁.1 - z₂.1) z₂.2).im := ⟨_, rfl⟩
  rw [← hg, ← hqi] at h1
  rw [← hqi] at h2
  rw [← hg]
  have h3 : k * |g| ≤ ‖Eph k lam z₁ z₂ S₁ S₂ M0‖ +
      k * ‖Qm lam M0 (z₂.2 + -z₁.2) (z₁.1 - z₂.1) z₂.2‖ := by
    have h4 : |k * g| ≤ |k * g + k * qi| + |k * qi| := by
      have := abs_sub (k * g + k * qi) (k * qi)
      rwa [add_sub_cancel_right] at this
    rw [abs_mul, abs_mul, abs_of_pos hk] at h4
    have h5 := mul_le_mul_of_nonneg_left h2 hk.le
    linarith
  rw [div_add' _ _ _ hk.ne', le_div_iff₀ hk]
  linarith

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a b : E3}

lemma Xr_ray (hSt : St a b) (hn : 𝒩.mem n) (hab : ⟪a, b⟫ ≤ -1) {Ts : ℝ}
    (hE : ExitT 𝒩 n a b Ts) {h : E3 → ℝ} (h0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → h x = 0) :
    Xr n h a b = ∫ s in (0:ℝ)..Ts, n (traj n (a, b) s).1 * h (traj n (a, b) s).1 := by
  obtain ⟨hlo, hup, hnT, hqT⟩ := hE
  have hμ := 𝒩.μ_pos
  have hTs : 0 < Ts := (tauE_pos hn).trans_le hlo
  have hz := (traj_spec hn.nic (a, b)).1
  have hg0 : ‖(traj n (a, b) 0).1‖ ^ 2 = 9 / 4 := by rw [(St.zero hn).1, hSt.a1]; norm_num
  have hq00 : qq n a b 0 = ⟪a, b⟫ := by rw [qq, (St.zero hn).1, (St.zero hn).2]
  have hout : ∀ σ, σ ∉ Ioc 0 Ts → 𝒩.r₀ ≤ ‖(traj n (a, b) σ).1‖ := by
    intro σ hσ
    have key : (9 : ℝ) / 4 ≤ ‖(traj n (a, b) σ).1‖ ^ 2 := by
      by_cases h1 : σ ≤ 0
      · have ha : AntitoneOn (fun s => ‖(traj n (a, b) s).1‖ ^ 2) (Iic 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
            (fun s _ => (hz.dsq s).continuousAt.continuousWithinAt)
            (fun s _ => (hz.dsq s).differentiableAt.differentiableWithinAt) fun s hs => ?_
          rw [(hz.dsq s).deriv]
          rw [interior_Iic] at hs
          have h3 := qq_mono hSt hn (mem_Iio.1 hs).le
          have h4 : 0 ≤ 𝒩.μ / 2 * (0 - s) :=
            mul_nonneg (by positivity) (by linarith [mem_Iio.1 hs])
          have h5 : qq n a b s ≤ 0 := by linarith
          rw [qq] at h5; linarith
        have h5 : ‖(traj n (a, b) 0).1‖ ^ 2 ≤ ‖(traj n (a, b) σ).1‖ ^ 2 :=
          ha (mem_Iic.2 h1) (mem_Iic.2 le_rfl) h1
        linarith
      · push Not at h1
        have h2 : Ts < σ := by
          by_contra hc
          push Not at hc
          exact hσ ⟨h1, hc⟩
        have hm : MonotoneOn (fun s => ‖(traj n (a, b) s).1‖ ^ 2) (Ici Ts) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ici _)
            (fun s _ => (hz.dsq s).continuousAt.continuousWithinAt)
            (fun s _ => (hz.dsq s).differentiableAt.differentiableWithinAt) fun s hs => ?_
          rw [(hz.dsq s).deriv]
          rw [interior_Ici] at hs
          have h3 := qq_mono hSt hn (mem_Ioi.1 hs).le
          have h4 : 0 ≤ 𝒩.μ / 2 * (s - Ts) :=
            mul_nonneg (by positivity) (by linarith [mem_Ioi.1 hs])
          have h6 : 0 ≤ 𝒩.μ / 4 * Ts := by positivity
          have h5 : 0 ≤ qq n a b s := by linarith
          rw [qq] at h5; linarith
        have h5 : ‖(traj n (a, b) Ts).1‖ ^ 2 ≤ ‖(traj n (a, b) σ).1‖ ^ 2 :=
          hm (mem_Ici.2 le_rfl) (mem_Ici.2 h2.le) h2.le
        rw [hnT] at h5
        linarith
    have := norm_nonneg (traj n (a, b) σ).1
    nlinarith [𝒩.r₀_lt, 𝒩.r₀_pos]
  have e : (fun σ => h (traj n (a, b) σ).1 * ‖(traj n (a, b) σ).2‖) =
      fun σ => n (traj n (a, b) σ).1 * h (traj n (a, b) σ).1 := funext fun σ => by
    rw [hSt.energy hn]; ring
  rw [Xr, e, intervalIntegral.integral_of_le hTs.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro σ hσ
  rw [h0 _ (hout σ hσ), mul_zero]

end

set_option maxHeartbeats 1000000 in
theorem ray_X (𝒩 : CausticClass) : ∃ C εr : ℝ, 0 < C ∧ 0 < εr ∧ ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ k : ℝ, 1 ≤ k → ∀ A₁ A₂ : ℝ, CjBound 1 (n₂ - n₁) A₁ → CjBound 2 (n₂ - n₁) A₂ → A₁ ≤ A₂ →
    A₁ ≤ εr → ∀ a b, St a b → ⟪a, b⟫ ≤ -1 → ∀ X₁ Y₁ X₂ Y₂, LinSys (Wr n₁ a b) (wL 𝒩) X₁ Y₁ →
    LinSys (Wr n₂ a b) (wL 𝒩) X₂ Y₂ → Y₁ 0 = N0 → Y₂ 0 = N0 → ∀ Ts, ExitT 𝒩 n₁ a b Ts →
    |Xr n₁ (n₂ - n₁) a b| ≤ ‖Eph k (lamL 𝒩) (traj n₁ (a, b) Ts) (traj n₂ (a, b) Ts)
      (SS (traj n₁ (a, b)) Ts) (SS (traj n₂ (a, b)) Ts) (Mm X₁ Y₁ Ts)‖ / k + C * A₁ ^ 2 := by
  have he := eL_ge 𝒩
  have hlam := lamL_ge 𝒩
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have heL0 : 0 < eL 𝒩 := by linarith
  have hc₂ : (0 : ℝ) < 1 / eL 𝒩 ^ 2 := by positivity
  have hc₂' : 1 / eL 𝒩 ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hE0 : (0 : ℝ) ≤ eL 𝒩 ^ 2 := by positivity
  have hll : eL 𝒩 ^ 2 + 1 ≤ lamL 𝒩 := (lamL_eq 𝒩).ge
  have hc8 : (0 : ℝ) < 1 / eL 𝒩 ^ 2 / 8 := by positivity
  obtain ⟨Cn, hCn, HN⟩ := near_data 𝒩
  obtain ⟨Cv, hCv, HV⟩ := action_var 𝒩 hT
  obtain ⟨CQ, hCQd⟩ : ∃ CQ : ℝ, CQ = 9 / 2 * eL 𝒩 ^ 2 + 3 / 2 * (1 + 3 * eL 𝒩 ^ 2) ^ 2 +
      (9 * eL 𝒩 ^ 2 + 9 * eL 𝒩 ^ 2 * (1 + 3 * eL 𝒩 ^ 2)) ^ 2 / (4 * (1 / eL 𝒩 ^ 2 / 8)) :=
    ⟨_, rfl⟩
  have hCQ : 0 < CQ := by rw [hCQd]; positivity
  refine ⟨CQ * (2 * Cn) ^ 2 + Cv + 1, 1 / (8 * Cn), by positivity, by positivity, ?_⟩
  intro n₁ n₂ h₁ h₂ k hk A₁ A₂ c1 c2 hA hsm a b hSt hab X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂ Ts hE
  have hk0 : 0 < k := by linarith
  have hA1 : 0 ≤ A₁ := (norm_nonneg _).trans (c1 0 (Nat.zero_le _) 0)
  have hE' := hE
  obtain ⟨hlo, hup, hnT, hqT⟩ := hE'
  have hTs0 : 0 ≤ Ts := (tauE_pos h₁).le.trans hlo
  have h6 : 0 < 6 / 𝒩.μ := by have := 𝒩.μ_pos; positivity
  have hTsT : Ts ≤ Tb 𝒩 := by
    have h86 : 6 / 𝒩.μ ≤ 8 / 𝒩.μ := by
      rw [div_le_div_iff_of_pos_right 𝒩.μ_pos]; norm_num
    have hTb : Tb 𝒩 = 8 / 𝒩.μ + 64 := rfl
    linarith
  obtain ⟨hzT, -, -⟩ :=
    HN n₁ n₂ h₁ h₂ A₁ A₂ c1 c2 hA a b hSt X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂ Ts hTs0 hTsT
  have hsm' : Cn * A₁ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hsm hCn.le
    have e : Cn * (1 / (8 * Cn)) = 1 / 8 := by field_simp
    linarith
  have hx : ‖(traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1‖ ≤ Cn * A₁ := by
    rw [norm_sub_rev]
    exact (norm_fst_le (traj n₂ (a, b) Ts - traj n₁ (a, b) Ts)).trans hzT
  have hp : ‖(traj n₂ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2‖ ≤ Cn * A₁ := by
    rw [← sub_eq_add_neg]
    exact (norm_snd_le (traj n₂ (a, b) Ts - traj n₁ (a, b) Ts)).trans hzT
  have hx2 : 𝒩.r₀ ≤ ‖(traj n₂ (a, b) Ts).1‖ := by
    have := norm_sub_norm_le (traj n₁ (a, b) Ts).1 (traj n₂ (a, b) Ts).1
    rw [hnT] at this
    linarith [𝒩.r₀_lt]
  have hp2 : ‖(traj n₂ (a, b) Ts).2‖ = 1 := by
    rw [hSt.energy h₂, h₂.nic.one _ hx2]
  obtain ⟨hsym, hM0, h0, -, -, -⟩ := M0_props hL₁ hTs0 hTsT
  have hq2 := q0_re_le (M0 := Mm X₁ Y₁ Ts) hc₂ hc₂' hsym hM0 hE0 hll h0 hp2
  have hQ := Qm_norm hM0 hlam ((traj n₂ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2)
    ((traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1) hp2 hc8 hq2
  rw [← hCQd] at hQ
  have hQ2 : ‖Qm (lamL 𝒩) (Mm X₁ Y₁ Ts) ((traj n₂ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2)
      ((traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1) (traj n₂ (a, b) Ts).2‖ ≤
      CQ * (2 * Cn) ^ 2 * A₁ ^ 2 := by
    refine hQ.trans ?_
    have h7 : (‖(traj n₂ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2‖ +
        ‖(traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1‖) ^ 2 ≤ (2 * Cn * A₁) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc _ ≤ CQ * (2 * Cn * A₁) ^ 2 := mul_le_mul_of_nonneg_left h7 hCQ.le
      _ = _ := by ring
  have hv := HV n₁ n₂ h₁ h₂ a b hSt A₁ c1 Ts hTs0 hTsT
  have hf0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → (n₂ - n₁) x = 0 := fun x hx => by
    show n₂ x - n₁ x = 0
    rw [h₁.nic.one x hx, h₂.nic.one x hx, sub_self]
  rw [← Xr_ray hSt h₁ hab hE hf0] at hv
  have hb := Eph_bound hk0 (lamL 𝒩) (traj n₁ (a, b) Ts) (traj n₂ (a, b) Ts)
    (SS (traj n₁ (a, b)) Ts) (SS (traj n₂ (a, b)) Ts) (Mm X₁ Y₁ Ts)
  have h8 := abs_sub_abs_le_abs_sub (Xr n₁ (n₂ - n₁) a b)
    (SS (traj n₂ (a, b)) Ts - SS (traj n₁ (a, b)) Ts +
      ⟪(traj n₂ (a, b) Ts).2, (traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1⟫)
  rw [abs_sub_comm] at h8
  have h9 : 0 ≤ A₁ ^ 2 := by positivity
  nlinarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.Xr_ray
#print axioms PaperVerify.IM3.ray_X
