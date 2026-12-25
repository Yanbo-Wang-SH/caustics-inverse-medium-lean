import PaperVerify.IM3Lin1

/-!
# The core of (X2): the linear term and the ray integral

`lin_alg`: pure complex algebra; `Xr_bd`, `E_lin`: `|X| ≤ CA₁`, `|E − ik·X| ≤ CkA₁²`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

set_option maxHeartbeats 800000 in
lemma lin_alg {J₁ J₂ T₁ T₂ P₁ P₂ Lv γ E : ℂ} {X k e₁ e₂ pp q l g cT eE : ℝ} (hk : 0 < k)
    (h1 : ‖J₁ - T₁‖ ≤ e₁) (h2 : ‖J₂ - T₂‖ ≤ e₂)
    (p1 : ‖2 * Complex.I * k * P₁ + J₁‖ ≤ pp) (p2 : ‖2 * Complex.I * k * P₂ + J₂‖ ≤ pp)
    (hq : ‖P₂ - P₁ - Lv‖ ≤ q) (hl : ‖P₂ - P₁‖ ≤ l) (hT : cT ≤ ‖T₁‖) (hcT : 0 < cT)
    (hsq : T₂ ^ 2 = γ * Complex.exp (2 * E) * T₁ ^ 2) (hγ : ‖γ - 1‖ ≤ g) (hg : g ≤ 1)
    (hE : ‖E‖ ≤ 1 / 2) (hEX : ‖E - Complex.I * ((k * X : ℝ) : ℂ)‖ ≤ eE)
    (hsmall : (2 * k * l + 2 * pp + e₁ + e₂) / cT ≤ 1 / 2) :
    ‖2 * Lv / T₁ + (X : ℂ)‖ ≤
      ((2 * k * q + 2 * pp + e₁ + e₂) / cT + (11 * g + 16 * ‖E‖ ^ 2) + eE) / k := by
  have hT0 : T₁ ≠ 0 := norm_pos_iff.1 (hcT.trans_le hT)
  have hn2 : ‖(2 : ℂ) * Complex.I * (k : ℂ)‖ = 2 * k := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
    simp
  obtain ⟨om, hom⟩ : ∃ om : ℂ, om = T₂ / T₁ - 1 := ⟨_, rfl⟩
  have e_sq : (1 + om) ^ 2 = γ * Complex.exp (2 * E) := by
    have e0 : 1 + om = T₂ / T₁ := by rw [hom]; ring
    rw [e0, div_pow, hsq, mul_div_assoc, div_self (pow_ne_zero 2 hT0), mul_one]
  have rest : ‖(2 * Complex.I * k * P₂ + J₂) - (2 * Complex.I * k * P₁ + J₁) - (J₂ - T₂) +
      (J₁ - T₁)‖ ≤ 2 * pp + e₁ + e₂ := by
    have t1 := norm_add_le ((2 * Complex.I * k * P₂ + J₂) - (2 * Complex.I * k * P₁ + J₁) -
      (J₂ - T₂)) (J₁ - T₁)
    have t2 := norm_sub_le ((2 * Complex.I * k * P₂ + J₂) - (2 * Complex.I * k * P₁ + J₁))
      (J₂ - T₂)
    have t3 := norm_sub_le (2 * Complex.I * k * P₂ + J₂) (2 * Complex.I * k * P₁ + J₁)
    linarith
  have dT : ‖T₂ - T₁‖ ≤ 2 * k * l + 2 * pp + e₁ + e₂ := by
    have e : T₂ - T₁ = -(2 * Complex.I * k * (P₂ - P₁)) +
        ((2 * Complex.I * k * P₂ + J₂) - (2 * Complex.I * k * P₁ + J₁) - (J₂ - T₂) +
          (J₁ - T₁)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, hn2]
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 2 * k)
    linarith
  have dL : ‖T₂ - T₁ + 2 * Complex.I * k * Lv‖ ≤ 2 * k * q + 2 * pp + e₁ + e₂ := by
    have e : T₂ - T₁ + 2 * Complex.I * k * Lv = -(2 * Complex.I * k * (P₂ - P₁ - Lv)) +
        ((2 * Complex.I * k * P₂ + J₂) - (2 * Complex.I * k * P₁ + J₁) - (J₂ - T₂) +
          (J₁ - T₁)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul, hn2]
    have := mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ 2 * k)
    linarith
  have homn : ‖om‖ ≤ 1 / 2 := by
    have e : om = (T₂ - T₁) / T₁ := by rw [hom]; field_simp
    rw [e, norm_div]
    exact (div_le_div₀ ((norm_nonneg _).trans dT) dT hcT hT).trans hsmall
  have homL : ‖om + 2 * Complex.I * k * Lv / T₁‖ ≤ (2 * k * q + 2 * pp + e₁ + e₂) / cT := by
    have e : om + 2 * Complex.I * k * Lv / T₁ = (T₂ - T₁ + 2 * Complex.I * k * Lv) / T₁ := by
      rw [hom]; field_simp
    rw [e, norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans dL) dL hcT hT
  have hr := root_lin e_sq homn hγ hg hE
  have e3 : Complex.I * (k : ℂ) * (2 * Lv / T₁ + (X : ℂ)) =
      (om + 2 * Complex.I * k * Lv / T₁) - (om - E) - (E - Complex.I * ((k * X : ℝ) : ℂ)) := by
    push_cast; ring
  have h5 := congrArg norm e3
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk,
    one_mul] at h5
  have h6 := norm_sub_le ((om + 2 * Complex.I * k * Lv / T₁) - (om - E))
    (E - Complex.I * ((k * X : ℝ) : ℂ))
  have h7 := norm_sub_le (om + 2 * Complex.I * k * Lv / T₁) (om - E)
  rw [le_div_iff₀ hk, mul_comm]
  linarith

section

variable {𝒩 : CausticClass} {n₁ n₂ : E3 → ℝ} {a b : E3}

lemma Xr_bd (hSt : St a b) (h₁ : 𝒩.mem n₁) (h₂ : 𝒩.mem n₂) (hab : ⟪a, b⟫ ≤ -1) {Ts : ℝ}
    (hE : ExitT 𝒩 n₁ a b Ts) (hTs : Ts ≤ Tb 𝒩) {A₁ : ℝ} (c1 : CjBound 1 (n₂ - n₁) A₁) :
    |Xr n₁ (n₂ - n₁) a b| ≤ 𝒩.M 0 * A₁ * Tb 𝒩 := by
  have hA1 : 0 ≤ A₁ := (norm_nonneg _).trans (c1 0 (Nat.zero_le _) 0)
  have hM := M0_ge h₁
  have hTs0 : 0 ≤ Ts := (tauE_pos h₁).le.trans hE.1
  have hf0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → (n₂ - n₁) x = 0 := fun x hx => by
    show n₂ x - n₁ x = 0
    rw [h₁.nic.one x hx, h₂.nic.one x hx, sub_self]
  rw [Xr_ray hSt h₁ hab hE hf0, ← Real.norm_eq_abs]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := Ts)
    (f := fun s => n₁ (traj n₁ (a, b) s).1 * (n₂ - n₁) (traj n₁ (a, b) s).1)
    (C := 𝒩.M 0 * A₁) (fun s _ => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (h₁.nic.pos _)]
      exact mul_le_mul (h₁.nic.le _) (c1.abs_le _) (abs_nonneg _) (by linarith))
  rw [sub_zero, abs_of_nonneg hTs0] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hTs (by positivity))

end

set_option maxHeartbeats 1000000 in
theorem E_lin (𝒩 : CausticClass) : ∃ C εr : ℝ, 0 < C ∧ 0 < εr ∧ ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ k : ℝ, 1 ≤ k → ∀ A₁ A₂ : ℝ, CjBound 1 (n₂ - n₁) A₁ → CjBound 2 (n₂ - n₁) A₂ → A₁ ≤ A₂ →
    A₁ ≤ εr → ∀ a b, St a b → ⟪a, b⟫ ≤ -1 → ∀ X₁ Y₁ X₂ Y₂, LinSys (Wr n₁ a b) (wL 𝒩) X₁ Y₁ →
    LinSys (Wr n₂ a b) (wL 𝒩) X₂ Y₂ → Y₁ 0 = N0 → Y₂ 0 = N0 → ∀ Ts, ExitT 𝒩 n₁ a b Ts →
    ‖Eph k (lamL 𝒩) (traj n₁ (a, b) Ts) (traj n₂ (a, b) Ts)
      (SS (traj n₁ (a, b)) Ts) (SS (traj n₂ (a, b)) Ts) (Mm X₁ Y₁ Ts) -
      Complex.I * ((k * Xr n₁ (n₂ - n₁) a b : ℝ) : ℂ)‖ ≤ C * k * A₁ ^ 2 := by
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
  rw [Eph_eq]
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = SS (traj n₂ (a, b)) Ts - SS (traj n₁ (a, b)) Ts +
      ⟪(traj n₂ (a, b) Ts).2, (traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1⟫ := ⟨_, rfl⟩
  rw [← hg] at hv ⊢
  have e : Complex.I * ((k * g : ℝ) : ℂ) + (k : ℂ) * Qm (lamL 𝒩) (Mm X₁ Y₁ Ts)
      ((traj n₂ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2)
      ((traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1) (traj n₂ (a, b) Ts).2 -
      Complex.I * ((k * Xr n₁ (n₂ - n₁) a b : ℝ) : ℂ) =
      Complex.I * ((k * (g - Xr n₁ (n₂ - n₁) a b) : ℝ) : ℂ) +
      (k : ℂ) * Qm (lamL 𝒩) (Mm X₁ Y₁ Ts) ((traj n₂ (a, b) Ts).2 + -(traj n₁ (a, b) Ts).2)
      ((traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) Ts).1) (traj n₂ (a, b) Ts).2 := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hk0]
  have m1 := mul_le_mul_of_nonneg_left hv hk0.le
  have m2 := mul_le_mul_of_nonneg_left hQ2 hk0.le
  have h9 : 0 ≤ k * A₁ ^ 2 := by positivity
  have e2 : (CQ * (2 * Cn) ^ 2 + Cv + 1) * k * A₁ ^ 2 =
      k * (Cv * A₁ ^ 2) + k * (CQ * (2 * Cn) ^ 2 * A₁ ^ 2) + k * A₁ ^ 2 := by ring
  rw [e2]
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.lin_alg
#print axioms PaperVerify.IM3.Xr_bd
#print axioms PaperVerify.IM3.E_lin
