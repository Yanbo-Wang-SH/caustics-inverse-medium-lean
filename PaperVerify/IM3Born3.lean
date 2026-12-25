import PaperVerify.IM3Born2

/-!
# The second-order remainder of the Born expansion ((a2))

`born_rem`: `PP n′ F G − PP n F G − ∫V u_G[n] u_F[n] = PP n (V u_F[n′]) (V u_G[n])`,
`V = pot n′ − pot n`;
`born_quad`: for wave packets the left-hand side is `≤ C·A₀²/k` (`sharp_L2` and `u_L2`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Matrix
open scoped Matrix.Norms.L2Operator
open PaperVerify.PDE PaperVerify.IM8

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

section

variable {r₀ μ : ℝ} {n n' : E3 → ℝ}

lemma Sr.mul_dpot (hn : Med r₀ μ n) (hn' : Med r₀ μ n') (k : ℝ) {u : E3 → ℂ}
    (hu : ContDiff ℝ 1 u) : Sr fun x => (pot n' k x - pot n k x) * u x :=
  ⟨((hn'.pot_contDiff k).sub (hn.pot_contDiff k)).mul hu, hcs_of_zero (ρ := r₀) fun x hx => by
    show (pot n' k x - pot n k x) * u x = 0
    rw [hn'.pot_zero k hx, hn.pot_zero k hx, sub_self, zero_mul]⟩

theorem born_rem (hμ : 0 < μ) (hn : Med r₀ μ n) (hn' : Med r₀ μ n') {k : ℝ} (hk : 1 ≤ k)
    {F G : E3 → ℂ} (hF : Sr F) (hG : Sr G) :
    PP n' k F G - PP n k F G -
        ∫ x, (pot n' k x - pot n k x) * (sol n k G x * sol n k F x) =
      PP n k (fun x => (pot n' k x - pot n k x) * sol n' k F x)
        (fun x => (pot n' k x - pot n k x) * sol n k G x) := by
  obtain ⟨-, e⟩ := sol_pert hμ hn hn' hk hF
  have c2' := (sol_spec hμ hn' hk hF).1
  have c2G := (sol_spec hμ hn hk hG).1
  have hH := Sr.mul_dpot hn hn' k (c2'.of_le one_le_two)
  have hT := Sr.mul_dpot hn hn' k (c2G.of_le one_le_two)
  have h1 : ∫ x, (pot n' k x - pot n k x) * (sol n k G x * sol n' k F x) =
      PP n k (fun x => F x + (pot n' k x - pot n k x) * sol n' k F x)
        (fun x => (pot n' k x - pot n k x) * sol n k G x) := by
    rw [PP, ← e]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have h2 : ∫ x, (pot n' k x - pot n k x) * (sol n k G x * sol n k F x) =
      PP n k F (fun x => (pot n' k x - pot n k x) * sol n k G x) := by
    rw [PP]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [born hμ hn hn' hk hF hG, h1, h2, PP_add_left hμ hn hk hF hH hT, add_sub_cancel_left]

end

set_option maxHeartbeats 1600000 in
/-- **(a2)** -/
theorem born_quad (𝒩 : CausticClass) {w : ℝ} (hw : 9 * cG 𝒩 1 ≤ w) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n n', 𝒩.mem n → 𝒩.mem n' → ∀ A₀ : ℝ, (∀ x, |n' x - n x| ≤ A₀) → ∀ k : ℝ, 1 ≤ k →
    ∀ a b, St a b → ∀ N : Mt, Nᵀ = N →
    (∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im) →
    ‖N‖ ≤ w → ∀ a₂ b₂, St a₂ b₂ → ∀ N₂ : Mt, N₂ᵀ = N₂ →
    (∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤
      (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N₂ v)).im) → ‖N₂‖ ≤ w →
    ‖PP n' k (pk k a b N) (pk k a₂ b₂ N₂) - PP n k (pk k a b N) (pk k a₂ b₂ N₂) -
      ∫ x, (pot n' k x - pot n k x) *
        (sol n k (pk k a₂ b₂ N₂) x * sol n k (pk k a b N) x)‖ ≤ C * A₀ ^ 2 / k := by
  obtain ⟨CS, hCS, HS⟩ := sharp_L2 𝒩 w
  have hP0 : 0 < 𝒩.M 0 ^ 2 + 1 := by positivity
  obtain ⟨Cu, hCu, HU⟩ := u_L2 𝒩.μ_pos hP0
  refine ⟨(2 * |𝒩.M 0|) ^ 2 * CS * Real.sqrt Cu, by positivity, ?_⟩
  intro n n' hn hn' A₀ hA k hk a b hSt N hN hNp hNn a₂ b₂ hSt₂ N₂ hN₂ hNp₂ hNn₂
  have hk0 : 0 < k := by linarith
  have hA0 : 0 ≤ A₀ := (abs_nonneg _).trans (hA 0)
  have hr := 𝒩.r₀_lt
  obtain ⟨X, Y, hL, hY⟩ := exists_wp hn' a b hw hN hNp hNn
  obtain ⟨X₂, Y₂, hL₂, hY₂⟩ := exists_wp hn a₂ b₂ hw hN₂ hNp₂ hNn₂
  have s1 := HS n' hn' a b hSt X Y hL k hk
  have s2 := HS n hn a₂ b₂ hSt₂ X₂ Y₂ hL₂ k hk
  rw [bm_zero_time hL (traj_spec hn'.nic (a, b)).2 k, hY] at s1
  rw [bm_zero_time hL₂ (traj_spec hn.nic (a₂, b₂)).2 k, hY₂] at s2
  obtain ⟨B, hBd⟩ : ∃ B : ℝ, B = k ^ 2 * (2 * |𝒩.M 0| * A₀) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBd]; positivity
  have hBb : ∀ x, ‖pot n' k x - pot n k x‖ ≤ B := fun x => by
    have e : pot n' k x - pot n k x = ((k ^ 2 * ((n' x - n x) * (n' x + n x)) : ℝ) : ℂ) := by
      simp only [pot]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul,
      hBd]
    have h1 : |n' x + n x| ≤ 2 * |𝒩.M 0| := by
      have b1 := hn.nic.le x
      have b2 := hn'.nic.le x
      have p1 := hn.nic.pos x
      have p2 := hn'.nic.pos x
      rw [abs_of_pos (by linarith)]
      linarith [le_abs_self (𝒩.M 0)]
    have h2 := mul_le_mul (hA x) h1 (abs_nonneg _) hA0
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ k ^ 2)
    linarith
  have hF := pk_Sr k a b N
  have hG := pk_Sr k a₂ b₂ N₂
  have c2' := (sol_spec 𝒩.μ_pos hn'.med hk hF).1
  have c2G := (sol_spec 𝒩.μ_pos hn.med hk hG).1
  have hH := Sr.mul_dpot hn.med hn'.med k (c2'.of_le one_le_two)
  have hT := Sr.mul_dpot hn.med hn'.med k (c2G.of_le one_le_two)
  rw [born_rem 𝒩.μ_pos hn.med hn'.med hk hF hG, PP]
  obtain ⟨uH, huH⟩ : ∃ uH : E3 → ℂ,
      uH = sol n k (fun x => (pot n' k x - pot n k x) * sol n' k (pk k a b N) x) := ⟨_, rfl⟩
  rw [← huH]
  have cH : Continuous uH := by rw [huH]; exact sol_cont 𝒩.μ_pos hn.med hk hH
  have hc := isCompact_closedBall (0 : E3) (3 / 2)
  have hzero : ∀ x, x ∉ closedBall (0 : E3) (3 / 2) → pot n' k x - pot n k x = 0 := fun x hx => by
    have hx' : 𝒩.r₀ ≤ ‖x‖ := by
      rw [mem_closedBall, dist_zero_right, not_le] at hx; linarith
    rw [hn'.med.pot_zero k hx', hn.med.pot_zero k hx', sub_self]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : E3) (3 / 2))
    (fun x hx => by rw [hzero x hx, zero_mul, mul_zero])]
  have cGn := sol_cont 𝒩.μ_pos hn.med hk hG
  have cF' := sol_cont 𝒩.μ_pos hn'.med hk hF
  have q1 := norm_integral_sq_le (μ := volume.restrict (closedBall (0 : E3) (3 / 2)))
    (F := fun x => uH x * ((pot n' k x - pot n k x) * sol n k (pk k a₂ b₂ N₂) x))
    (f := fun x => B * ‖sol n k (pk k a₂ b₂ N₂) x‖) (g := fun x => ‖uH x‖) (fun x => by
      rw [norm_mul, norm_mul]
      have h1 := mul_le_mul_of_nonneg_right (hBb x) (norm_nonneg (sol n k (pk k a₂ b₂ N₂) x))
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (uH x))
      linarith)
    (((continuous_const.mul cGn.norm).pow 2).continuousOn.integrableOn_compact hc)
    ((cH.norm.pow 2).continuousOn.integrableOn_compact hc)
  have e1 : ∫ x in closedBall (0 : E3) (3 / 2), (B * ‖sol n k (pk k a₂ b₂ N₂) x‖) ^ 2 =
      B ^ 2 * ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k (pk k a₂ b₂ N₂) x‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e1] at q1
  -- `L²` bound for `uH`
  have hH0 : ∀ x, 2 < ‖x‖ →
      (fun x => (pot n' k x - pot n k x) * sol n' k (pk k a b N) x) x = 0 := fun x hx => by
    show (pot n' k x - pot n k x) * sol n' k (pk k a b N) x = 0
    rw [hzero x (by rw [mem_closedBall, dist_zero_right, not_le]; linarith), zero_mul]
  have hnb : ∀ x, n x ^ 2 ≤ 𝒩.M 0 ^ 2 + 1 := fun x => by
    have b1 := hn.nic.le x
    have p1 := hn.nic.pos x
    nlinarith
  have q2 := HU 𝒩.r₀ n hr hn.med hnb k hk _ hH hH0
  rw [← huH] at q2
  have q3 : ∫ x, ‖(pot n' k x - pot n k x) * sol n' k (pk k a b N) x‖ ^ 2 ≤
      B ^ 2 * ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n' k (pk k a b N) x‖ ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : E3) (3 / 2))
      (fun x hx => by rw [hzero x hx, zero_mul, norm_zero]; norm_num), ← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ measurableSet_closedBall fun x _ => ?_
    · exact ((((hn'.med.pot_contDiff k).sub (hn.med.pot_contDiff k)).continuous.mul
        cF').norm.pow 2).continuousOn.integrableOn_compact hc
    · exact ((continuous_const.mul (cF'.norm.pow 2))).continuousOn.integrableOn_compact hc
    · rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hBb x) 2) (sq_nonneg _)
  have q4 : ∫ x in closedBall (0 : E3) (3 / 2), ‖uH x‖ ^ 2 ≤ ∫ x in ball (0 : E3) 2, ‖uH x‖ ^ 2 := by
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall fun x hx => closedBall_subset_ball (by norm_num) hx)
    exact ((cH.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E3) 2)).mono_set ball_subset_closedBall
  have hI0 : 0 ≤ ∫ x in closedBall (0 : E3) (3 / 2), ‖uH x‖ ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have q5 : k ^ 2 * ∫ x in closedBall (0 : E3) (3 / 2), ‖uH x‖ ^ 2 ≤ Cu * (B ^ 2 * (CS / k ^ 4)) :=
    ((mul_le_mul_of_nonneg_left q4 (by positivity)).trans q2).trans
      (mul_le_mul_of_nonneg_left (q3.trans (mul_le_mul_of_nonneg_left s1 (by positivity))) hCu)
  have q6 : ∫ x in closedBall (0 : E3) (3 / 2), ‖uH x‖ ^ 2 ≤ Cu * (B ^ 2 * (CS / k ^ 4)) / k ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact q5
  have q7 := q1.trans (mul_le_mul (mul_le_mul_of_nonneg_left s2 (by positivity)) q6 hI0
    (by positivity))
  have e2 : B ^ 2 * (CS / k ^ 4) * (Cu * (B ^ 2 * (CS / k ^ 4)) / k ^ 2) =
      ((2 * |𝒩.M 0|) ^ 2 * CS * Real.sqrt Cu * A₀ ^ 2 / k) ^ 2 := by
    have hs := Real.sq_sqrt hCu
    have e3 : ((2 * |𝒩.M 0|) ^ 2 * CS * Real.sqrt Cu * A₀ ^ 2 / k) ^ 2 =
        ((2 * |𝒩.M 0|) ^ 2 * CS * A₀ ^ 2 / k) ^ 2 * Real.sqrt Cu ^ 2 := by ring
    rw [e3, hs, hBd]
    first
      | (field_simp; ring)
      | field_simp
  rw [e2] at q7
  exact le_of_sq_le_sq q7 (by positivity)

end PaperVerify.IM3

#print axioms PaperVerify.IM3.born_rem
#print axioms PaperVerify.IM3.born_quad
