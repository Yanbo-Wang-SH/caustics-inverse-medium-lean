import PaperVerify.IM3Born

/-!
# Bounds from the Born identity ((a1))

* `born_bound`: `|PP n′ F G − PP n F G|² ≤ B²·‖u_G[n]‖²_{L²(B̄_{3/2})}·‖u_F[n′]‖²_{L²(B̄_{3/2})}`,
  where `B` is an upper bound of `|pot n′ − pot n|`;
* `born_lip`: for wave packets `F = pk k a b N`, `G = pk k a₂ b₂ N₂`,
  `|PP n′ F G − PP n F G| ≤ C·A₀/k²`, where `A₀` is an upper bound of `|n′ − n|`
  (uses the sharp bound `sharp_L2`).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Matrix
open scoped Matrix.Norms.L2Operator
open PaperVerify.PDE PaperVerify.IM8

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

section

variable {r₀ μ : ℝ} {n n' : E3 → ℝ}

theorem born_bound (hμ : 0 < μ) (hn : Med r₀ μ n) (hn' : Med r₀ μ n') {k : ℝ} (hk : 1 ≤ k)
    (hr : r₀ ≤ 3 / 2) {F G : E3 → ℂ} (hF : Sr F) (hG : Sr G) {B : ℝ}
    (hB : ∀ x, ‖pot n' k x - pot n k x‖ ≤ B) :
    ‖PP n' k F G - PP n k F G‖ ^ 2 ≤
      (∫ x in closedBall (0 : E3) (3 / 2), (B * ‖sol n k G x‖) ^ 2) *
        ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n' k F x‖ ^ 2 := by
  have cG := sol_cont hμ hn hk hG
  have cF' := sol_cont hμ hn' hk hF
  have hc := isCompact_closedBall (0 : E3) (3 / 2)
  rw [born hμ hn hn' hk hF hG,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : E3) (3 / 2))
      (fun x hx => by
        have hx' : r₀ ≤ ‖x‖ := by
          rw [mem_closedBall, dist_zero_right, not_le] at hx; linarith
        rw [hn'.pot_zero k hx', hn.pot_zero k hx', sub_self, zero_mul])]
  refine norm_integral_sq_le (μ := volume.restrict (closedBall (0 : E3) (3 / 2)))
    (f := fun x => B * ‖sol n k G x‖) (g := fun x => ‖sol n' k F x‖) (fun x => ?_) ?_ ?_
  · rw [norm_mul, norm_mul]
    have h1 := mul_le_mul_of_nonneg_right (hB x) (norm_nonneg (sol n k G x))
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (sol n' k F x))
    calc _ = ‖pot n' k x - pot n k x‖ * ‖sol n k G x‖ * ‖sol n' k F x‖ := by ring
      _ ≤ _ := h2
  · exact ((continuous_const.mul cG.norm).pow 2).continuousOn.integrableOn_compact hc
  · exact (cF'.norm.pow 2).continuousOn.integrableOn_compact hc

end

set_option maxHeartbeats 800000 in
/-- **(a1)**: the pairing of wave packets is Lipschitz in the medium -/
theorem born_lip (𝒩 : CausticClass) {w : ℝ} (hw : 9 * cG 𝒩 1 ≤ w) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n n', 𝒩.mem n → 𝒩.mem n' → ∀ A₀ : ℝ, (∀ x, |n' x - n x| ≤ A₀) → ∀ k : ℝ, 1 ≤ k →
    ∀ a b, St a b → ∀ N : Mt, Nᵀ = N →
    (∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im) →
    ‖N‖ ≤ w → ∀ a₂ b₂, St a₂ b₂ → ∀ N₂ : Mt, N₂ᵀ = N₂ →
    (∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤
      (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N₂ v)).im) → ‖N₂‖ ≤ w →
    ‖PP n' k (pk k a b N) (pk k a₂ b₂ N₂) - PP n k (pk k a b N) (pk k a₂ b₂ N₂)‖ ≤
      C * A₀ / k ^ 2 := by
  obtain ⟨CS, hCS, HS⟩ := sharp_L2 𝒩 w
  refine ⟨2 * |𝒩.M 0| * CS, by positivity, ?_⟩
  intro n n' hn hn' A₀ hA k hk a b hSt N hN hNp hNn a₂ b₂ hSt₂ N₂ hN₂ hNp₂ hNn₂
  have hk0 : 0 < k := by linarith
  have hA0 : 0 ≤ A₀ := (abs_nonneg _).trans (hA 0)
  obtain ⟨X, Y, hL, hY⟩ := exists_wp hn' a b hw hN hNp hNn
  obtain ⟨X₂, Y₂, hL₂, hY₂⟩ := exists_wp hn a₂ b₂ hw hN₂ hNp₂ hNn₂
  have s1 := HS n' hn' a b hSt X Y hL k hk
  have s2 := HS n hn a₂ b₂ hSt₂ X₂ Y₂ hL₂ k hk
  rw [bm_zero_time hL (traj_spec hn'.nic (a, b)).2 k, hY] at s1
  rw [bm_zero_time hL₂ (traj_spec hn.nic (a₂, b₂)).2 k, hY₂] at s2
  have hBd : ∀ x, ‖pot n' k x - pot n k x‖ ≤ k ^ 2 * (2 * |𝒩.M 0| * A₀) := fun x => by
    have e : pot n' k x - pot n k x = ((k ^ 2 * ((n' x - n x) * (n' x + n x)) : ℝ) : ℂ) := by
      simp only [pot]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul]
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
  have hb := born_bound 𝒩.μ_pos hn.med hn'.med hk (by linarith [𝒩.r₀_lt])
    (pk_Sr k a b N) (pk_Sr k a₂ b₂ N₂) hBd
  have e1 : ∫ x in closedBall (0 : E3) (3 / 2),
      (k ^ 2 * (2 * |𝒩.M 0| * A₀) * ‖sol n k (pk k a₂ b₂ N₂) x‖) ^ 2 =
      (k ^ 2 * (2 * |𝒩.M 0| * A₀)) ^ 2 *
        ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n k (pk k a₂ b₂ N₂) x‖ ^ 2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e1] at hb
  have h0 : 0 ≤ ∫ x in closedBall (0 : E3) (3 / 2), ‖sol n' k (pk k a b N) x‖ ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have h4 : ‖PP n' k (pk k a b N) (pk k a₂ b₂ N₂) - PP n k (pk k a b N) (pk k a₂ b₂ N₂)‖ ^ 2 ≤
      (2 * |𝒩.M 0| * CS * A₀ / k ^ 2) ^ 2 := by
    refine hb.trans ?_
    have h5 := mul_le_mul (mul_le_mul_of_nonneg_left s2
      (by positivity : (0:ℝ) ≤ (k ^ 2 * (2 * |𝒩.M 0| * A₀)) ^ 2)) s1 h0 (by positivity)
    refine h5.trans (le_of_eq ?_)
    field_simp
  exact le_of_sq_le_sq h4 (by positivity)

end PaperVerify.IM3

#print axioms PaperVerify.IM3.born_bound
#print axioms PaperVerify.IM3.born_lip
