import PaperVerify.IM3RayD

/-!
# Preparation for (X2): the relation between `PP` and `JJ`, and square roots close to 1

* `PP_J`: `|2ik·PP n G F + JJ| ≤ C k^{−5/2}` (`beam_id` and `sharp_L2`; an intermediate step in the proof of
  `J_cmp`);
* `root_lin`: if `(1+om)² = γ e^{2E}`, `|om| ≤ 1/2` and `|E| ≤ 1/2`, then `|om − E| ≤ 11|γ−1| + 16|E|²`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

set_option maxHeartbeats 800000 in
theorem PP_J (𝒩 : CausticClass) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n → ∀ k : ℝ, 1 ≤ k → ∀ a b, St a b →
    ∀ X Y, LinSys (Wr n a b) (wL 𝒩) X Y → Y 0 = N0 → ∀ y q, St y q → ∀ N : Mt, Nᵀ = N →
    (∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im) →
    ‖N‖ ≤ w1L 𝒩 →
    ‖2 * Complex.I * k * PP n k (pk k y q N) (pk k a b N0) +
      JJ 𝒩 k (pk k y q N) (traj n (a, b)) X Y‖ ≤ C * (k⁻¹ ^ 2 * (Real.sqrt k)⁻¹) := by
  obtain ⟨CB, hCB, HB⟩ := beam_id 𝒩 (wL 𝒩) 3
  obtain ⟨CS, hCS, HS⟩ := sharp_L2 𝒩 (w1L 𝒩)
  refine ⟨CB * (Real.sqrt CS + Real.sqrt (volume.real (closedBall (0 : E3) 2))), by positivity, ?_⟩
  intro n hn k hk a b h X Y hL hY y q hyq N hN hNp hNn
  have hk0 : 0 < k := by linarith
  have hGs := pk_Sr k y q N
  have hG0 : ∀ x, 2 < ‖x‖ → pk k y q N x = 0 := fun x hx => pk_far hyq.a1 (Or.inr hx)
  have hLn := pk_L2 hk0.le hyq.a1 q hNp
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hs1 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk
  have hsk : Real.sqrt k ≤ k := by
    have := Real.mul_self_sqrt hk0.le
    nlinarith
  have hki : 0 < k⁻¹ := inv_pos.2 hk0
  have hki1 : k⁻¹ ≤ (Real.sqrt k)⁻¹ := inv_anti₀ hs hsk
  have h1 := HB n hn a b h X Y hL k hk (pk k y q N) hGs hG0
  rw [bm_zero_time hL (traj_spec hn.nic (a, b)).2 k, hY] at h1
  obtain ⟨X', Y', hL', hY'⟩ := exists_wp hn y q (w1L_ge1 𝒩) hN hNp hNn
  have h2 := HS n hn y q hyq X' Y' hL' k hk
  rw [bm_zero_time hL' (traj_spec hn.nic (y, q)).2 k, hY'] at h2
  have h3 : L2B (sol n k (pk k y q N)) ≤ Real.sqrt CS * k⁻¹ ^ 2 := by
    have h4 := Real.sqrt_le_sqrt h2
    have e4 : k ^ 4 = (k ^ 2) ^ 2 := by ring
    rw [Real.sqrt_div hCS, e4, Real.sqrt_sq (sq_nonneg k)] at h4
    calc _ ≤ Real.sqrt CS / k ^ 2 := h4
      _ = _ := by rw [inv_pow, div_eq_mul_inv]
  refine h1.trans ?_
  have t1 : (Real.sqrt k)⁻¹ * L2B (sol n k (pk k y q N)) ≤
      Real.sqrt CS * (k⁻¹ ^ 2 * (Real.sqrt k)⁻¹) := by
    calc _ ≤ (Real.sqrt k)⁻¹ * (Real.sqrt CS * k⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have t2 : k⁻¹ ^ 3 * L2n (pk k y q N) ≤
      Real.sqrt (volume.real (closedBall (0 : E3) 2)) * (k⁻¹ ^ 2 * (Real.sqrt k)⁻¹) := by
    calc _ ≤ k⁻¹ ^ 3 * Real.sqrt (volume.real (closedBall (0 : E3) 2)) :=
          mul_le_mul_of_nonneg_left hLn (by positivity)
      _ = Real.sqrt (volume.real (closedBall (0 : E3) 2)) * (k⁻¹ ^ 2 * k⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hki1 (by positivity))
          (Real.sqrt_nonneg _)
  calc _ ≤ CB * (Real.sqrt CS * (k⁻¹ ^ 2 * (Real.sqrt k)⁻¹) +
        Real.sqrt (volume.real (closedBall (0 : E3) 2)) * (k⁻¹ ^ 2 * (Real.sqrt k)⁻¹)) :=
        mul_le_mul_of_nonneg_left (add_le_add t1 t2) hCB
    _ = _ := by ring

lemma root_lin {om γ E : ℂ} {g : ℝ} (h : (1 + om) ^ 2 = γ * Complex.exp (2 * E))
    (hom : ‖om‖ ≤ 1 / 2) (hγ : ‖γ - 1‖ ≤ g) (hg : g ≤ 1) (hE : ‖E‖ ≤ 1 / 2) :
    ‖om - E‖ ≤ 11 * g + 16 * ‖E‖ ^ 2 := by
  have hg0 : 0 ≤ g := (norm_nonneg _).trans hγ
  have he0 := norm_nonneg E
  have hw0 := norm_nonneg om
  have h2E : ‖2 * E‖ ≤ 1 := by
    rw [norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]; linarith
  have hexp : ‖Complex.exp (2 * E)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have h1 : (2 * E).re ≤ 1 := (Complex.re_le_norm _).trans h2E
    have h2 := Real.exp_le_exp.2 h1
    have h3 := Real.exp_one_lt_d9
    linarith
  have hid := Complex.norm_exp_sub_one_sub_id_le h2E
  have h2n : ‖2 * E‖ ^ 2 = 4 * ‖E‖ ^ 2 := by
    rw [norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]; ring
  rw [h2n] at hid
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℂ, Rr = om * (2 + om) - 2 * E := ⟨_, rfl⟩
  have eR : Rr = (γ - 1) * Complex.exp (2 * E) + (Complex.exp (2 * E) - 1 - 2 * E) := by
    rw [hRr]
    linear_combination h
  have hR : ‖Rr‖ ≤ 3 * g + 4 * ‖E‖ ^ 2 := by
    rw [eR]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have := mul_le_mul hγ hexp (norm_nonneg _) hg0
    linarith
  have hr0 := norm_nonneg Rr
  have hR4 : ‖Rr‖ ≤ 4 := by nlinarith
  have h2om : 3 / 2 ≤ ‖2 + om‖ := by
    have h1 := norm_sub_norm_le (2 : ℂ) (-om)
    rw [sub_neg_eq_add, norm_neg] at h1
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this] at h1
    linarith
  have homb : ‖om‖ * (3 / 2) ≤ 2 * ‖E‖ + ‖Rr‖ := by
    have e1 : om * (2 + om) = 2 * E + Rr := by rw [hRr]; ring
    have h1 := congrArg norm e1
    rw [norm_mul] at h1
    have h3 := norm_add_le (2 * E) Rr
    rw [norm_mul] at h3
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this] at h3
    have h4 := mul_le_mul_of_nonneg_left h2om hw0
    linarith
  have e2 : om - E = (Rr - om ^ 2) / 2 := by rw [hRr]; ring
  have h5 : ‖om - E‖ ≤ (‖Rr‖ + ‖om‖ ^ 2) / 2 := by
    rw [e2, norm_div]
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this]
    have := norm_sub_le Rr (om ^ 2)
    rw [norm_pow] at this
    linarith
  have h6 : ‖om‖ ^ 2 ≤ 4 * ‖E‖ ^ 2 + 6 * ‖Rr‖ := by
    have h7 : ‖om‖ ≤ (4 * ‖E‖ + 2 * ‖Rr‖) / 3 := by linarith
    have h8 : ‖om‖ ^ 2 ≤ ((4 * ‖E‖ + 2 * ‖Rr‖) / 3) ^ 2 := pow_le_pow_left₀ hw0 h7 2
    nlinarith [sq_nonneg (‖E‖ - ‖Rr‖), mul_nonneg hr0 (by linarith : (0:ℝ) ≤ 4 - ‖Rr‖)]
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.PP_J
#print axioms PaperVerify.IM3.root_lin
