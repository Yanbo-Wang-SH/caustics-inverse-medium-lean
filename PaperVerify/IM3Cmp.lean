import PaperVerify.IM3BeamId
import PaperVerify.IM3Rad

/-!
# Comparison of the space-time integrals of wave packets in two media

`pk k a b N = χ(·−a)·gp k 1 0 a b N`: the wave packet at `(a,b)` with matrix `N`; it does not depend
on the medium. `JJ = ∫₀^T∫ G χ_σψ_σ`.
* `bm_zero_time`: `χ₀ψ₀ = pk k a b (Y 0)`; `pk_blob`: `pk` is a `Blob`;
* **`J_cmp`**: for a test packet `G = pk k y q N` (`|y| = 3/2`, `|q| = 1`, `N` symmetric, `Im N ≥ I`),
  `|JJ[n₁] − JJ[n₂]| ≤ C (δ/k + k^{−5/2})`.
  This follows from `beam_id`, `sharp_L2` (for `G`) and `data_blob`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The initial matrix `iI` -/
noncomputable def N0 : Mt := Complex.I • (1 : Mt)

lemma N0_T : N0ᵀ = N0 := by simp [N0]

lemma N0_pos (v : EuclideanSpace ℂ (Fin 3)) :
    ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N0 v)).im := by
  have e : Matrix.toEuclideanCLM (𝕜 := ℂ) N0 v = Complex.I • v := by simp [N0]
  have h2 : inner ℂ v (Complex.I • v) = Complex.I * inner ℂ v v := inner_smul_right _ _ _
  rw [e, h2, Complex.I_mul_im]
  exact le_of_eq (inner_self_eq_norm_sq (𝕜 := ℂ) v).symm

lemma N0_norm : ‖N0‖ ≤ 9 := by
  have := mat_norm_le (A := N0) zero_le_one (fun i j => by
    rw [N0, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp)
  linarith

/-- The wave packet at `(a,b)` with matrix `N` -/
noncomputable def pk (k : ℝ) (a b : E3) (N : Mt) (x : E3) : ℂ := chc a x * gp k 1 0 a b N x

lemma pk_zero {k : ℝ} {a b : E3} {N : Mt} {x : E3} (hx : 1 / 2 ≤ ‖x - a‖) : pk k a b N x = 0 := by
  simp [pk, chc, ch_zero hx]

lemma pk_Sr (k : ℝ) (a b : E3) (N : Mt) : Sr (pk k a b N) :=
  ⟨contDiff_infty.1 ((chc_smooth a).mul (gp_smooth k 1 0 a b N)) 1,
   HasCompactSupport.intro (isCompact_closedBall a (1 / 2)) fun x hx => pk_zero (by
      have : 1 / 2 < ‖x - a‖ := by simpa [dist_eq_norm] using hx
      exact this.le)⟩

lemma qf_im_of_pos {N : Mt}
    (hNp : ∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im)
    (y : E3) : ‖y‖ ^ 2 ≤ (qf N y).im := by
  have := hNp (cv y)
  rwa [← qf_eq, cv_norm] at this

lemma pk_norm_le {k : ℝ} (hk : 0 ≤ k) (a b : E3) {N : Mt}
    (hNp : ∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im)
    (x : E3) : ‖pk k a b N x‖ ≤ Real.exp (-(1 / 2 * k * ‖x - a‖ ^ 2)) := by
  rw [pk, norm_mul, norm_gp, norm_one, one_mul]
  have h1 := chc_norm_le a x
  have h2 : Real.exp (-(k * (qf N (x - a)).im / 2)) ≤ Real.exp (-(1 / 2 * k * ‖x - a‖ ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (qf_im_of_pos hNp (x - a)) hk
    linarith
  calc _ ≤ 1 * Real.exp (-(k * (qf N (x - a)).im / 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ _ := by rw [one_mul]; exact h2

lemma pk_far {k : ℝ} {a b : E3} {N : Mt} (ha : ‖a‖ = 3 / 2) {x : E3} (hx : ‖x‖ < 1 ∨ 2 < ‖x‖) :
    pk k a b N x = 0 := by
  refine pk_zero ?_
  rcases hx with hx | hx
  · have := norm_sub_norm_le a x
    rw [norm_sub_rev] at this; linarith
  · have := norm_sub_norm_le x a
    linarith

lemma pk_blob {k : ℝ} (hk : 0 ≤ k) {a : E3} (ha : ‖a‖ = 3 / 2) (b : E3) {N : Mt}
    (hNp : ∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im) :
    Blob (1 / 2) k 1 (pk k a b N) :=
  ⟨pk_Sr k a b N, fun x hx => pk_far ha (Or.inl hx), fun x hx => pk_far ha (Or.inr hx), zero_le_one,
    ⟨a, ha, fun y => by rw [one_mul]; exact pk_norm_le hk a b hNp y⟩⟩

lemma bm_zero_time {W : ℝ → Mt} {w : ℝ} {X Y : ℝ → Mt} (h : LinSys W w X Y) {z : ℝ → E3 × E3}
    {a b : E3} (hz0 : z 0 = (a, b)) (k : ℝ) : bm k z X Y 0 = pk k a b (Y 0) := by
  funext x
  have e1 : AA X Y 0 = 1 := by simp [AA]
  have e2 : SS z 0 = 0 := by simp [SS]
  have e4 := h.Xinv_mul 0
  rw [h.X0, Matrix.mul_one] at e4
  have e3 : Mm X Y 0 = Y 0 := by rw [Mm, h.X0, e4, Matrix.mul_one]
  rw [bm, wps, e1, e2, e3, hz0, pk]

/-- The space-time integral of a test function against the truncated wave packet -/
noncomputable def JJ (𝒩 : CausticClass) (k : ℝ) (G : E3 → ℂ) (z : ℝ → E3 × E3) (X Y : ℝ → Mt) : ℂ :=
  ∫ σ in (0:ℝ)..Tb 𝒩, ∫ x, G x * bm k z X Y σ x

lemma pk_L2 {k : ℝ} (hk : 0 ≤ k) {a : E3} (ha : ‖a‖ = 3 / 2) (b : E3) {N : Mt}
    (hNp : ∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im) :
    L2n (pk k a b N) ≤ Real.sqrt (volume.real (closedBall (0 : E3) 2)) := by
  refine Real.sqrt_le_sqrt ?_
  have hs := pk_Sr k a b N
  have h0 : ∀ x, 2 < ‖x‖ → pk k a b N x = 0 := fun x hx => pk_far ha (Or.inr hx)
  have ic : Integrable ((closedBall (0 : E3) 2).indicator fun _ : E3 => (1 : ℝ)) :=
    (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have h1 := integral_mono (int_sq hs.c1.continuous h0) ic (fun x => by
    show ‖pk k a b N x‖ ^ 2 ≤ (closedBall (0 : E3) 2).indicator (fun _ : E3 => (1 : ℝ)) x
    by_cases hx : x ∈ closedBall (0 : E3) 2
    · rw [indicator_of_mem hx]
      have h2 := pk_norm_le hk a b hNp x
      have h3 : Real.exp (-(1 / 2 * k * ‖x - a‖ ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ 1 / 2 * k * ‖x - a‖ ^ 2 := by positivity
        linarith)
      have h4 := norm_nonneg (pk k a b N x)
      nlinarith
    · have hx' : 2 < ‖x‖ := by simpa using hx
      rw [indicator_of_notMem hx, h0 x hx', norm_zero]; norm_num)
  rwa [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one] at h1

/-- **The difference of the space-time integrals in two media** -/
theorem J_cmp (𝒩 : CausticClass) (w₀ : ℝ) {w₁ : ℝ} (hw₁ : 9 * cG 𝒩 1 ≤ w₁) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ → ∀ k : ℝ, 1 ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ,
    IsScatGreen 𝒩.r₀ n₁ k Gs₁ → IsScatGreen 𝒩.r₀ n₂ k Gs₂ → ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ →
    ∀ a b, St a b → ∀ X₁ Y₁ X₂ Y₂, LinSys (Wr n₁ a b) w₀ X₁ Y₁ → LinSys (Wr n₂ a b) w₀ X₂ Y₂ →
    Y₁ 0 = N0 → Y₂ 0 = N0 → ∀ y q, St y q → ∀ N : Mt, Nᵀ = N →
    (∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im) →
    ‖N‖ ≤ w₁ →
      ‖JJ 𝒩 k (pk k y q N) (traj n₁ (a, b)) X₁ Y₁ - JJ 𝒩 k (pk k y q N) (traj n₂ (a, b)) X₂ Y₂‖ ≤
        C * (δ / k + k⁻¹ ^ 2 * (Real.sqrt k)⁻¹) := by
  obtain ⟨CB, hCB, HB⟩ := beam_id 𝒩 w₀ 3
  obtain ⟨CS, hCS, HS⟩ := sharp_L2 𝒩 w₁
  obtain ⟨CD, hCD, HD⟩ := data_blob (μ := 𝒩.μ) (M := 𝒩.M 0) (c := 1 / 2) 𝒩.μ_pos (by norm_num)
  have hV : 0 ≤ volume.real (closedBall (0 : E3) 2) := measureReal_nonneg
  refine ⟨2 * CB * (Real.sqrt CS + Real.sqrt (volume.real (closedBall (0 : E3) 2))) + 2 * CD,
    by positivity, ?_⟩
  intro n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ a b h X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂ y q hyq N hN hNp hNn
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
  -- a single medium
  have key : ∀ n, 𝒩.mem n → ∀ X Y, LinSys (Wr n a b) w₀ X Y → Y 0 = N0 →
      ‖2 * Complex.I * k * PP n k (pk k y q N) (pk k a b N0) + JJ 𝒩 k (pk k y q N) (traj n (a, b)) X Y‖ ≤
        CB * (Real.sqrt CS + Real.sqrt (volume.real (closedBall (0 : E3) 2))) *
          (k⁻¹ ^ 2 * (Real.sqrt k)⁻¹) := by
    intro n hn X Y hL hY
    have h1 := HB n hn a b h X Y hL k hk (pk k y q N) hGs hG0
    rw [bm_zero_time hL (traj_spec hn.nic (a, b)).2 k, hY] at h1
    obtain ⟨X', Y', hL', hY'⟩ := exists_wp hn y q hw₁ hN hNp hNn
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
  have k1 := key n₁ h₁ X₁ Y₁ hL₁ hY₁
  have k2 := key n₂ h₂ X₂ Y₂ hL₂ hY₂
  have hd := HD 𝒩.r₀ n₁ n₂ 𝒩.r₀_pos.le 𝒩.r₀_lt h₁.cls h₂.cls k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ 1 1
    (pk k y q N) (pk k a b N0) (pk_blob hk0.le hyq.a1 q hNp) (pk_blob hk0.le h.a1 b N0_pos)
  have e : JJ 𝒩 k (pk k y q N) (traj n₁ (a, b)) X₁ Y₁ - JJ 𝒩 k (pk k y q N) (traj n₂ (a, b)) X₂ Y₂ =
      (2 * Complex.I * k * PP n₁ k (pk k y q N) (pk k a b N0) +
        JJ 𝒩 k (pk k y q N) (traj n₁ (a, b)) X₁ Y₁) -
      (2 * Complex.I * k * PP n₂ k (pk k y q N) (pk k a b N0) +
        JJ 𝒩 k (pk k y q N) (traj n₂ (a, b)) X₂ Y₂) -
      2 * Complex.I * k * (PP n₁ k (pk k y q N) (pk k a b N0) - PP n₂ k (pk k y q N) (pk k a b N0)) := by
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have a5 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have e2 : ‖2 * Complex.I * (k : ℂ) *
      (PP n₁ k (pk k y q N) (pk k a b N0) - PP n₂ k (pk k y q N) (pk k a b N0))‖ =
      2 * k * ‖PP n₁ k (pk k y q N) (pk k a b N0) - PP n₂ k (pk k y q N) (pk k a b N0)‖ := by
    simp only [norm_mul, a5, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hk0.le]
  rw [e2]
  have t3 : 2 * k * ‖PP n₁ k (pk k y q N) (pk k a b N0) - PP n₂ k (pk k y q N) (pk k a b N0)‖ ≤
      2 * CD * (δ / k) := by
    calc _ ≤ 2 * k * (CD * 1 * 1 * δ / k ^ 2) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = _ := by field_simp
  have t4 := (norm_sub_le _ _).trans (add_le_add k1 k2)
  have hq0 : 0 ≤ k⁻¹ ^ 2 * (Real.sqrt k)⁻¹ := by positivity
  have hd0 : 0 ≤ δ / k := by positivity
  have c1 : 0 ≤ 2 * CB * (Real.sqrt CS + Real.sqrt (volume.real (closedBall (0 : E3) 2))) * (δ / k) := by
    positivity
  have c2 : 0 ≤ 2 * CD * (k⁻¹ ^ 2 * (Real.sqrt k)⁻¹) := by positivity
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.J_cmp
