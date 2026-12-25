import PaperVerify.IM3Kk

/-!
# If the data are small, the ray of the other medium passes near the same phase-space point (replaces
lem:packet)

* `J_lower`: `|JJ₁| ≥ c k^{−2}` (test packet at the exit point of medium 1);
* `far_J`: if the ray stays at distance at least `ρ` from `(y,−q)` on `[0,T]`, then `|JJ| ≤ C_ρ k^{−5/2}`;
* `near_pass`: if `kδ ≤ ε` and `k ≥ k_ρ`, the ray of medium 2 is at some time within `ρ` of
  `(x₁(Ts), p₁(Ts))`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

noncomputable def wL (𝒩 : CausticClass) : ℝ := max 9 (9 * cG 𝒩 1)

noncomputable def eL (𝒩 : CausticClass) : ℝ := eT (wL 𝒩) (Tb 𝒩)

/-- The parameter `λ` of the test packet -/
noncomputable def lamL (𝒩 : CausticClass) : ℝ := eL 𝒩 ^ 2 + 1

noncomputable def w1L (𝒩 : CausticClass) : ℝ := max (9 * cG 𝒩 1) (9 * lamL 𝒩 + eL 𝒩 ^ 2)

lemma eL_eq (𝒩 : CausticClass) : eL 𝒩 = eT (wL 𝒩) (Tb 𝒩) := rfl

lemma lamL_eq (𝒩 : CausticClass) : lamL 𝒩 = eL 𝒩 ^ 2 + 1 := rfl

lemma eL_ge (𝒩 : CausticClass) : 1 ≤ eL 𝒩 := eT_ge _ (by linarith [Tb_pos 𝒩])

lemma lamL_ge (𝒩 : CausticClass) : 1 ≤ lamL 𝒩 := by
  have := eL_ge 𝒩
  rw [lamL_eq]; nlinarith

lemma w1L_ge1 (𝒩 : CausticClass) : 9 * cG 𝒩 1 ≤ w1L 𝒩 := le_max_left _ _

lemma w1L_ge2 (𝒩 : CausticClass) : 9 * lamL 𝒩 + eL 𝒩 ^ 2 ≤ w1L 𝒩 := le_max_right _ _

attribute [irreducible] eL lamL w1L

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a b : E3} {X Y : ℝ → Mt}

lemma exists_lin (hn : 𝒩.mem n) (a b : E3) : ∃ X Y, LinSys (Wr n a b) (wL 𝒩) X Y ∧ Y 0 = N0 :=
  exists_wp hn a b (le_max_right _ _) N0_T N0_pos (N0_norm.trans (le_max_left _ _))

lemma M0_props (hL : LinSys (Wr n a b) (wL 𝒩) X Y) {Ts : ℝ} (h0 : 0 ≤ Ts) (hT : Ts ≤ Tb 𝒩) :
    (∀ i j, Mm X Y Ts i j = Mm X Y Ts j i) ∧ ‖Mm X Y Ts‖ ≤ eL 𝒩 ^ 2 ∧
    (∀ v : E3, 1 / eL 𝒩 ^ 2 * ‖v‖ ^ 2 ≤ (qf (Mm X Y Ts) v).im) ∧
    (Nl (lamL 𝒩) (Mm X Y Ts))ᵀ = Nl (lamL 𝒩) (Mm X Y Ts) ∧
    (∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤
      (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (Nl (lamL 𝒩) (Mm X Y Ts)) v)).im) ∧
    ‖Nl (lamL 𝒩) (Mm X Y Ts)‖ ≤ w1L 𝒩 := by
  have hTb : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have hM : ‖Mm X Y Ts‖ ≤ eL 𝒩 ^ 2 := by rw [eL_eq]; exact (XY_le hL h0 hT).2.2
  have hl := lamL_ge 𝒩
  refine ⟨fun i j => congrFun (congrFun (hL.M_symm Ts) j) i, hM,
    fun v => by rw [eL_eq]; exact Mm_im hL hTb h0 hT v,
    Nl_T (hL.M_symm Ts) _, Nl_pos hM (lamL_eq 𝒩).ge, ?_⟩
  exact (Nl_norm hM (by linarith)).trans (w1L_ge2 𝒩)

end

lemma low_aux {J A P K : ℂ} {ε cA cK : ℝ} (h : ‖J - A * P * K‖ ≤ ε) (hP : ‖P‖ = 1)
    (hA : cA ≤ ‖A‖) (hK : cK ≤ ‖K‖) (hcA : 0 ≤ cA) (hcK : 0 ≤ cK) : cA * cK - ε ≤ ‖J‖ := by
  have h1 : cA * cK ≤ ‖A * P * K‖ := by
    rw [norm_mul, norm_mul, hP, mul_one]
    exact mul_le_mul hA hK hcK (norm_nonneg _)
  have h2 := norm_sub_norm_le (A * P * K) J
  rw [norm_sub_rev] at h2
  linarith

lemma mdl_K0' {M : Mt} (hs : ∀ a b, M a b = M b a) {k lam c : ℝ} (hk : 0 < k) (hl : 0 < lam)
    (ps : E3) (hc : 0 < c) (hq : (q0 lam M ps).re ≤ -c) :
    ∫ s : ℝ, mF k lam M 0 0 ps s = Kk k lam M ps :=
  mdl_K0 hs hk hl ps (by linarith)

lemma q0_ne' {M : Mt} {lam c : ℝ} {ps : E3} (hc : 0 < c) (hq : (q0 lam M ps).re ≤ -c) :
    q0 lam M ps ≠ 0 := fun hz => by
  rw [hz, Complex.zero_re] at hq; linarith

set_option maxHeartbeats 800000 in
/-- **The lower bound** -/
theorem J_lower (𝒩 : CausticClass) : ∃ c k₀ : ℝ, 0 < c ∧ 1 ≤ k₀ ∧ ∀ n, 𝒩.mem n → ∀ a b, St a b →
    ∀ X Y, LinSys (Wr n a b) (wL 𝒩) X Y → ∀ Ts, ExitT 𝒩 n a b Ts → ∀ k : ℝ, k₀ ≤ k →
    c * k⁻¹ ^ 2 ≤ ‖JJ 𝒩 k (pk k (traj n (a, b) Ts).1 (-(traj n (a, b) Ts).2)
      (Nl (lamL 𝒩) (Mm X Y Ts))) (traj n (a, b)) X Y‖ := by
  by_cases hne : ∃ n, 𝒩.mem n
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun n hn => (hne ⟨n, hn⟩).elim⟩
  obtain ⟨n₀, hn₀⟩ := hne
  have he := eL_ge 𝒩
  have hlam := lamL_ge 𝒩
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  have heL0 : 0 < eL 𝒩 := by linarith
  have hc₂ : (0 : ℝ) < 1 / eL 𝒩 ^ 2 := by positivity
  have hc₂' : 1 / eL 𝒩 ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hE0 : (0 : ℝ) ≤ eL 𝒩 ^ 2 := by positivity
  have hcT : 1 / eL 𝒩 ^ 2 ≤ 1 / eT (wL 𝒩) (Tb 𝒩) ^ 2 := le_of_eq (by rw [eL_eq])
  have hll : eL 𝒩 ^ 2 + 1 ≤ lamL 𝒩 := (lamL_eq 𝒩).ge
  obtain ⟨C, hC, HA⟩ := asym 𝒩 (wL 𝒩) hc₂ hc₂' hcT hE0 hll (tauE_pos hn₀) (rhoE_pos hn₀)
  obtain ⟨cA, hcAd⟩ : ∃ cA : ℝ, cA = Real.exp (-(3 / 2 * eL 𝒩 ^ 2 * Tb 𝒩)) := ⟨_, rfl⟩
  have hcA : 0 < cA := by rw [hcAd]; positivity
  obtain ⟨Cq, hCqd⟩ : ∃ Cq : ℝ, Cq = 9 / 2 * eL 𝒩 ^ 2 + 27 / 2 * (eL 𝒩 ^ 2) ^ 2 := ⟨_, rfl⟩
  have hCq : 0 < Cq := by rw [hCqd]; positivity
  obtain ⟨cK, hcKd⟩ : ∃ cK : ℝ, cK = (Real.pi / (lamL 𝒩 / 2)) ^ ((3 : ℝ) / 2) *
      Real.sqrt (Real.pi / Cq) := ⟨_, rfl⟩
  have hcK : 0 < cK := by
    rw [hcKd]
    have : 0 < Real.sqrt (Real.pi / Cq) := Real.sqrt_pos.2 (by positivity)
    positivity
  refine ⟨cA * cK / 2, max 1 ((2 * C / (cA * cK)) ^ 2), by positivity, le_max_left _ _, ?_⟩
  intro n hn a b hSt X Y hL Ts hE k hk
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < k := by linarith
  have hTs0 : 0 ≤ Ts := (tauE_pos hn).le.trans hE.1
  have h6 : 0 < 6 / 𝒩.μ := by have := 𝒩.μ_pos; positivity
  have hTsT : Ts ≤ Tb 𝒩 := by
    have h86 : 6 / 𝒩.μ ≤ 8 / 𝒩.μ := by
      rw [div_le_div_iff_of_pos_right 𝒩.μ_pos]; norm_num
    have hTb : Tb 𝒩 = 8 / 𝒩.μ + 64 := rfl
    linarith [hE.2.1]
  obtain ⟨hsym, hM0, h0, -, -, -⟩ := M0_props hL hTs0 hTsT
  have hcross := cross_self hSt hn hE
  have hp : ‖(traj n (a, b) Ts).2‖ = 1 := by
    rw [hSt.energy hn, hn.nic.one _ (by rw [hE.2.2.1]; linarith [𝒩.r₀_lt])]
  have h := HA n hn a b hSt X Y hL k hk1 (traj n (a, b) Ts).1 (-(traj n (a, b) Ts).2)
    (Mm X Y Ts) hsym hM0 h0 Ts hcross
  have hc8 : (0 : ℝ) < 1 / eL 𝒩 ^ 2 / 8 := by positivity
  have hq0 := q0_re_le (M0 := Mm X Y Ts) hc₂ hc₂' hsym hM0 hE0 hll h0 hp
  have hq0' := q0_ne' hc8 hq0
  have ez1 : (traj n (a, b) Ts).2 + -(traj n (a, b) Ts).2 = 0 := add_neg_cancel _
  have ez2 : (traj n (a, b) Ts).1 - (traj n (a, b) Ts).1 = 0 := sub_self _
  have e1 : ∫ s, mF k (lamL 𝒩) (Mm X Y Ts) ((traj n (a, b) Ts).2 + -(traj n (a, b) Ts).2)
      ((traj n (a, b) Ts).1 - (traj n (a, b) Ts).1) (traj n (a, b) Ts).2 s =
      Kk k (lamL 𝒩) (Mm X Y Ts) (traj n (a, b) Ts).2 := by
    rw [ez1, ez2]
    exact mdl_K0' (M := Mm X Y Ts) hsym hk0 (by linarith) _ hc8 hq0
  have e2 : ‖(traj n (a, b) Ts).1 - (traj n (a, b) Ts).1‖ = 0 := by rw [ez2, norm_zero]
  have e3 : ‖Mm X Y Ts - Mm X Y Ts‖ = 0 := by rw [sub_self, norm_zero]
  have e4 : (Real.sqrt k)⁻¹ + ‖(traj n (a, b) Ts).1 - (traj n (a, b) Ts).1‖ +
      ‖Mm X Y Ts - Mm X Y Ts‖ = (Real.sqrt k)⁻¹ := by rw [e2, e3, add_zero, add_zero]
  rw [e1, e4] at h
  have hph := ph_one k (SS (traj n (a, b)) Ts) (traj n (a, b) Ts).2
    ((traj n (a, b) Ts).1 - (traj n (a, b) Ts).1)
  have hAl : cA ≤ ‖AA X Y Ts‖ := by rw [hcAd, eL_eq]; exact (AA_bound hL hTs0 hTsT).1
  have hKl : cK * k⁻¹ ^ 2 ≤ ‖Kk k (lamL 𝒩) (Mm X Y Ts) (traj n (a, b) Ts).2‖ := by
    rw [hcKd]
    refine Kk_ge hk0 (by linarith) hq0' ?_
    rw [hCqd]
    exact q0_norm hM0 hlam hp
  have hcKu : 0 ≤ cK * k⁻¹ ^ 2 := by positivity
  have main := low_aux h hph hAl hKl hcA.le hcKu
  refine le_trans ?_ main
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hk2 : (2 * C / (cA * cK)) ^ 2 ≤ k := (le_max_right _ _).trans hk
  have hsq : 2 * C / (cA * cK) ≤ Real.sqrt k := (Real.le_sqrt' (by positivity)).2 hk2
  rw [div_le_iff₀ (by positivity)] at hsq
  have hr : C * (Real.sqrt k)⁻¹ ≤ cA * cK / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hsk]; linarith
  have hu : (0 : ℝ) ≤ k⁻¹ ^ 2 := by positivity
  have h9 := mul_le_mul_of_nonneg_right hr hu
  linarith

set_option maxHeartbeats 800000 in
/-- **The upper bound when the ray stays away** -/
theorem far_J (𝒩 : CausticClass) (w₀ w₁ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ, 0 < C ∧ ∀ n, 𝒩.mem n →
    ∀ a b, St a b → ∀ X Y, LinSys (Wr n a b) w₀ X Y → ∀ k : ℝ, 1 ≤ k → ∀ (y q : E3) (N : Mt),
    (∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ ^ 2 ≤ (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) N v)).im) →
    ‖N‖ ≤ w₁ →
    (∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ρ ≤ ‖y - (traj n (a, b) σ).1‖ ∨ ρ ≤ ‖(traj n (a, b) σ).2 + q‖) →
    ‖JJ 𝒩 k (pk k y q N) (traj n (a, b)) X Y‖ ≤ C * k⁻¹ ^ 2 * (Real.sqrt k)⁻¹ := by
  have hT : (0 : ℝ) ≤ Tb 𝒩 := by linarith [Tb_pos 𝒩]
  obtain ⟨ca, Ca, hca, hCa, Habs⟩ := ovl_abs 𝒩 w₀
  obtain ⟨co, Co, hco, hCo, Hosc⟩ := ovl_osc 𝒩 w₀ w₁
  obtain ⟨Cg1, hCg1, Hg1⟩ := gauss_time 𝒩 (by positivity : 0 < ca / 2)
  obtain ⟨Cg2, hCg2, Hg2⟩ := gauss_time 𝒩 hco
  obtain ⟨D1, hD1, HD1⟩ := pow_exp 1 (by positivity : 0 < ca * ρ ^ 2 / 2)
  obtain ⟨C1, hC1def⟩ : ∃ C1 : ℝ, C1 = Ca * D1 + Co / ρ := ⟨_, rfl⟩
  have hC1 : 0 < C1 := by rw [hC1def]; positivity
  refine ⟨C1 * (Cg1 + Cg2), by positivity, ?_⟩
  intro n hn a b h X Y hL k hk y q N hNp hNn hout
  have hk0 : 0 < k := by linarith
  have hr1 : (Real.sqrt k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hk)
  obtain ⟨bo, hbo⟩ : ∃ bo : ℝ → ℝ, bo = fun σ =>
      C1 * k⁻¹ ^ 2 * (gt n a b (ca / 2 * k) σ y + gt n a b (co * k) σ y) := ⟨_, rfl⟩
  have hboσ : ∀ σ, bo σ = C1 * k⁻¹ ^ 2 * (gt n a b (ca / 2 * k) σ y + gt n a b (co * k) σ y) :=
    fun σ => by rw [hbo]
  have hu : (0 : ℝ) ≤ k⁻¹ ^ 2 := by positivity
  have hboc : Continuous bo := by
    rw [hbo]; exact continuous_const.mul ((gt_cσ hn a b _ y).add (gt_cσ hn a b _ y))
  have hboI : ∫ σ in (0:ℝ)..Tb 𝒩, bo σ ≤ C1 * k⁻¹ ^ 2 * ((Cg1 + Cg2) * (Real.sqrt k)⁻¹) := by
    have e : ∫ σ in (0:ℝ)..Tb 𝒩, bo σ = C1 * k⁻¹ ^ 2 *
        ((∫ σ in (0:ℝ)..Tb 𝒩, gt n a b (ca / 2 * k) σ y) +
          ∫ σ in (0:ℝ)..Tb 𝒩, gt n a b (co * k) σ y) := by
      simp only [hbo]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        ((gt_cσ hn a b _ y).intervalIntegrable _ _) ((gt_cσ hn a b _ y).intervalIntegrable _ _)]
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC1.le hu)
    have i1 := Hg1 n hn a b h k hk0 y
    have i2 := Hg2 n hn a b h k hk0 y
    linarith
  have Hout : ∀ σ ∈ Ioc (0:ℝ) (Tb 𝒩),
      ‖∫ x, pk k y q N x * bm k (traj n (a, b)) X Y σ x‖ ≤ bo σ := by
    intro σ hσ'
    have h0' : 0 ≤ σ := hσ'.1.le
    have hσ : σ ≤ Tb 𝒩 := hσ'.2
    rw [hboσ]
    have g1 := (gt_pos (n := n) (a := a) (b := b) (ca / 2 * k) σ y).le
    have g2 := (gt_pos (n := n) (a := a) (b := b) (co * k) σ y).le
    obtain ⟨I, hI⟩ : ∃ I : ℝ,
        I = ‖∫ x, pk k y q N x * bm k (traj n (a, b)) X Y σ x‖ := ⟨_, rfl⟩
    have hI0 : 0 ≤ I := by rw [hI]; exact norm_nonneg _
    rw [← hI]
    rcases hout σ h0' hσ with hr | hr
    · have h1 := Habs n hn a b h X Y hL k hk y q N hNp σ h0' hσ
      rw [← hI] at h1
      have h2 : gt n a b (ca * k) σ y ≤ D1 * k⁻¹ * gt n a b (ca / 2 * k) σ y := by
        rw [gt_eq, gt_eq]
        have h3 := HD1 k hk
        rw [pow_one] at h3
        have h4 : ρ ^ 2 ≤ ‖y - (traj n (a, b) σ).1‖ ^ 2 := pow_le_pow_left₀ hρ.le hr 2
        have h4' := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ca / 2 * k)
        have h5 : Real.exp (-(ca * k * ‖y - (traj n (a, b) σ).1‖ ^ 2)) ≤
            Real.exp (-(ca * ρ ^ 2 / 2 * k)) *
              Real.exp (-(ca / 2 * k * ‖y - (traj n (a, b) σ).1‖ ^ 2)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          linarith
        have h6 : Real.exp (-(ca * ρ ^ 2 / 2 * k)) ≤ D1 * k⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hk0, mul_comm]; exact h3
        exact h5.trans (mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le)
      have h7 : I ≤ Ca * (k⁻¹ * 1) * (D1 * k⁻¹ * gt n a b (ca / 2 * k) σ y) :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hr1 (inv_nonneg.2 hk0.le)) hCa.le) h2 (gt_pos _ _ _).le
          (by positivity))
      have e : C1 * k⁻¹ ^ 2 * (gt n a b (ca / 2 * k) σ y + gt n a b (co * k) σ y) =
          Ca * (k⁻¹ * 1) * (D1 * k⁻¹ * gt n a b (ca / 2 * k) σ y) +
            (Co / ρ * k⁻¹ ^ 2 * gt n a b (ca / 2 * k) σ y +
              C1 * k⁻¹ ^ 2 * gt n a b (co * k) σ y) := by rw [hC1def]; ring
      have p : 0 ≤ Co / ρ * k⁻¹ ^ 2 * gt n a b (ca / 2 * k) σ y +
          C1 * k⁻¹ ^ 2 * gt n a b (co * k) σ y :=
        add_nonneg (mul_nonneg (mul_nonneg (by positivity) hu) g1)
          (mul_nonneg (mul_nonneg hC1.le hu) g2)
      rw [e]; linarith
    · have h1 := Hosc n hn a b h X Y hL k hk y q N hNp hNn σ h0' hσ
      rw [← hI] at h1
      have h2 : ρ * I ≤ Co * k⁻¹ ^ 2 * gt n a b (co * k) σ y :=
        (mul_le_mul_of_nonneg_right hr hI0).trans h1
      have h3 : I ≤ Co / ρ * k⁻¹ ^ 2 * gt n a b (co * k) σ y := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hρ, mul_comm]; exact h2
      have e : C1 * k⁻¹ ^ 2 * (gt n a b (ca / 2 * k) σ y + gt n a b (co * k) σ y) =
          Co / ρ * k⁻¹ ^ 2 * gt n a b (co * k) σ y +
            (Ca * D1 * k⁻¹ ^ 2 * gt n a b (co * k) σ y +
              C1 * k⁻¹ ^ 2 * gt n a b (ca / 2 * k) σ y) := by rw [hC1def]; ring
      have p : 0 ≤ Ca * D1 * k⁻¹ ^ 2 * gt n a b (co * k) σ y +
          C1 * k⁻¹ ^ 2 * gt n a b (ca / 2 * k) σ y :=
        add_nonneg (mul_nonneg (mul_nonneg (by positivity) hu) g2)
          (mul_nonneg (mul_nonneg hC1.le hu) g1)
      rw [e]; linarith
  rw [JJ]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hT
    (Eventually.of_forall Hout) (hboc.intervalIntegrable _ _)
  refine h1.trans (hboI.trans (le_of_eq ?_))
  ring

set_option maxHeartbeats 800000 in
/-- **If the data are small, the ray passes nearby** -/
theorem near_pass (𝒩 : CausticClass) : ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : ℝ, 0 < ρ → ∃ k₀ : ℝ, 1 ≤ k₀ ∧
    ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ → ∀ k : ℝ, k₀ ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ,
    IsScatGreen 𝒩.r₀ n₁ k Gs₁ → IsScatGreen 𝒩.r₀ n₂ k Gs₂ → ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ →
    k * δ ≤ ε → ∀ a b, St a b → ∀ Ts, ExitT 𝒩 n₁ a b Ts →
    ∃ σ, 0 ≤ σ ∧ σ ≤ Tb 𝒩 ∧ ‖(traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) σ).1‖ < ρ ∧
      ‖(traj n₂ (a, b) σ).2 + -(traj n₁ (a, b) Ts).2‖ < ρ := by
  obtain ⟨c, k₁, hc, hk₁, HL⟩ := J_lower 𝒩
  obtain ⟨CJ, hCJ, HJ⟩ := J_cmp 𝒩 (wL 𝒩) (w1L_ge1 𝒩)
  refine ⟨c / (4 * (CJ + 1)), by positivity, fun ρ hρ => ?_⟩
  obtain ⟨Cf, hCf, HF⟩ := far_J 𝒩 (wL 𝒩) (w1L 𝒩) hρ
  refine ⟨max k₁ ((4 * (Cf + CJ) / c) ^ 2), hk₁.trans (le_max_left _ _), ?_⟩
  intro n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ hkδ a b hSt Ts hE
  have hkk₁ : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk1 : 1 ≤ k := hk₁.trans hkk₁
  have hk0 : 0 < k := by linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨X₁, Y₁, hL₁, hY₁⟩ := exists_lin h₁ a b
  obtain ⟨X₂, Y₂, hL₂, hY₂⟩ := exists_lin h₂ a b
  have hTs0 : 0 ≤ Ts := (tauE_pos h₁).le.trans hE.1
  have h6 : 0 < 6 / 𝒩.μ := by have := 𝒩.μ_pos; positivity
  have hTsT : Ts ≤ Tb 𝒩 := by
    have h86 : 6 / 𝒩.μ ≤ 8 / 𝒩.μ := by
      rw [div_le_div_iff_of_pos_right 𝒩.μ_pos]; norm_num
    have hTb : Tb 𝒩 = 8 / 𝒩.μ + 64 := rfl
    linarith [hE.2.1]
  obtain ⟨-, -, -, hNT, hNp, hNn⟩ := M0_props hL₁ hTs0 hTsT
  have hp : ‖(traj n₁ (a, b) Ts).2‖ = 1 := by
    rw [hSt.energy h₁, h₁.nic.one _ (by rw [hE.2.2.1]; linarith [𝒩.r₀_lt])]
  have hyq : St (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2) := ⟨hE.2.2.1, by rw [norm_neg, hp]⟩
  have hfar : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ρ ≤ ‖(traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) σ).1‖ ∨
      ρ ≤ ‖(traj n₂ (a, b) σ).2 + -(traj n₁ (a, b) Ts).2‖ := fun σ h0 hσ => by
    by_cases hh : ρ ≤ ‖(traj n₁ (a, b) Ts).1 - (traj n₂ (a, b) σ).1‖
    · exact Or.inl hh
    · exact Or.inr (hcon σ h0 hσ (not_le.1 hh))
  have i1 := HL n₁ h₁ a b hSt X₁ Y₁ hL₁ Ts hE k hkk₁
  have i2 := HJ n₁ n₂ h₁ h₂ k hk1 Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ a b hSt X₁ Y₁ X₂ Y₂ hL₁ hL₂ hY₁ hY₂
    (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2) hyq (Nl (lamL 𝒩) (Mm X₁ Y₁ Ts)) hNT hNp hNn
  have i3 := HF n₂ h₂ a b hSt X₂ Y₂ hL₂ k hk1 (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2)
    (Nl (lamL 𝒩) (Mm X₁ Y₁ Ts)) hNp hNn hfar
  obtain ⟨J₁, hJ₁⟩ : ∃ J₁ : ℂ, J₁ = JJ 𝒩 k (pk k (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2)
      (Nl (lamL 𝒩) (Mm X₁ Y₁ Ts))) (traj n₁ (a, b)) X₁ Y₁ := ⟨_, rfl⟩
  obtain ⟨J₂, hJ₂⟩ : ∃ J₂ : ℂ, J₂ = JJ 𝒩 k (pk k (traj n₁ (a, b) Ts).1 (-(traj n₁ (a, b) Ts).2)
      (Nl (lamL 𝒩) (Mm X₁ Y₁ Ts))) (traj n₂ (a, b)) X₂ Y₂ := ⟨_, rfl⟩
  rw [← hJ₁] at i1 i2
  rw [← hJ₂] at i2 i3
  have i4 : ‖J₁‖ ≤ ‖J₂‖ + ‖J₁ - J₂‖ := by
    have := norm_add_le J₂ (J₁ - J₂)
    rwa [add_sub_cancel] at this
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hk2 : (4 * (Cf + CJ) / c) ^ 2 ≤ k := (le_max_right _ _).trans hk
  have hsq : 4 * (Cf + CJ) / c ≤ Real.sqrt k := (Real.le_sqrt' (by positivity)).2 hk2
  rw [div_le_iff₀ hc] at hsq
  have hr : (Cf + CJ) * (Real.sqrt k)⁻¹ ≤ c / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hsk]; linarith
  have hu : (0 : ℝ) < k⁻¹ ^ 2 := by positivity
  have hδk : δ / k ≤ c / (4 * (CJ + 1)) * k⁻¹ ^ 2 := by
    have e : δ / k = k * δ * k⁻¹ ^ 2 := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right hkδ hu.le
  have hε : CJ * (c / (4 * (CJ + 1))) ≤ c / 4 := by
    have e : c / 4 = (CJ + 1) * (c / (4 * (CJ + 1))) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have i5 : CJ * (δ / k) ≤ c / 4 * k⁻¹ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hδk hCJ
    have h2 := mul_le_mul_of_nonneg_right hε hu.le
    calc CJ * (δ / k) ≤ CJ * (c / (4 * (CJ + 1)) * k⁻¹ ^ 2) := this
      _ = CJ * (c / (4 * (CJ + 1))) * k⁻¹ ^ 2 := by ring
      _ ≤ _ := h2
  have i6 := mul_le_mul_of_nonneg_right hr hu.le
  have i7 : c * k⁻¹ ^ 2 ≤ c / 2 * k⁻¹ ^ 2 := by
    have e1 : Cf * k⁻¹ ^ 2 * (Real.sqrt k)⁻¹ + CJ * (δ / k + k⁻¹ ^ 2 * (Real.sqrt k)⁻¹) =
        (Cf + CJ) * (Real.sqrt k)⁻¹ * k⁻¹ ^ 2 + CJ * (δ / k) := by ring
    linarith
  have h10 := mul_pos hc hu
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.J_lower
#print axioms PaperVerify.IM3.far_J
#print axioms PaperVerify.IM3.near_pass
