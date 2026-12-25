import PaperVerify.IM3Asy3

/-!
# Exit geometry

For a ray with starting data `|a| = 3/2`, `|b| = 1`, `a·b ≤ −1`:

* `exit_exists`: there is `Ts` with `|x(Ts)| = 3/2` and `x·p(Ts) ≥ μTs/4 > 0`, and `Ts` is bounded above and
  below by constants depending only on the class;
* `cross_self`: `Cross` holds for `(y,q) = (x(Ts), −p(Ts))` (`x·p` grows at rate `≥ μ/2`, so self-intersections
  need no discussion);
* `cross_near`: if the trajectory in another medium is uniformly close on `[0,T]`, then `Cross` also holds for
  it (with `ρ` halved).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- `x·p` -/
noncomputable def qq (n : E3 → ℝ) (a b : E3) (σ : ℝ) : ℝ :=
  ⟪(traj n (a, b) σ).1, (traj n (a, b) σ).2⟫

noncomputable def Kq (𝒩 : CausticClass) : ℝ := 𝒩.M 0 ^ 2 + 3 / 2 * cG 𝒩 0

/-- Half-width of the window -/
noncomputable def tauE (𝒩 : CausticClass) : ℝ := min (1 / (4 * 𝒩.M 0)) (1 / (2 * Kq 𝒩))

/-- Phase-space distance outside the window -/
noncomputable def rhoE (𝒩 : CausticClass) : ℝ := 𝒩.μ * tauE 𝒩 / (2 * (𝒩.M 0 + 3 / 2))

section

variable {𝒩 : CausticClass} {n n' : E3 → ℝ} {a b : E3}

lemma Kq_ge (hn : 𝒩.mem n) : 1 ≤ Kq 𝒩 := by
  have h1 := M0_ge hn
  have h2 := cG_nonneg 𝒩 0
  unfold Kq; nlinarith

lemma tauE_pos (hn : 𝒩.mem n) : 0 < tauE 𝒩 := by
  have h1 := M0_ge hn
  have h2 := Kq_ge hn
  exact lt_min (by positivity) (by positivity)

lemma tauE_le (hn : 𝒩.mem n) : 𝒩.M 0 * tauE 𝒩 ≤ 1 / 4 ∧ tauE 𝒩 ≤ 1 / 4 ∧
    tauE 𝒩 ≤ 1 / (2 * Kq 𝒩) := by
  have h1 := M0_ge hn
  have h3 : tauE 𝒩 ≤ 1 / (4 * 𝒩.M 0) := min_le_left _ _
  have h4 : 𝒩.M 0 * (1 / (4 * 𝒩.M 0)) = 1 / 4 := by field_simp
  have h5 : 𝒩.M 0 * tauE 𝒩 ≤ 1 / 4 := by
    rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
  refine ⟨h5, ?_, min_le_right _ _⟩
  have := tauE_pos hn
  nlinarith

lemma rhoE_pos (hn : 𝒩.mem n) : 0 < rhoE 𝒩 := by
  have h1 := M0_ge hn
  have h2 := tauE_pos hn
  have h3 := 𝒩.μ_pos
  unfold rhoE; positivity

lemma qq_mono (h : St a b) (hn : 𝒩.mem n) {σ σ' : ℝ} (hs : σ ≤ σ') :
    qq n a b σ + 𝒩.μ / 2 * (σ' - σ) ≤ qq n a b σ' := by
  have hz := (traj_spec hn.nic (a, b)).1
  choose c hc hd using fun σ => hz.dxp hn.nic (h.energy hn) σ
  have hm : Monotone fun s => qq n a b s - 𝒩.μ / 2 * s := by
    have hd' : ∀ s, HasDerivAt (fun s => qq n a b s - 𝒩.μ / 2 * s) (c s - 𝒩.μ / 2 * 1) s :=
      fun s => (hd s).sub ((hasDerivAt_id s).const_mul (𝒩.μ / 2))
    refine monotone_of_deriv_nonneg (fun s => (hd' s).differentiableAt) fun s => ?_
    rw [(hd' s).deriv]; linarith [hc s]
  have h1 : qq n a b σ - 𝒩.μ / 2 * σ ≤ qq n a b σ' - 𝒩.μ / 2 * σ' := hm hs
  linarith

lemma qq_le (h : St a b) (hn : 𝒩.mem n) {σ : ℝ} (hσ : 0 ≤ σ) :
    qq n a b σ ≤ ⟪a, b⟫ + Kq 𝒩 * σ := by
  have h1 := h.x_lip hn σ 0
  have h2 := St.p_lip (a := a) (b := b) hn σ 0
  rw [(St.zero hn).1, sub_zero, abs_of_nonneg hσ] at h1
  rw [(St.zero hn).2, sub_zero, abs_of_nonneg hσ] at h2
  have h3 := (h.p_bd hn σ).2
  have hM := M0_ge hn
  have e : qq n a b σ = ⟪a, b⟫ + ⟪(traj n (a, b) σ).1 - a, (traj n (a, b) σ).2⟫ +
      ⟪a, (traj n (a, b) σ).2 - b⟫ := by
    rw [qq, inner_sub_left, inner_sub_right]; ring
  have i1 := (real_inner_le_norm ((traj n (a, b) σ).1 - a) (traj n (a, b) σ).2).trans
    (mul_le_mul h1 h3 (norm_nonneg _) (mul_nonneg (by linarith) hσ))
  have i2 := (real_inner_le_norm a ((traj n (a, b) σ).2 - b)).trans
    (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  rw [h.a1] at i2
  rw [e, Kq]; nlinarith

/-- Exit data -/
def ExitT (𝒩 : CausticClass) (n : E3 → ℝ) (a b : E3) (Ts : ℝ) : Prop :=
  tauE 𝒩 ≤ Ts ∧ Ts ≤ 1 + 6 / 𝒩.μ ∧ ‖(traj n (a, b) Ts).1‖ = 3 / 2 ∧ 𝒩.μ / 4 * Ts ≤ qq n a b Ts

set_option maxHeartbeats 800000 in
theorem exit_exists (h : St a b) (hn : 𝒩.mem n) (hq : ⟪a, b⟫ ≤ -1) : ∃ Ts, ExitT 𝒩 n a b Ts := by
  have hz := (traj_spec hn.nic (a, b)).1
  have hμ := 𝒩.μ_pos
  have hK := Kq_ge hn
  have hgc : Continuous fun s => ‖(traj n (a, b) s).1‖ ^ 2 :=
    continuous_iff_continuousAt.2 fun s => (hz.dsq s).continuousAt
  have hg0 : ‖(traj n (a, b) 0).1‖ ^ 2 = 9 / 4 := by rw [(St.zero hn).1, h.a1]; norm_num
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : ℝ, σ₀ = 1 / (2 * Kq 𝒩) := ⟨_, rfl⟩
  have hσ₀p : 0 < σ₀ := by rw [hσ₀]; positivity
  have hσ₀K : Kq 𝒩 * σ₀ = 1 / 2 := by rw [hσ₀]; field_simp
  have hσ₀1 : σ₀ ≤ 1 := by nlinarith
  -- step 1: `g(σ₀) < 9/4`
  have s1 : ‖(traj n (a, b) σ₀).1‖ ^ 2 + σ₀ ≤ 9 / 4 := by
    have hd : ∀ s, HasDerivAt (fun s => ‖(traj n (a, b) s).1‖ ^ 2 + s) (2 * qq n a b s + 1) s :=
      fun s => (hz.dsq s).add (hasDerivAt_id s)
    have ha : AntitoneOn (fun s => ‖(traj n (a, b) s).1‖ ^ 2 + s) (Icc 0 σ₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 σ₀)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [(hd s).deriv]
      rw [interior_Icc] at hs
      have h1 := qq_le h hn hs.1.le
      have h2 := mul_le_mul_of_nonneg_left hs.2.le (by linarith : (0:ℝ) ≤ Kq 𝒩)
      linarith
    have h1 := ha (left_mem_Icc.2 hσ₀p.le) (right_mem_Icc.2 hσ₀p.le) hσ₀p.le
    have h2 : ‖(traj n (a, b) σ₀).1‖ ^ 2 + σ₀ ≤ ‖(traj n (a, b) 0).1‖ ^ 2 + 0 := h1
    rw [hg0] at h2; linarith
  -- step 2: `g(σ₀ + 6/μ) ≥ 9/4`
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁ : ℝ, σ₁ = σ₀ + 6 / 𝒩.μ := ⟨_, rfl⟩
  have h6 : 0 < 6 / 𝒩.μ := by positivity
  have hσ₁0 : 0 ≤ σ₁ := by rw [hσ₁]; linarith
  have hμσ : 6 ≤ 𝒩.μ * σ₁ := by
    have : 𝒩.μ * (6 / 𝒩.μ) = 6 := by field_simp
    rw [hσ₁]; nlinarith
  have s2 : 9 / 4 ≤ ‖(traj n (a, b) σ₁).1‖ ^ 2 := by
    have h1 := (hz.conv hn.nic (h.energy hn) hσ₁0).2
    rw [(St.zero hn).1, (St.zero hn).2, h.a1] at h1
    have h2 : -(3 / 2) ≤ ⟪a, b⟫ := by
      have := abs_real_inner_le_norm a b
      rw [h.a1, h.b1] at this
      linarith [(abs_le.1 this).1]
    have h7 := mul_le_mul_of_nonneg_left h2 hσ₁0
    have h8 := mul_le_mul_of_nonneg_left hμσ hσ₁0
    nlinarith
  -- step 3: intermediate value theorem
  have hmem : (9 / 4 : ℝ) ∈ Icc (‖(traj n (a, b) σ₀).1‖ ^ 2) (‖(traj n (a, b) σ₁).1‖ ^ 2) :=
    ⟨by linarith, s2⟩
  obtain ⟨Ts, hTs, hgT⟩ := intermediate_value_Icc (by rw [hσ₁]; linarith : σ₀ ≤ σ₁)
    hgc.continuousOn hmem
  have hgT' : ‖(traj n (a, b) Ts).1‖ ^ 2 = 9 / 4 := hgT
  have hTs0 : 0 < Ts := lt_of_lt_of_le hσ₀p hTs.1
  have hnT : ‖(traj n (a, b) Ts).1‖ = 3 / 2 := by
    have h0 := norm_nonneg (traj n (a, b) Ts).1
    nlinarith
  -- step 4: `q(Ts) ≥ μTs/4`
  obtain ⟨qT, hqT⟩ : ∃ qT : ℝ, qT = qq n a b Ts := ⟨_, rfl⟩
  have s4 : 𝒩.μ / 4 * Ts ≤ qT := by
    have hd : ∀ s, HasDerivAt
        (fun s => ‖(traj n (a, b) s).1‖ ^ 2 - 2 * qT * s + 𝒩.μ * (Ts * s - s ^ 2 / 2))
        (2 * qq n a b s - 2 * qT + 𝒩.μ * (Ts - s)) s := fun s => by
      have h1 := hz.dsq s
      have h2 : HasDerivAt (fun s : ℝ => 2 * qT * s) (2 * qT) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * qT)
      have h4a : HasDerivAt (fun s : ℝ => Ts * s) Ts s := by
        simpa using (hasDerivAt_id s).const_mul Ts
      have h4b : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
        have := (hasDerivAt_pow 2 s).div_const 2
        convert this using 1; simp
      have h3 : HasDerivAt (fun s : ℝ => 𝒩.μ * (Ts * s - s ^ 2 / 2)) (𝒩.μ * (Ts - s)) s :=
        (h4a.sub h4b).const_mul 𝒩.μ
      exact (h1.sub h2).add h3
    have ha : AntitoneOn
        (fun s => ‖(traj n (a, b) s).1‖ ^ 2 - 2 * qT * s + 𝒩.μ * (Ts * s - s ^ 2 / 2))
        (Icc 0 Ts) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 Ts)
        (fun s _ => (hd s).continuousAt.continuousWithinAt)
        (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [(hd s).deriv]
      rw [interior_Icc] at hs
      have h1 := qq_mono h hn hs.2.le
      rw [← hqT] at h1
      linarith
    have h1 := ha (left_mem_Icc.2 hTs0.le) (right_mem_Icc.2 hTs0.le) hTs0.le
    have h2 : ‖(traj n (a, b) Ts).1‖ ^ 2 - 2 * qT * Ts + 𝒩.μ * (Ts * Ts - Ts ^ 2 / 2) ≤
        ‖(traj n (a, b) 0).1‖ ^ 2 - 2 * qT * 0 + 𝒩.μ * (Ts * 0 - (0:ℝ) ^ 2 / 2) := h1
    rw [hg0, hgT'] at h2
    have h3 : 𝒩.μ / 4 * Ts * Ts ≤ qT * Ts := by nlinarith
    exact le_of_mul_le_mul_right h3 hTs0
  refine ⟨Ts, ?_, ?_, hnT, by rw [← hqT]; exact s4⟩
  · exact ((tauE_le hn).2.2.trans (le_of_eq hσ₀.symm)).trans hTs.1
  · have := hTs.2
    rw [hσ₁] at this; linarith

theorem cross_self (h : St a b) (hn : 𝒩.mem n) {Ts : ℝ} (hE : ExitT 𝒩 n a b Ts) :
    Cross 𝒩 n a b (traj n (a, b) Ts).1 (-(traj n (a, b) Ts).2) Ts (tauE 𝒩) (rhoE 𝒩) := by
  obtain ⟨hlo, hup, hnT, hqT⟩ := hE
  have hμ := 𝒩.μ_pos
  have hM := M0_ge hn
  have hτ := tauE_pos hn
  obtain ⟨hτ1, hτ2, -⟩ := tauE_le hn
  have h6 : 0 < 6 / 𝒩.μ := by positivity
  have hTb : Tb 𝒩 = 8 / 𝒩.μ + 64 := rfl
  have h86 : 6 / 𝒩.μ ≤ 8 / 𝒩.μ := by
    rw [div_le_div_iff_of_pos_right hμ]; norm_num
  refine ⟨hlo, by linarith, fun σ hσ => ?_, by rw [sub_self, norm_zero]; linarith, ?_⟩
  · have h1 := h.x_lip hn σ Ts
    have h2 := norm_sub_norm_le (traj n (a, b) Ts).1 (traj n (a, b) σ).1
    rw [norm_sub_rev] at h2
    have h3 := mul_le_mul_of_nonneg_left hσ (by linarith : (0:ℝ) ≤ 𝒩.M 0)
    linarith [𝒩.r₀_lt]
  · intro σ h0 hσ hσt
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := hc
    rw [← sub_eq_add_neg] at c2
    have hρ : rhoE 𝒩 * (𝒩.M 0 + 3 / 2) = 𝒩.μ / 2 * tauE 𝒩 := by
      unfold rhoE; field_simp
    have e : qq n a b σ - qq n a b Ts =
        ⟪(traj n (a, b) σ).1 - (traj n (a, b) Ts).1, (traj n (a, b) σ).2⟫ +
        ⟪(traj n (a, b) Ts).1, (traj n (a, b) σ).2 - (traj n (a, b) Ts).2⟫ := by
      rw [qq, qq, inner_sub_left, inner_sub_right]; ring
    have i1 := (abs_real_inner_le_norm ((traj n (a, b) σ).1 - (traj n (a, b) Ts).1)
      (traj n (a, b) σ).2)
    have i2 := (abs_real_inner_le_norm (traj n (a, b) Ts).1
      ((traj n (a, b) σ).2 - (traj n (a, b) Ts).2))
    rw [hnT] at i2
    rw [norm_sub_rev] at c1
    have i3 : ‖(traj n (a, b) σ).1 - (traj n (a, b) Ts).1‖ * ‖(traj n (a, b) σ).2‖ ≤
        rhoE 𝒩 * 𝒩.M 0 := mul_le_mul c1.le (h.p_bd hn σ).2 (norm_nonneg _) (rhoE_pos hn).le
    have i4 : |qq n a b σ - qq n a b Ts| < 𝒩.μ / 2 * tauE 𝒩 := by
      rw [e, ← hρ]
      refine lt_of_le_of_lt (abs_add_le _ _) ?_
      nlinarith
    have i5 : 𝒩.μ / 2 * tauE 𝒩 ≤ |qq n a b σ - qq n a b Ts| := by
      rcases le_abs.1 hσt with h1 | h1
      · have := qq_mono h hn (by linarith : Ts ≤ σ)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 𝒩.μ / 2)
        exact le_trans (by linarith) (le_abs_self _)
      · have := qq_mono h hn (by linarith : σ ≤ Ts)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 𝒩.μ / 2)
        exact le_trans (by linarith) (neg_le_abs _)
    linarith

theorem cross_near (h : St a b) (hn : 𝒩.mem n) {Ts : ℝ} (hE : ExitT 𝒩 n a b Ts) {η : ℝ}
    (hη1 : η ≤ rhoE 𝒩 / 2) (hη2 : η ≤ tauE 𝒩 / 2) (hη3 : η ≤ 1 / 8)
    (hcl : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ‖traj n' (a, b) σ - traj n (a, b) σ‖ ≤ η) :
    Cross 𝒩 n' a b (traj n (a, b) Ts).1 (-(traj n (a, b) Ts).2) Ts (tauE 𝒩) (rhoE 𝒩 / 2) := by
  obtain ⟨hlo, hhi, hfree, -, hout⟩ := cross_self h hn hE
  obtain ⟨-, -, hnT, -⟩ := hE
  have hM := M0_ge hn
  obtain ⟨hτ1, hτ2, -⟩ := tauE_le hn
  have hx : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ‖(traj n' (a, b) σ).1 - (traj n (a, b) σ).1‖ ≤ η :=
    fun σ h0 hσ => (norm_fst_le (traj n' (a, b) σ - traj n (a, b) σ)).trans (hcl σ h0 hσ)
  have hp : ∀ σ, 0 ≤ σ → σ ≤ Tb 𝒩 → ‖(traj n' (a, b) σ).2 - (traj n (a, b) σ).2‖ ≤ η :=
    fun σ h0 hσ => (norm_snd_le (traj n' (a, b) σ - traj n (a, b) σ)).trans (hcl σ h0 hσ)
  have hT0 : 0 ≤ Ts := by linarith [tauE_pos hn]
  refine ⟨hlo, hhi, fun σ hσ => ?_, ?_, ?_⟩
  · have hσ' := abs_le.1 hσ
    have h1 := hx σ (by linarith) (by linarith)
    have h2 := h.x_lip hn σ Ts
    have h3 := mul_le_mul_of_nonneg_left hσ (by linarith : (0:ℝ) ≤ 𝒩.M 0)
    have h4 := norm_sub_norm_le (traj n (a, b) Ts).1 (traj n (a, b) σ).1
    rw [norm_sub_rev] at h4
    have h5 := norm_sub_norm_le (traj n (a, b) σ).1 (traj n' (a, b) σ).1
    rw [norm_sub_rev] at h5
    linarith [𝒩.r₀_lt]
  · have := hx Ts hT0 (by linarith [tauE_pos hn])
    rw [norm_sub_rev] at this
    linarith
  · intro σ h0 hσ hσt
    have h1 := hx σ h0 hσ
    have h2 := hp σ h0 hσ
    rcases hout σ h0 hσ hσt with hr | hr
    · left
      have := norm_sub_le_norm_sub_add_norm_sub (traj n (a, b) Ts).1 (traj n' (a, b) σ).1
        (traj n (a, b) σ).1
      linarith
    · right
      have e : (traj n (a, b) σ).2 + -(traj n (a, b) Ts).2 =
          ((traj n' (a, b) σ).2 + -(traj n (a, b) Ts).2) -
            ((traj n' (a, b) σ).2 - (traj n (a, b) σ).2) := by abel
      rw [e] at hr
      have := norm_sub_le ((traj n' (a, b) σ).2 + -(traj n (a, b) Ts).2)
        ((traj n' (a, b) σ).2 - (traj n (a, b) σ).2)
      linarith

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.exit_exists
#print axioms PaperVerify.IM3.cross_self
#print axioms PaperVerify.IM3.cross_near
