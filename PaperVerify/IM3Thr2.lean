import PaperVerify.IM3Main
import PaperVerify.IM3Low

/-!
# cor:stripunif and rigidity of the scattering relation

* `Strip`, `stripUnif_of` (Corollary 4.9);
* `exit_unique`, `exit_q`, `exit_time_le`, `exit_valid`, `entry_q`, `exit_tendsto`;
* `SUVRig` ([SUV], published result), `rig_unif`.

prop:threshold is proved in `IM3Near`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## cor:stripunif -/

/-- prop:strip (hypothesis): for every `n₀ ∈ 𝒩^∞` there is a locally uniform layer stripping estimate. The norms
are those of `StripUnif` -/
def Strip (𝒩 : CausticClass) : Prop := ∀ n₀, 𝒩.mem n₀ → ∃ (Ns N₀ : ℕ) (ε C : ℝ), 0 < ε ∧
  ∀ n, 𝒩.mem n → CjBound N₀ (n - n₀) ε → ∀ h : E3 → ℝ,
    ContDiff ℝ ∞ h → (∀ x, 𝒩.r₀ ≤ ‖x‖ → h x = 0) → ∀ A : ℝ,
    (∀ i ≤ Ns + 1, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 → ‖iteratedFDeriv ℝ i (Xt n h) q‖ ≤ A) →
    L2Omega h ≤ C * A

/-- **Corollary 4.9** -/
theorem stripUnif_of (𝒩 : CausticClass) (hS : Strip 𝒩) : ∃ Ns, StripUnif 𝒩 Ns := by
  by_contra hcon
  simp only [StripUnif] at hcon
  push Not at hcon
  choose n hn h hs h0 A hA hlt using fun j : ℕ => hcon j (j : ℝ)
  obtain ⟨m, φ, hm, hφ, hU⟩ := class_compact 𝒩 hn
  obtain ⟨Ns, N₀, ε, C, hε, H⟩ := hS m hm
  have h1 : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (N₀ + 1), ∀ x,
      dist (iteratedFDeriv ℝ i m x) (iteratedFDeriv ℝ i (n (φ j)) x) < ε :=
    (Filter.eventually_all_finset _).2 fun i _ => Metric.tendstoUniformly_iff.1 (hU i) ε hε
  obtain ⟨j, hj1, hj2, hj3⟩ := (h1.and ((hφ.tendsto_atTop.eventually_ge_atTop Ns).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hφ.tendsto_atTop |>.eventually_ge_atTop C))).exists
  have hb : CjBound N₀ (n (φ j) - m) ε := fun i hi x => by
    rw [iteratedFDeriv_sub_apply ((hn _).1.of_le (by exact_mod_cast le_top)).contDiffAt
      (hm.1.of_le (by exact_mod_cast le_top)).contDiffAt, ← dist_eq_norm, dist_comm]
    exact (hj1 i (Finset.mem_range.2 (by omega)) x).le
  have h2 := H _ (hn (φ j)) hb _ (hs (φ j)) (h0 (φ j)) (A (φ j)) fun i hi q => hA (φ j) i (by omega) q
  have hA0 : 0 ≤ A (φ j) := (norm_nonneg _).trans
    (hA (φ j) 0 (Nat.zero_le _) (EuclideanSpace.single 0 1, EuclideanSpace.single 0 1) (by simp) (by simp))
  have h3 := mul_le_mul_of_nonneg_right hj3 hA0
  have h4 := hlt (φ j)
  simp only [Function.comp] at h3
  linarith

/-! ## The scattering relation -/

section Exit

variable {r₀ μ M : ℝ} {n : E3 → ℝ}

lemma exit_unique {β ς ς' : E3 × E3} (h : IsExit n β ς) (h' : IsExit n β ς') : ς = ς' := by
  obtain ⟨S, hS, h1, h2, rfl⟩ := h
  obtain ⟨S', hS', h1', h2', rfl⟩ := h'
  have : S = S' := by
    rcases lt_trichotomy S S' with h | h | h
    · have := h2' S ⟨hS, h⟩; linarith
    · exact h
    · have := h2 S' ⟨hS', h⟩; linarith
  rw [this]

/-- `x·p > 0` at the exit -/
lemma exit_q (hn : Nic r₀ μ M n) (hμ : 0 < μ) (hr : r₀ < 1) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {S : ℝ} (hS : 0 < S) (h1 : ‖(traj n (a, b) S).1‖ = 1) :
    0 < ⟪(traj n (a, b) S).1, (traj n (a, b) S).2⟫ := by
  obtain ⟨hT, h0⟩ := traj_spec hn (a, b)
  have he := traj_energy hn hr ha hb
  have h2 := ((hT.shift S).rev.conv hn (fun σ => by simpa using he _) hS.le).2
  simp only [neg_zero, zero_add, neg_add_cancel, h0, ha, h1, inner_neg_right] at h2
  have h3 : 0 < μ * S ^ 2 := by positivity
  nlinarith

lemma exit_time_le (hn : Nic r₀ μ M n) (hμ : 0 < μ) (hr : r₀ < 1) {a b : E3} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) {S : ℝ} (h2 : ∀ σ ∈ Ioo 0 S, ‖(traj n (a, b) σ).1‖ < 1) : S ≤ 4 / μ := by
  by_contra hc
  push Not at hc
  have hS0 : 0 < 4 / μ := by positivity
  have h3 := h2 (4 / μ) ⟨hS0, hc⟩
  have h4 := escape hn hμ hr ha hb (σ := 4 / μ) (by rw [abs_of_pos hS0])
  linarith

/-- The exit data satisfy `|y₁| = 1`, `ζ₁ ⊥ y₁`, `|ζ₁| ≤ 1` -/
lemma exit_valid (hn : Nic r₀ μ M n) (hr : r₀ < 1) {β ς : E3 × E3} (hβ : β ∈ Pset r₀)
    (h : IsExit n β ς) : ‖ς.1‖ = 1 ∧ ⟪ς.1, ς.2⟫ = 0 ∧ ‖ς.2‖ ≤ 1 := by
  obtain ⟨S, hS, h1, h2, rfl⟩ := h
  have he := traj_energy hn hr hβ.1 (Pset_wm hr hβ) S
  rw [hn.one _ (by rw [h1]; exact hr.le)] at he
  set x := (traj n (β.1, wm β) S).1
  set p := (traj n (β.1, wm β) S).2
  refine ⟨h1, ?_, ?_⟩
  · show ⟪x, p - ⟪x, p⟫ • x⟫ = 0
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, h1]; ring
  · show ‖p - ⟪x, p⟫ • x‖ ≤ 1
    have h3 : ‖p - ⟪x, p⟫ • x‖ ^ 2 = 1 - ⟪x, p⟫ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, h1, he, real_inner_comm, Real.norm_eq_abs,
        mul_one, sq_abs]
      ring
    nlinarith [norm_nonneg (p - ⟪x, p⟫ • x), sq_nonneg ⟪x, p⟫]

/-- `x·p < 0` at the entrance -/
lemma entry_q (hr : r₀ < 1) {β : E3 × E3} (hβ : β ∈ Pset r₀) : ⟪β.1, wm β⟫ < 0 := by
  rw [wm, inner_sub_right, inner_smul_right, hβ.2.1, real_inner_self_eq_norm_sq, hβ.1]
  have h1 : ‖β.2‖ < 1 := hβ.2.2.trans_lt (by linarith)
  have : 0 < Real.sqrt (1 - ‖β.2‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg β.2])
  linarith

/-- **`Σ_n(β)` is continuous in the medium** -/
theorem exit_tendsto (hμ : 0 < μ) (hr : r₀ < 1) {n : ℕ → E3 → ℝ} {m : E3 → ℝ}
    (hn : ∀ j, Nic r₀ μ M (n j)) (hm : Nic r₀ μ M m)
    (hF : TendstoUniformly (fun j => GF (n j)) (GF m) atTop) {β : E3 × E3} (hβ : β ∈ Pset r₀)
    {ς : ℕ → E3 × E3} {ς' : E3 × E3} (h : ∀ j, IsExit (n j) β (ς j)) (h' : IsExit m β ς') :
    Tendsto ς atTop (𝓝 ς') := by
  have hb := Pset_wm hr hβ
  have hS0 : 0 < 4 / μ := by positivity
  obtain ⟨S', hS', e1, e2, rfl⟩ := h'
  choose S hS f1 f2 f3 using h
  have hSle : ∀ j, S j ≤ 4 / μ := fun j => exit_time_le (hn j) hμ hr hβ.1 hb (f2 j)
  obtain ⟨C, hC, hcl⟩ := traj_close hm (4 / μ)
  obtain ⟨hT, h0⟩ := traj_spec hm (β.1, wm β)
  -- along any subsequence for which `S` converges
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨τ, hτ, ms, hms, hlim⟩ := isCompact_Icc.tendsto_subseq (x := fun j => S (ns j))
    fun j => (⟨(hS _).le, hSle _⟩ : S (ns j) ∈ Icc 0 (4 / μ))
  refine ⟨ms, ?_⟩
  have hnm : Tendsto (fun j => ns (ms j)) atTop atTop := hns.comp hms.tendsto_atTop
  have hz : Tendsto (fun j => traj (n (ns (ms j))) (β.1, wm β) (S (ns (ms j)))) atTop
      (𝓝 (traj m (β.1, wm β) τ)) := by
    have t1 : Tendsto (fun j => traj m (β.1, wm β) (S (ns (ms j)))) atTop (𝓝 (traj m (β.1, wm β) τ)) :=
      (hT.cont.tendsto τ).comp hlim
    refine t1.congr_dist ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hnm.eventually (Metric.tendstoUniformly_iff.1 hF (ε / (2 * C)) (by positivity))]
      with j hj
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    refine (hcl (n (ns (ms j))) (ε / (2 * C)) (by positivity) (fun x => ?_) _ _ hT
      (traj_spec (hn _) _).1 (by rw [h0, (traj_spec (hn _) _).2]) _
      (by rw [abs_of_pos (hS _)]; exact hSle _)).trans_lt ?_
    · rw [← dist_eq_norm, dist_comm]; exact (hj x).le
    · have : C * (ε / (2 * C)) = ε / 2 := by field_simp
      rw [this]; linarith
  have z1 := (continuous_fst.tendsto _).comp hz
  have z2 := (continuous_snd.tendsto _).comp hz
  have zq := z1.inner (𝕜 := ℝ) z2
  have g1 : ‖(traj m (β.1, wm β) τ).1‖ = 1 := by
    refine tendsto_nhds_unique z1.norm ?_
    simp only [Function.comp, f1]; exact tendsto_const_nhds
  have g2 : 0 ≤ ⟪(traj m (β.1, wm β) τ).1, (traj m (β.1, wm β) τ).2⟫ :=
    ge_of_tendsto' zq fun j => (exit_q (hn _) hμ hr hβ.1 hb (hS _) (f1 _)).le
  -- `τ = S'`
  have hτS : τ = S' := by
    have hτ0 : τ ≠ 0 := fun hz0 => by
      rw [hz0, h0] at g2; exact absurd (entry_q hr hβ) (not_lt.2 g2)
    rcases lt_trichotomy τ S' with h | h | h
    · have := e2 τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ0), h⟩; linarith
    · exact h
    · exfalso
      have he := traj_energy hm hr hβ.1 hb
      have h3 := ((hT.shift S').conv hm (fun σ => he _) (σ := τ - S') (by linarith)).2
      simp only [zero_add, sub_add_cancel, e1, g1] at h3
      have h4 := exit_q hm hμ hr hβ.1 hb hS' e1
      have h5 : 0 < τ - S' := by linarith
      have h6 : 0 < (τ - S') * ⟪(traj m (β.1, wm β) S').1, (traj m (β.1, wm β) S').2⟫ := mul_pos h5 h4
      have h7 : 0 ≤ μ * (τ - S') ^ 2 := by positivity
      nlinarith
  rw [hτS] at z1 z2 zq
  have fin := z1.prodMk_nhds (z2.sub (zq.smul z1))
  refine fin.congr fun j => ?_
  simp only [Function.comp, f3]

end Exit

/-! ## prop:threshold -/

/-- [SUV], Theorem 1.4 and Corollary 6.1 (published result): media with the same scattering relation are equal. The
relation is required for all incoming directions `|ζ₀| < 1` -/
def SUVRig (𝒩 : CausticClass) : Prop := ∀ n m, 𝒩.mem n → 𝒩.mem m →
  (∀ β : E3 × E3, ‖β.1‖ = 1 → ⟪β.1, β.2⟫ = 0 → ‖β.2‖ < 1 → ∀ ς, IsExit n β ς ↔ IsExit m β ς) → n = m


/-- Incoming directions that do not enter `B_{r₀}`: the scattering relation does not depend on the medium -/
lemma exit_line_free {𝒩 : CausticClass} {n m : E3 → ℝ} (hn : 𝒩.mem n) (hm : 𝒩.mem m) {β : E3 × E3}
    (h1 : ‖β.1‖ = 1) (h2 : ⟪β.1, β.2⟫ = 0) (h3 : ‖β.2‖ < 1) (h4 : 𝒩.r₀ < ‖β.2‖) :
    traj n (β.1, wm β) = traj m (β.1, wm β) := by
  have hb := wm_norm h1 h2 h3.le
  have hs0 : 0 ≤ 1 - ‖β.2‖ ^ 2 := by nlinarith [norm_nonneg β.2]
  have hq : ⟪β.1, wm β⟫ = -Real.sqrt (1 - ‖β.2‖ ^ 2) := by
    rw [wm, inner_sub_right, inner_smul_right, h2, real_inner_self_eq_norm_sq, h1]; ring
  have hl : ∀ σ : ℝ, 𝒩.r₀ < ‖β.1 + σ • wm β‖ := fun σ => by
    have e : ‖β.1 + σ • wm β‖ ^ 2 = ‖β.2‖ ^ 2 + (σ - Real.sqrt (1 - ‖β.2‖ ^ 2)) ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, h1, hb, hq, Real.norm_eq_abs, mul_one, sq_abs,
        sub_sq, Real.sq_sqrt hs0]
      ring
    have : ‖β.2‖ ^ 2 ≤ ‖β.1 + σ • wm β‖ ^ 2 := by
      rw [e]; nlinarith [sq_nonneg (σ - Real.sqrt (1 - ‖β.2‖ ^ 2))]
    exact h4.trans_le (abs_le_of_sq_le_sq' this (norm_nonneg _)).2
  have e1 := traj_eq hn.nic (line_traj hn.nic hl)
  have e2 := traj_eq hm.nic (line_traj hm.nic hl)
  simp only [zero_smul, add_zero] at e1 e2
  rw [e1, e2]

/-- Step 2: if the scattering relations are uniformly close, the media are close -/
lemma rig_unif {𝒩 : CausticClass} (hR : SUVRig 𝒩) {ε : ℝ} (hε : 0 < ε) : ∃ t : ℝ, 0 < t ∧
    ∀ n m, 𝒩.mem n → 𝒩.mem m → (∀ β ∈ Pset 𝒩.r₀, ∀ ς ς', IsExit n β ς → IsExit m β ς' →
      ‖ς - ς'‖ ^ 2 ≤ t) → L2Omega (n - m) ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hμ := 𝒩.μ_pos
  choose n m hn hm hd hlt using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨n', φ₁, hn', hφ₁, hU₁⟩ := class_compact 𝒩 hn
  obtain ⟨m', φ₂, hm', hφ₂, hU₂⟩ := class_compact 𝒩 fun j => hm (φ₁ j)
  set φ := φ₁ ∘ φ₂ with hφ
  have hφm : StrictMono φ := hφ₁.comp hφ₂
  have hU₁' : ∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (n (φ j))) (iteratedFDeriv ℝ l n')
      atTop := fun l u hu => hφ₂.tendsto_atTop.eventually (hU₁ l u hu)
  have T₁ := GF_tendsto (fun j => hn (φ j)) hn' hU₁'
  have T₂ := GF_tendsto (fun j => hm (φ j)) hm' hU₂
  have hP : ∀ β ∈ Pset 𝒩.r₀, ∀ ς, IsExit n' β ς ↔ IsExit m' β ς := by
    intro β hβ
    choose a ha using fun j => (exists_exit (hn (φ j)).nic hμ 𝒩.r₀_pos.le 𝒩.r₀_lt hβ)
    choose b hb using fun j => (exists_exit (hm (φ j)).nic hμ 𝒩.r₀_pos.le 𝒩.r₀_lt hβ)
    obtain ⟨A, hA, -⟩ := exists_exit hn'.nic hμ 𝒩.r₀_pos.le 𝒩.r₀_lt hβ
    obtain ⟨B, hB, -⟩ := exists_exit hm'.nic hμ 𝒩.r₀_pos.le 𝒩.r₀_lt hβ
    have lA := exit_tendsto hμ 𝒩.r₀_lt (fun j => (hn (φ j)).nic) hn'.nic T₁ hβ (fun j => (ha j).1) hA
    have lB := exit_tendsto hμ 𝒩.r₀_lt (fun j => (hm (φ j)).nic) hm'.nic T₂ hβ (fun j => (hb j).1) hB
    have l1 : Tendsto (fun j => ‖a j - b j‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _)
        (fun j => hd (φ j) β hβ (a j) (b j) (ha j).1 (hb j).1) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφm.tendsto_atTop
    have l2 := tendsto_nhds_unique ((lA.sub lB).norm.pow 2) l1
    have l3 : A = B := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 l2))
    intro ς
    constructor
    · intro h; rw [exit_unique h hA, l3]; exact hB
    · intro h; rw [exit_unique h hB, ← l3]; exact hA
  have hnm : n' = m' := hR n' m' hn' hm' fun β h1 h2 h3 ς => by
    by_cases h4 : ‖β.2‖ ≤ (1 + 𝒩.r₀) / 2
    · exact hP β ⟨h1, h2, h4⟩ ς
    · have := exit_line_free hn' hm' h1 h2 h3 (by push Not at h4; linarith [𝒩.r₀_lt])
      rw [IsExit, IsExit, this]
  subst hnm
  set V := Real.sqrt (volume.real (ball (0 : E3) 1)) with hV
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  set η := ε / (2 * (V + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨j, h1, h2⟩ := ((Metric.tendstoUniformly_iff.1 (hU₁' 0) η hη0).and
    (Metric.tendstoUniformly_iff.1 (hU₂ 0) η hη0)).exists
  have e0 : ∀ {f g : E3 → ℝ} {x : E3}, dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 g x) < η →
      |f x - g x| ≤ η := fun {f g x} h => by
    rw [dist_eq_norm] at h
    have h3 := (iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x).le_opNorm 0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h3
    simpa using h3.trans h.le
  have hb : ∀ x, |(n (φ j) - m (φ j)) x| ≤ 2 * η := fun x => by
    have q1 := e0 (h1 x)
    have q2 := e0 (h2 x)
    rw [abs_sub_comm] at q1
    have := abs_sub_le (n (φ j) x) (n' x) (m (φ j) x)
    show |n (φ j) x - m (φ j) x| ≤ _
    have q2' : |n' x - m (φ j) x| ≤ η := q2
    linarith
  have hs := diff_Sm (hn (φ j)) (hm (φ j))
  have h5 := nL_le_of_bound 𝒩.r₀_lt hs hb
  rw [← nL_eq_L2Omega 𝒩.r₀_lt hs] at h5
  have h6 : 2 * η * V ≤ ε := by
    have : 2 * η * (V + 1) = ε := by rw [hη]; field_simp
    nlinarith
  linarith [hlt (φ j)]

end PaperVerify.IM3

#print axioms PaperVerify.IM3.stripUnif_of
#print axioms PaperVerify.IM3.rig_unif
