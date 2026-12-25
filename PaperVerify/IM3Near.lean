import PaperVerify.IM3Thr2

/-!
# Closeness of the exit data and Proposition 4.4 (without lem:packet)

* `a0`, `s0`: move the incoming data in `𝒫` back along the straight line to `|x| = 3/2`; `ray_shift`: the two
  trajectories differ only by a time shift;
* `after_exit`: every point of the ray with `|x| > 1` and `x·p > 0` lies after the exit, and the exit data are
  determined by the straight line through this point;
* `line_exit`, `exit_stab`: the exit point of a straight line on the unit sphere is `1/2`-Hölder continuous in
  `(X,P)`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

noncomputable def cb (β : E3 × E3) : ℝ := Real.sqrt (1 - ‖β.2‖ ^ 2)

/-- The distance from `β.1` back along `−ω₋` to `|x| = 3/2` -/
noncomputable def s0 (β : E3 × E3) : ℝ := -cb β + Real.sqrt (cb β ^ 2 + 5 / 4)

noncomputable def a0 (β : E3 × E3) : E3 := β.1 - s0 β • wm β

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {β : E3 × E3}

lemma cb_pos (hβ : β ∈ Pset 𝒩.r₀) : 0 < cb β := by
  have h1 : ‖β.2‖ < 1 := hβ.2.2.trans_lt (by linarith [𝒩.r₀_lt])
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg β.2])

lemma inner_wm (hβ : β ∈ Pset 𝒩.r₀) : ⟪β.1, wm β⟫ = -cb β := by
  rw [wm, inner_sub_right, inner_smul_right, hβ.2.1, real_inner_self_eq_norm_sq, hβ.1, cb]; ring

lemma s0_sq (β : E3 × E3) : (s0 β + cb β) ^ 2 = cb β ^ 2 + 5 / 4 := by
  have : s0 β + cb β = Real.sqrt (cb β ^ 2 + 5 / 4) := by unfold s0; ring
  rw [this, Real.sq_sqrt (by positivity)]

lemma s0_pos (hβ : β ∈ Pset 𝒩.r₀) : 0 < s0 β := by
  have hc := cb_pos hβ
  have hs := s0_sq β
  by_contra h
  push Not at h
  have h1 : 0 ≤ s0 β + cb β := by unfold s0; have := Real.sqrt_nonneg (cb β ^ 2 + 5 / 4); linarith
  nlinarith

lemma a0_St (hβ : β ∈ Pset 𝒩.r₀) : St (a0 β) (wm β) ∧ ⟪a0 β, wm β⟫ ≤ -1 := by
  have hb := Pset_wm 𝒩.r₀_lt hβ
  have hq := inner_wm hβ
  have hs := s0_sq β
  have hc := cb_pos hβ
  have hs0 := s0_pos hβ
  have h1 : ‖a0 β‖ ^ 2 = 9 / 4 := by
    rw [a0, norm_sub_sq_real, real_inner_smul_right, norm_smul, hβ.1, hb, hq, Real.norm_eq_abs,
      mul_one, sq_abs]
    nlinarith
  refine ⟨⟨?_, hb⟩, ?_⟩
  · have := norm_nonneg (a0 β); nlinarith
  · rw [a0, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb, hq]
    have : 1 ≤ s0 β + cb β := by nlinarith
    nlinarith

lemma ray_shift (hn : 𝒩.mem n) (hβ : β ∈ Pset 𝒩.r₀) (σ : ℝ) :
    traj n (a0 β, wm β) σ = traj n (β.1, wm β) (σ - s0 β) := by
  have hr := 𝒩.r₀_lt
  have hb := Pset_wm hr hβ
  obtain ⟨hT, h0⟩ := traj_spec hn.nic (β.1, wm β)
  have he := traj_energy hn.nic hr hβ.1 hb
  have hs0 := s0_pos hβ
  have hc := cb_pos hβ
  have hout : ∀ σ ∈ Icc (-s0 β) 0, 𝒩.r₀ < ‖(traj n (β.1, wm β) σ).1‖ := by
    intro σ hσ
    have h2 := (hT.rev.conv hn.nic (fun s => by simpa using he (-s))
      (by linarith [hσ.2] : (0:ℝ) ≤ -σ)).2
    simp only [neg_zero, h0, neg_neg, inner_neg_right, hβ.1, inner_wm hβ] at h2
    have h3 : 0 ≤ 𝒩.μ * (-σ) ^ 2 / 2 := by have := 𝒩.μ_pos; positivity
    have h4 : 0 ≤ -σ * cb β := mul_nonneg (by linarith [hσ.2]) hc.le
    have h5 : 1 ≤ ‖(traj n (β.1, wm β) σ).1‖ ^ 2 := by nlinarith
    have := norm_nonneg (traj n (β.1, wm β) σ).1
    nlinarith
  obtain ⟨f1, f2⟩ := free_seg hn hout 0 ⟨by linarith, le_rfl⟩
  simp only [h0] at f1 f2
  have e3 : (0:ℝ) - -s0 β = s0 β := by ring
  rw [e3, ← f1] at f2
  have e : traj n (β.1, wm β) (-s0 β) = (a0 β, wm β) :=
    Prod.ext (eq_sub_of_add_eq f2.symm) f1.symm
  have h2 := traj_eq hn.nic (hT.shift (-s0 β))
  simp only [zero_add] at h2
  rw [e] at h2
  rw [h2, sub_eq_add_neg]

lemma after_exit (hn : 𝒩.mem n) (hβ : β ∈ Pset 𝒩.r₀) {ς : E3 × E3} (hς : IsExit n β ς) {σs : ℝ}
    (h1 : 1 < ‖(traj n (a0 β, wm β) σs).1‖) (hq : 0 < qq n (a0 β) (wm β) σs) :
    ∃ r : ℝ, ς.1 = (traj n (a0 β, wm β) σs).1 - r • (traj n (a0 β, wm β) σs).2 ∧
      ς.2 = (traj n (a0 β, wm β) σs).2 - ⟪ς.1, (traj n (a0 β, wm β) σs).2⟫ • ς.1 ∧
      ‖(traj n (a0 β, wm β) σs).2‖ = 1 ∧ ‖ς.1‖ = 1 ∧
      0 < ⟪ς.1, (traj n (a0 β, wm β) σs).2⟫ := by
  obtain ⟨hSt, -⟩ := a0_St hβ
  have hr := 𝒩.r₀_lt
  have hμ := 𝒩.μ_pos
  have hb := Pset_wm hr hβ
  obtain ⟨S, hS, e1, e2, rfl⟩ := hς
  have sh := ray_shift hn hβ
  have hqs0 : qq n (a0 β) (wm β) (s0 β) < 0 := by
    rw [qq, sh, sub_self, (traj_spec hn.nic (β.1, wm β)).2]; exact entry_q hr hβ
  have hσ0 : s0 β < σs := by
    by_contra hc
    push Not at hc
    have h3 := qq_mono hSt hn hc
    have h4 : 0 ≤ 𝒩.μ / 2 * (s0 β - σs) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hθS : S < σs - s0 β := by
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with h | h
    · have h3 := e2 (σs - s0 β) ⟨by linarith, h⟩
      rw [← sh] at h3; linarith
    · rw [sh, h, e1] at h1; linarith
  have eS : traj n (a0 β, wm β) (S + s0 β) = traj n (β.1, wm β) S := by
    rw [sh, add_sub_cancel_right]
  have hqx := exit_q hn.nic hμ hr hβ.1 hb hS e1
  have hqS : 0 < qq n (a0 β) (wm β) (S + s0 β) := by rw [qq, eS]; exact hqx
  have hz := (traj_spec hn.nic (a0 β, wm β)).1
  have hfree : ∀ σ ∈ Icc (S + s0 β) σs, 𝒩.r₀ < ‖(traj n (a0 β, wm β) σ).1‖ := by
    intro σ hσ
    have hm : MonotoneOn (fun s => ‖(traj n (a0 β, wm β) s).1‖ ^ 2) (Ici (S + s0 β)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun s _ => (hz.dsq s).continuousAt.continuousWithinAt)
        (fun s _ => (hz.dsq s).differentiableAt.differentiableWithinAt) fun s hs => ?_
      rw [(hz.dsq s).deriv]
      rw [interior_Ici] at hs
      have h3 := qq_mono hSt hn (mem_Ioi.1 hs).le
      have h4 : 0 ≤ 𝒩.μ / 2 * (s - (S + s0 β)) :=
        mul_nonneg (by positivity) (by linarith [mem_Ioi.1 hs])
      have h5 : 0 ≤ qq n (a0 β) (wm β) s := by linarith
      rw [qq] at h5; linarith
    have h5 : ‖(traj n (a0 β, wm β) (S + s0 β)).1‖ ^ 2 ≤ ‖(traj n (a0 β, wm β) σ).1‖ ^ 2 :=
      hm (mem_Ici.2 le_rfl) (mem_Ici.2 hσ.1) hσ.1
    rw [eS, e1] at h5
    have := norm_nonneg (traj n (a0 β, wm β) σ).1
    nlinarith
  obtain ⟨f1, f2⟩ := free_seg hn hfree σs ⟨by linarith, le_rfl⟩
  rw [eS] at f1 f2
  refine ⟨σs - (S + s0 β), ?_, ?_, ?_, e1, ?_⟩
  · show (traj n (β.1, wm β) S).1 = (traj n (a0 β, wm β) σs).1 -
      (σs - (S + s0 β)) • (traj n (a0 β, wm β) σs).2
    rw [f1, f2, add_sub_cancel_right]
  · show (traj n (β.1, wm β) S).2 - ⟪(traj n (β.1, wm β) S).1, (traj n (β.1, wm β) S).2⟫ •
        (traj n (β.1, wm β) S).1 = (traj n (a0 β, wm β) σs).2 -
        ⟪(traj n (β.1, wm β) S).1, (traj n (a0 β, wm β) σs).2⟫ • (traj n (β.1, wm β) S).1
    rw [f1]
  · rw [f1, traj_energy hn.nic hr hβ.1 hb S, hn.nic.one _ (by rw [e1]; exact hr.le)]
  · show 0 < ⟪(traj n (β.1, wm β) S).1, (traj n (a0 β, wm β) σs).2⟫
    rw [f1]; exact hqx

end

/-! ## Straight lines and the unit sphere -/

lemma line_exit {X P : E3} (hP : ‖P‖ = 1) {r : ℝ} (h1 : ‖X - r • P‖ = 1)
    (hq : 0 ≤ ⟪X - r • P, P⟫) :
    ⟪X, P⟫ ^ 2 - ‖X‖ ^ 2 + 1 = (⟪X, P⟫ - r) ^ 2 ∧ 0 ≤ ⟪X, P⟫ - r := by
  have e1 : ⟪X - r • P, P⟫ = ⟪X, P⟫ - r := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hP]; ring
  have e2 : ‖X - r • P‖ ^ 2 = ‖X‖ ^ 2 - 2 * r * ⟪X, P⟫ + r ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hP, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  rw [h1] at e2
  rw [e1] at hq
  exact ⟨by linear_combination e2, hq⟩

lemma sqrt_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  have key : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → Real.sqrt u ≤ Real.sqrt v + Real.sqrt |u - v| := by
    intro u v hu hv
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h1 := Real.sq_sqrt hv
    have h2 := Real.sq_sqrt (abs_nonneg (u - v))
    have h3 := le_abs_self (u - v)
    nlinarith [mul_nonneg (Real.sqrt_nonneg v) (Real.sqrt_nonneg |u - v|)]
  rw [abs_le]
  constructor
  · have := key hy hx
    rw [abs_sub_comm] at this; linarith
  · have := key hx hy
    linarith

lemma tang_stab {Z Z' P P' : E3} (hZ : ‖Z‖ = 1) (hZ' : ‖Z'‖ = 1) (hP : ‖P‖ = 1) (hP' : ‖P'‖ = 1)
    {d ρ : ℝ} (hd : ‖Z - Z'‖ ≤ d) (he : ‖P - P'‖ ≤ ρ) :
    ‖(P - ⟪Z, P⟫ • Z) - (P' - ⟪Z', P'⟫ • Z')‖ ≤ ρ + ((d + ρ) + d) := by
  have e : (P - ⟪Z, P⟫ • Z) - (P' - ⟪Z', P'⟫ • Z') =
      (P - P') - ((⟪Z, P⟫ - ⟪Z', P'⟫) • Z + ⟪Z', P'⟫ • (Z - Z')) := by
    rw [sub_smul, smul_sub]; abel
  have e2 : ⟪Z, P⟫ - ⟪Z', P'⟫ = ⟪Z - Z', P⟫ + ⟪Z', P - P'⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  have i1 : |⟪Z, P⟫ - ⟪Z', P'⟫| ≤ d + ρ := by
    rw [e2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have := abs_real_inner_le_norm (Z - Z') P
      rw [hP, mul_one] at this; linarith
    · have := abs_real_inner_le_norm Z' (P - P')
      rw [hZ', one_mul] at this; linarith
  have i2 : |⟪Z', P'⟫| ≤ 1 := by
    have := abs_real_inner_le_norm Z' P'
    rwa [hZ', hP', one_mul] at this
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add he ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_smul, hZ, mul_one, Real.norm_eq_abs]; exact i1
  · rw [norm_smul, Real.norm_eq_abs]
    calc |⟪Z', P'⟫| * ‖Z - Z'‖ ≤ 1 * d := mul_le_mul i2 hd (norm_nonneg _) zero_le_one
      _ = d := one_mul d

set_option maxHeartbeats 800000 in
lemma exit_stab {X X' P P' : E3} {r r' ρ : ℝ} (hP : ‖P‖ = 1) (hP' : ‖P'‖ = 1)
    (h1 : ‖X - r • P‖ = 1) (h1' : ‖X' - r' • P'‖ = 1) (hq : 0 ≤ ⟪X - r • P, P⟫)
    (hq' : 0 ≤ ⟪X' - r' • P', P'⟫) (hX : ‖X‖ ≤ 5 / 2) (hX' : ‖X'‖ ≤ 5 / 2)
    (hd : ‖X - X'‖ ≤ ρ) (he : ‖P - P'‖ ≤ ρ) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ‖(X - r • P) - (X' - r' • P')‖ ≤ 14 * Real.sqrt ρ ∧
    ‖(P - ⟪X - r • P, P⟫ • (X - r • P)) - (P' - ⟪X' - r' • P', P'⟫ • (X' - r' • P'))‖ ≤
      30 * Real.sqrt ρ := by
  have hs0 := Real.sqrt_nonneg ρ
  have hsρ : ρ ≤ Real.sqrt ρ := by
    have h2 := Real.mul_self_sqrt hρ
    have h3 : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.2 hρ1
    nlinarith
  obtain ⟨eD, hD⟩ := line_exit hP h1 hq
  obtain ⟨eD', hD'⟩ := line_exit hP' h1' hq'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ⟪X, P⟫ := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = ⟪X', P'⟫ := ⟨_, rfl⟩
  rw [← ht] at eD hD
  rw [← ht'] at eD' hD'
  have bt : |t| ≤ 5 / 2 := by
    have := abs_real_inner_le_norm X P
    rw [hP, mul_one] at this; rw [ht]; linarith
  have bt' : |t'| ≤ 5 / 2 := by
    have := abs_real_inner_le_norm X' P'
    rw [hP', mul_one] at this; rw [ht']; linarith
  have btt : |t - t'| ≤ 7 / 2 * ρ := by
    have e2 : t - t' = ⟪X - X', P⟫ + ⟪X', P - P'⟫ := by
      rw [ht, ht', inner_sub_left, inner_sub_right]; ring
    rw [e2]
    refine (abs_add_le _ _).trans ?_
    have i1 := abs_real_inner_le_norm (X - X') P
    rw [hP, mul_one] at i1
    have i2 := (abs_real_inner_le_norm X' (P - P')).trans
      (mul_le_mul hX' he (norm_nonneg _) (by norm_num))
    linarith
  have bn : |‖X‖ - ‖X'‖| ≤ ρ := (abs_norm_sub_norm_le X X').trans hd
  have hXn := norm_nonneg X
  have hXn' := norm_nonneg X'
  have bD : |(t ^ 2 - ‖X‖ ^ 2 + 1) - (t' ^ 2 - ‖X'‖ ^ 2 + 1)| ≤ 25 * ρ := by
    have e3 : (t ^ 2 - ‖X‖ ^ 2 + 1) - (t' ^ 2 - ‖X'‖ ^ 2 + 1) =
        (t - t') * (t + t') - (‖X‖ - ‖X'‖) * (‖X‖ + ‖X'‖) := by ring
    rw [e3]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have j1 : |t + t'| ≤ 5 := (abs_add_le _ _).trans (by linarith)
    have j2 : |‖X‖ + ‖X'‖| ≤ 5 := by rw [abs_of_nonneg (by linarith)]; linarith
    have j3 := mul_le_mul btt j1 (abs_nonneg _) (by positivity)
    have j4 := mul_le_mul bn j2 (abs_nonneg _) hρ
    linarith
  have hDn : 0 ≤ t ^ 2 - ‖X‖ ^ 2 + 1 := by rw [eD]; positivity
  have hDn' : 0 ≤ t' ^ 2 - ‖X'‖ ^ 2 + 1 := by rw [eD']; positivity
  have bs := sqrt_sub_le hDn hDn'
  rw [eD, eD', Real.sqrt_sq hD, Real.sqrt_sq hD', ← eD, ← eD'] at bs
  have b5 : Real.sqrt |(t ^ 2 - ‖X‖ ^ 2 + 1) - (t' ^ 2 - ‖X'‖ ^ 2 + 1)| ≤ 5 * Real.sqrt ρ := by
    refine (Real.sqrt_le_sqrt bD).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by norm_num), show (25:ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have br : |r - r'| ≤ 9 * Real.sqrt ρ := by
    have e4 : r - r' = (t - t') - ((t - r) - (t' - r')) := by ring
    rw [e4]
    refine (abs_sub _ _).trans ?_
    linarith
  have br' : |r'| ≤ 7 / 2 := by
    have e5 : r' • P' = X' - (X' - r' • P') := by abel
    have := norm_sub_le X' (X' - r' • P')
    rw [← e5, norm_smul, hP', mul_one, Real.norm_eq_abs, h1'] at this
    linarith
  have bZ : ‖(X - r • P) - (X' - r' • P')‖ ≤ 14 * Real.sqrt ρ := by
    have e6 : (X - r • P) - (X' - r' • P') = (X - X') - ((r - r') • P + r' • (P - P')) := by
      rw [sub_smul, smul_sub]; abel
    rw [e6]
    refine (norm_sub_le _ _).trans ?_
    have k1 : ‖(r - r') • P + r' • (P - P')‖ ≤ 9 * Real.sqrt ρ + 7 / 2 * ρ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, hP, mul_one, Real.norm_eq_abs]; exact br
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul br' he (norm_nonneg _) (by norm_num)
    linarith
  refine ⟨bZ, ?_⟩
  have := tang_stab h1 h1' hP hP' bZ he
  linarith

/-! ## Closeness of the exit data, prop:threshold -/

set_option maxHeartbeats 1000000 in
/-- **Closeness of the exit data** (without lem:packet) -/
theorem exit_close2 (𝒩 : CausticClass) : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → ∃ k₀ : ℝ, 1 ≤ k₀ ∧
    ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ → ∀ k : ℝ, k₀ ≤ k → ∀ G₁ G₂, IsScatGreen 𝒩.r₀ n₁ k G₁ →
    IsScatGreen 𝒩.r₀ n₂ k G₂ → ∀ δ, 0 ≤ δ → DataBound G₁ G₂ δ → k * δ ≤ ε →
    ∀ β ∈ Pset 𝒩.r₀, ∀ ς₁ ς₂, IsExit n₁ β ς₁ → IsExit n₂ β ς₂ → ‖ς₁ - ς₂‖ ^ 2 ≤ t := by
  obtain ⟨ε, hε, H⟩ := near_pass 𝒩
  refine ⟨ε, hε, fun t ht => ?_⟩
  by_cases hne : ∃ n, 𝒩.mem n
  swap
  · exact ⟨1, le_rfl, fun n₁ n₂ h₁ => (hne ⟨n₁, h₁⟩).elim⟩
  obtain ⟨n₀, hn₀⟩ := hne
  have hμ := 𝒩.μ_pos
  have hτ := tauE_pos hn₀
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = min (min (1 / 4) (𝒩.μ * tauE 𝒩 / 28)) (t / 900) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρd]; exact lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hρ1 : ρ ≤ 1 / 4 := by rw [hρd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ 𝒩.μ * tauE 𝒩 / 28 := by
    rw [hρd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ t / 900 := by rw [hρd]; exact min_le_right _ _
  obtain ⟨k₀, hk₀, Hk⟩ := H ρ hρ
  refine ⟨k₀, hk₀, ?_⟩
  intro n₁ n₂ h₁ h₂ k hk G₁ G₂ g₁ g₂ δ hδ0 hδ hkδ β hβ ς₁ ς₂ e₁ e₂
  obtain ⟨hSt, hab⟩ := a0_St hβ
  obtain ⟨Ts, hE⟩ := exit_exists hSt h₁ hab
  obtain ⟨σ, hσ0, hσT, c1, c2⟩ :=
    Hk n₁ n₂ h₁ h₂ k hk G₁ G₂ g₁ g₂ δ hδ0 hδ hkδ (a0 β) (wm β) hSt Ts hE
  obtain ⟨hlo, hup, hnT, hqT⟩ := hE
  have hTs : 0 < Ts := hτ.trans_le hlo
  have hq1 : 0 < qq n₁ (a0 β) (wm β) Ts := lt_of_lt_of_le (by positivity) hqT
  obtain ⟨r, a1, a2, a3, a4, a5⟩ := after_exit h₁ hβ e₁ (by rw [hnT]; norm_num) hq1
  have c2' : ‖(traj n₁ (a0 β, wm β) Ts).2 - (traj n₂ (a0 β, wm β) σ).2‖ < ρ := by
    rw [norm_sub_rev, sub_eq_add_neg]; exact c2
  have hX2 : 1 < ‖(traj n₂ (a0 β, wm β) σ).1‖ := by
    have := norm_sub_norm_le (traj n₁ (a0 β, wm β) Ts).1 (traj n₂ (a0 β, wm β) σ).1
    rw [hnT] at this; linarith
  have hX2' : ‖(traj n₂ (a0 β, wm β) σ).1‖ ≤ 5 / 2 := by
    have := norm_sub_norm_le (traj n₂ (a0 β, wm β) σ).1 (traj n₁ (a0 β, wm β) Ts).1
    rw [hnT, norm_sub_rev] at this; linarith
  have hq2 : 0 < qq n₂ (a0 β) (wm β) σ := by
    have e : qq n₁ (a0 β) (wm β) Ts - qq n₂ (a0 β) (wm β) σ =
        ⟪(traj n₁ (a0 β, wm β) Ts).1 - (traj n₂ (a0 β, wm β) σ).1, (traj n₁ (a0 β, wm β) Ts).2⟫ +
        ⟪(traj n₂ (a0 β, wm β) σ).1,
          (traj n₁ (a0 β, wm β) Ts).2 - (traj n₂ (a0 β, wm β) σ).2⟫ := by
      rw [qq, qq, inner_sub_left, inner_sub_right]; ring
    have i1 := abs_real_inner_le_norm
      ((traj n₁ (a0 β, wm β) Ts).1 - (traj n₂ (a0 β, wm β) σ).1) (traj n₁ (a0 β, wm β) Ts).2
    rw [a3, mul_one] at i1
    have i2 := (abs_real_inner_le_norm (traj n₂ (a0 β, wm β) σ).1
      ((traj n₁ (a0 β, wm β) Ts).2 - (traj n₂ (a0 β, wm β) σ).2)).trans
      (mul_le_mul hX2' c2'.le (norm_nonneg _) (by norm_num))
    have i3 := (le_abs_self _).trans i1
    have i4 := (le_abs_self _).trans i2
    have i5 : 𝒩.μ / 4 * tauE 𝒩 ≤ 𝒩.μ / 4 * Ts :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    have i6 : 0 < 𝒩.μ * tauE 𝒩 := by positivity
    linarith
  obtain ⟨r', b1, b2, b3, b4, b5⟩ := after_exit h₂ hβ e₂ hX2 hq2
  have st := exit_stab (r := r) (r' := r') a3 b3 (by rw [← a1]; exact a4) (by rw [← b1]; exact b4)
    (by rw [← a1]; exact a5.le) (by rw [← b1]; exact b5.le) (by rw [hnT]; norm_num) hX2' c1.le
    c2'.le hρ.le (by linarith)
  rw [← a1, ← b1, ← a2, ← b2] at st
  have hs0 := Real.sqrt_nonneg ρ
  have hnm : ‖ς₁ - ς₂‖ ≤ 30 * Real.sqrt ρ := by
    rw [Prod.norm_def]
    exact max_le (st.1.trans (by linarith)) st.2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hnm 2
  have h3 : (30 * Real.sqrt ρ) ^ 2 = 900 * ρ := by
    rw [mul_pow, Real.sq_sqrt hρ.le]; norm_num
  rw [h3] at h2
  linarith

/-- **Proposition 4.4 (prop:threshold)**: uses only the rigidity result of [SUV]; lem:packet is not assumed -/
theorem threshold2 (𝒩 : CausticClass) (hR : SUVRig 𝒩) :
    ∃ εc : ℝ, 0 < εc ∧ ∀ ε ≤ εc, Small 𝒩 ε := by
  obtain ⟨εc, hε, H⟩ := exit_close2 𝒩
  refine ⟨εc, hε, fun ε hεε => ?_⟩
  set A : ℝ → Set ℝ := fun k => {s | ∃ (n₁ n₂ : E3 → ℝ) (G₁ G₂ : E3 → E3 → ℂ) (δ : ℝ),
    𝒩.mem n₁ ∧ 𝒩.mem n₂ ∧ IsScatGreen 𝒩.r₀ n₁ k G₁ ∧ IsScatGreen 𝒩.r₀ n₂ k G₂ ∧ 0 ≤ δ ∧
    DataBound G₁ G₂ δ ∧ k * δ ≤ εc ∧ s = L2Omega (n₁ - n₂)} with hA
  have hbdd : ∀ k, BddAbove (A k) := fun k => by
    refine ⟨2 * 𝒩.M 0 * Real.sqrt (volume.real (ball (0 : E3) 1)), ?_⟩
    rintro _ ⟨n, m, G₁, G₂, δ, hn, hm, -, -, -, -, -, rfl⟩
    rw [nL_eq_L2Omega 𝒩.r₀_lt (diff_Sm hn hm)]
    exact nL_le_of_bound 𝒩.r₀_lt (diff_Sm hn hm) fun x => (𝒩.diff_bound 0 hn hm).abs_le x
  have hnn : ∀ k, 0 ≤ sSup (A k) := fun k => Real.sSup_nonneg (by
    rintro _ ⟨n, m, G₁, G₂, δ, -, -, -, -, -, -, -, rfl⟩; exact L2Omega_nonneg _)
  refine ⟨fun k => sSup (A k), 0, ?_, fun n₁ n₂ h₁ h₂ k hk G₁ G₂ g₁ g₂ δ hδ0 hδ hkδ => ?_⟩
  · rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun k => ha.trans_le (hnn k), fun a ha => ?_⟩
    obtain ⟨t, ht, Ht⟩ := rig_unif hR (ε := a / 2) (by positivity)
    obtain ⟨k₀, -, Hk⟩ := H t ht
    filter_upwards [eventually_ge_atTop k₀] with k hk
    refine lt_of_le_of_lt (Real.sSup_le ?_ (by positivity)) (half_lt_self ha)
    rintro _ ⟨n₁, n₂, G₁, G₂, δ, h₁, h₂, g₁, g₂, hδ0, hδ, hkδ, rfl⟩
    exact Ht n₁ n₂ h₁ h₂ fun β hβ ς ς' e1 e2 =>
      Hk n₁ n₂ h₁ h₂ k hk G₁ G₂ g₁ g₂ δ hδ0 hδ hkδ β hβ ς ς' e1 e2
  · exact le_csSup (hbdd k) ⟨n₁, n₂, G₁, G₂, δ, h₁, h₂, g₁, g₂, hδ0, hδ, hkδ.trans hεε, rfl⟩

end PaperVerify.IM3

#print axioms PaperVerify.IM3.exit_close2
#print axioms PaperVerify.IM3.threshold2
