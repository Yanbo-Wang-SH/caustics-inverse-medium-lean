import PaperVerify.IM3Lift2

/-!
# Appendix C, Step 2 (T2): the layer estimate from the local estimate of [UV] by compactness

* `UVAt 𝒩 n₀ q₀`, `UVLocal 𝒩`: the main theorem of [UV] and the two paragraphs after it on uniformity, written
  with sup norms in `ℝ³` (**published result, hypothesis**). Near `q₀` (`0 < |q₀| ≤ r₀`): if `u` is smooth and
  supported in `|x| ≤ ρ` (`ρ` close to `|q₀|`), and the derivatives up to order `s+3` of the phase-space data
  `Dph n u` on `{|x − q₀| < c₂, |x| < (1+r₀)/2, |v| = 1}` are `≤ A`, then the derivatives of `u` up to order `s` on
  `|x − q₀| < c₁` are `≤ C_s A`, uniformly on a `C^N` neighbourhood of `n₀`.
* `layer_of`: `UVAt` (for `rb ≤ |q₀| ≤ r₀`) implies `LayerEst 𝒩 n₀ rb`. The proof takes a finite cover and a common
  width `δ`, and uses `lift_bound` (T1) to replace the derivatives of the phase-space data by the derivatives of
  `Xt n u` on `S² × S²`.

The premise of `UVAt` involves the derivatives of `Dph n u`; `lift_bound` shows that `Dph n u` is smooth near these
points, so the premise is not vacuous.

`UVAt` includes three facts that are not in the original statement (all are arguments of Appendix C, Step 2, of the
paper; the first two are proved later in `IM3StripUV2`, and for the third see `IM3Seg`): the removal of the weight
`e^{−z/x}`; the Sobolev embedding (`H^{s+2} ⊂ C^s`, and on a domain of bounded volume a `C^{s+3}` bound gives an
`H^{s+3}` bound); and the fact that the part of a ray inside the ball is a single interval, so that the integral
over the full ray equals the integral over the local geodesic in the lens.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The local estimate of [UV] near `q₀` in sup norms (published result, hypothesis) -/
def UVAt (𝒩 : CausticClass) (n₀ : E3 → ℝ) (q₀ : E3) : Prop :=
  ∃ (c₁ c₂ ε : ℝ) (N : ℕ), 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε ∧ ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, 𝒩.mem n → CjBound N (n - n₀) ε → ∀ ρ : ℝ, |ρ - ‖q₀‖| < c₁ → ρ ≤ 𝒩.r₀ →
    ∀ u : E3 → ℝ, ContDiff ℝ ∞ u → (∀ x, ρ ≤ ‖x‖ → u x = 0) → ∀ A : ℝ,
    (∀ i ≤ s + 3, ∀ z : E6, ‖z.1 - q₀‖ < c₂ → ‖z.1‖ < rL 𝒩 → ‖z.2‖ = 1 →
      ‖iteratedFDeriv ℝ i (Dph n u) z‖ ≤ A) →
    ∀ i ≤ s, ∀ x, ‖x - q₀‖ < c₁ → ‖iteratedFDeriv ℝ i u x‖ ≤ C * A

/-- [UV]: the local estimate holds at every `0 < |q₀| ≤ r₀` for every `n₀ ∈ 𝒩^∞` (published result, hypothesis) -/
def UVLocal (𝒩 : CausticClass) : Prop :=
  ∀ n₀, 𝒩.mem n₀ → ∀ q₀ : E3, 0 < ‖q₀‖ → ‖q₀‖ ≤ 𝒩.r₀ → UVAt 𝒩 n₀ q₀

lemma fin_min {α : Type*} (t : Finset α) (f : α → ℝ) (hf : ∀ a ∈ t, 0 < f a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ t, δ ≤ f a := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun a ha => by simp at ha⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ, h⟩ := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    refine ⟨min δ (f a), lt_min hδ (hf a (Finset.mem_insert_self a s)), fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with hb' | hb'
    · rw [hb']; exact min_le_right _ _
    · exact (min_le_left _ _).trans (h b hb')

set_option maxHeartbeats 800000 in
/-- **T2**: the local estimate of [UV] gives the layer estimate by a finite cover -/
theorem layer_of (𝒩 : CausticClass) {n₀ : E3 → ℝ} {rb : ℝ} (hrb : 0 < rb)
    (H : ∀ q₀ : E3, rb ≤ ‖q₀‖ → ‖q₀‖ ≤ 𝒩.r₀ → UVAt 𝒩 n₀ q₀) : LayerEst 𝒩 n₀ rb := by
  unfold UVAt at H
  choose! c₁ c₂ ε N hc using H
  obtain ⟨Kc, hKc⟩ : ∃ Kc : Set E3, Kc = closedBall (0 : E3) 𝒩.r₀ ∩ {q | rb ≤ ‖q‖} := ⟨_, rfl⟩
  have hK : IsCompact Kc := by
    rw [hKc]
    exact (isCompact_closedBall (0 : E3) 𝒩.r₀).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hmem : ∀ q, q ∈ Kc ↔ rb ≤ ‖q‖ ∧ ‖q‖ ≤ 𝒩.r₀ := fun q => by
    rw [hKc, mem_inter_iff, mem_closedBall_zero_iff, mem_setOf_eq]; exact and_comm
  have hc1 : ∀ q ∈ Kc, 0 < c₁ q / 2 := fun q hq => by
    have := (hc q ((hmem q).1 hq).1 ((hmem q).1 hq).2).1
    linarith
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun q => ball q (c₁ q / 2))
    (fun q hq => ball_mem_nhds q (hc1 q hq))
  obtain ⟨δ₀, hδ₀, hδ⟩ := fin_min t (fun q => c₁ q / 2) (fun q hq => hc1 q (ht q hq))
  obtain ⟨ε₀, hε₀, hε⟩ := fin_min t ε
    (fun q hq => (hc q ((hmem q).1 (ht q hq)).1 ((hmem q).1 (ht q hq)).2).2.2.1)
  refine ⟨min δ₀ (rb / 2), ε₀, t.sup N, lt_min hδ₀ (by linarith), hε₀, fun s => ?_⟩
  choose! Cq hCq using fun q (hq : q ∈ t) =>
    (hc q ((hmem q).1 (ht q hq)).1 ((hmem q).1 (ht q hq)).2).2.2.2 s
  obtain ⟨CT, hCT0, HT⟩ := lift_bound 𝒩 (s + 3)
  have hS0 : 0 ≤ ∑ q ∈ t, Cq q := Finset.sum_nonneg fun q hq => (hCq q hq).1
  refine ⟨(∑ q ∈ t, Cq q) * CT, mul_nonneg hS0 hCT0, ?_⟩
  intro n hn hnn ρ hρ1 hρ2 u hu u0 A hA i hi x hx
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E3 (zero_le_one' ℝ)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _) (e₀, e₀) he₀ he₀)
  have hC0 : 0 ≤ (∑ q ∈ t, Cq q) * CT * A := mul_nonneg (mul_nonneg hS0 hCT0) hA0
  have hρ0 : 0 < ρ := lt_of_lt_of_le hrb hρ1
  by_cases hxρ : ρ ≤ ‖x‖
  · rw [iter_zero_of_ge hu hρ0 u0 i hxρ, norm_zero]; exact hC0
  push Not at hxρ
  have hδ1 : min δ₀ (rb / 2) ≤ δ₀ := min_le_left _ _
  have hδ2 : min δ₀ (rb / 2) ≤ rb / 2 := min_le_right _ _
  have hx0 : 0 < ‖x‖ := by linarith
  obtain ⟨y, hyd⟩ : ∃ y : E3, y = (ρ / ‖x‖) • x := ⟨_, rfl⟩
  have hyn : ‖y‖ = ρ := by
    rw [hyd, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ0 hx0)]
    field_simp
  have hxy : ‖x - y‖ = ρ - ‖x‖ := by
    have e : x - y = (-(ρ / ‖x‖ - 1)) • x := by
      rw [hyd, neg_smul, sub_smul, one_smul, neg_sub]
    have h1 : 0 < ρ / ‖x‖ - 1 := by
      rw [sub_pos, lt_div_iff₀ hx0]; linarith
    rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos h1]
    field_simp
  have hyK : y ∈ Kc := (hmem y).2 ⟨by rw [hyn]; exact hρ1, by rw [hyn]; exact hρ2⟩
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (hcov hyK)
  rw [mem_ball, dist_eq_norm] at hyq
  obtain ⟨hq1, hq2⟩ := (hmem q).1 (ht q hq)
  have hδq : δ₀ ≤ c₁ q / 2 := hδ q hq
  have hxq : ‖x - q‖ < c₁ q := by
    have h1 : ‖x - q‖ ≤ ‖x - y‖ + ‖y - q‖ := norm_sub_le_norm_sub_add_norm_sub x y q
    linarith
  have hρq : |ρ - ‖q‖| < c₁ q := by
    have h1 := abs_norm_sub_norm_le y q
    rw [hyn] at h1
    have h2 := (hc q hq1 hq2).1
    linarith
  have u0' : ∀ x, 𝒩.r₀ ≤ ‖x‖ → u x = 0 := fun x hx => u0 x (hρ2.trans hx)
  have hdat := (HT n hn u hu u0').2 A hA
  have hnn' : CjBound (N q) (n - n₀) (ε q) := fun j hj x =>
    (hnn j (hj.trans (Finset.le_sup hq)) x).trans (hε q hq)
  have hfin := (hCq q hq).2 n hn hnn' ρ hρq hρ2 u hu u0 (CT * A)
    (fun j hj z _ hz1 hz2 => hdat j hj z hz1 hz2) i hi x hxq
  refine hfin.trans ?_
  have h3 : Cq q ≤ ∑ q ∈ t, Cq q := Finset.single_le_sum (fun q hq => (hCq q hq).1) hq
  have h4 : 0 ≤ CT * A := mul_nonneg hCT0 hA0
  calc Cq q * (CT * A) ≤ (∑ q ∈ t, Cq q) * (CT * A) := mul_le_mul_of_nonneg_right h3 h4
    _ = (∑ q ∈ t, Cq q) * CT * A := by ring

end PaperVerify.IM3

#print axioms PaperVerify.IM3.layer_of
