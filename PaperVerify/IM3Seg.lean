import PaperVerify.IM3Lift1

/-!
# Appendix C: the part of a ray inside a ball is a single interval, and full-ray data equal local data

This is used in Appendix C of the paper, Step 2 ("By the support condition the portions of the full ray beyond
the two endpoints do not contribute") and Step 4 ("the ray meets the support only on its segment in the ball").
Along a ray `|x|²` is strictly convex (by (NT)), so the part of the ray inside any ball `{|x| < ρ}` is a single
interval; if `u` vanishes for `|x| ≥ ρ`, the integral `Dph n u z` along the full ray equals the integral over this
part, which is the local geodesic segment through `z`.

* `norm_mono_out`, `norm_mono_in`: `|x|` is nondecreasing after a time with `x·p ≥ 0` and nonincreasing before a
  time with `x·p ≤ 0`;
* `seg_ordConnected`: `{σ : |x(σ)| < ρ}` is an interval;
* `Dph_local`: `Dph n u z = ∫_{|x(σ)| < ρ} u ds`, where the domain of integration is an interval.

These two facts are not built into the formulations of `UVAt` and `SUCenter`, which use the full-ray data `Dph`
directly. They show that the full-ray data and the local data used in [UV] and [SU04] are the same function.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

variable {𝒩 : CausticClass} {n : E3 → ℝ}

/-- `|x|` is nondecreasing after a time with `x·p ≥ 0` -/
lemma norm_mono_out (hn : 𝒩.mem n) {z : ℝ → E3 × E3} (hz : IsTraj n z)
    (he : ∀ σ, ‖(z σ).2‖ = n (z σ).1) {c b : ℝ} (hcb : c ≤ b)
    (hq : 0 ≤ ⟪(z c).1, (z c).2⟫) : ‖(z c).1‖ ≤ ‖(z b).1‖ := by
  have h1 := ((hz.shift c).conv hn.nic (fun σ => he _) (σ := b - c) (by linarith)).2
  simp only [zero_add, sub_add_cancel] at h1
  have h2 : 0 ≤ 2 * (b - c) * ⟪(z c).1, (z c).2⟫ :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hq
  have h3 : 0 ≤ 𝒩.μ * (b - c) ^ 2 / 2 := by have := 𝒩.μ_pos; positivity
  have h4 : ‖(z c).1‖ ^ 2 ≤ ‖(z b).1‖ ^ 2 := by linarith
  exact (abs_le_of_sq_le_sq' h4 (norm_nonneg _)).2

/-- `|x|` is nonincreasing before a time with `x·p ≤ 0` -/
lemma norm_mono_in (hn : 𝒩.mem n) {z : ℝ → E3 × E3} (hz : IsTraj n z)
    (he : ∀ σ, ‖(z σ).2‖ = n (z σ).1) {a c : ℝ} (hac : a ≤ c)
    (hq : ⟪(z c).1, (z c).2⟫ ≤ 0) : ‖(z c).1‖ ≤ ‖(z a).1‖ := by
  have hzr := (hz.shift c).rev
  have h := norm_mono_out hn hzr (fun σ => by simp only [norm_neg]; exact he _) (c := 0)
    (b := c - a) (by linarith) (by simp only [neg_zero, zero_add, inner_neg_right]; linarith)
  simp only [neg_zero, zero_add, neg_sub, sub_add_cancel] at h
  exact h

/-- **The part of a ray inside a ball is a single interval** -/
theorem seg_ordConnected (hn : 𝒩.mem n) {z : ℝ → E3 × E3} (hz : IsTraj n z)
    (he : ∀ σ, ‖(z σ).2‖ = n (z σ).1) (ρ : ℝ) : {σ : ℝ | ‖(z σ).1‖ < ρ}.OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  rw [mem_setOf_eq] at ha hb ⊢
  by_cases hq : 0 ≤ ⟪(z c).1, (z c).2⟫
  · exact (norm_mono_out hn hz he hc.2 hq).trans_lt hb
  · push Not at hq
    exact (norm_mono_in hn hz he hc.1 hq.le).trans_lt ha

/-- **Full-ray data equal the integral over the part inside the ball** (for `u` vanishing for `|x| ≥ ρ`) -/
theorem Dph_local (hn : 𝒩.mem n) {u : E3 → ℝ} {ρ : ℝ} (u0 : ∀ x, ρ ≤ ‖x‖ → u x = 0) (z : E6)
    (hv : z.2 ≠ 0) :
    {σ : ℝ | ‖(traj n (z.1, n z.1 • (‖z.2‖⁻¹ • z.2)) σ).1‖ < ρ}.OrdConnected ∧
    Dph n u z = ∫ σ in {σ : ℝ | ‖(traj n (z.1, n z.1 • (‖z.2‖⁻¹ • z.2)) σ).1‖ < ρ},
      u (traj n (z.1, n z.1 • (‖z.2‖⁻¹ • z.2)) σ).1 *
        ‖(traj n (z.1, n z.1 • (‖z.2‖⁻¹ • z.2)) σ).2‖ := by
  obtain ⟨hT, h0⟩ := traj_spec hn.nic (z.1, n z.1 • (‖z.2‖⁻¹ • z.2))
  have hp : ‖n z.1 • (‖z.2‖⁻¹ • z.2)‖ = n z.1 := by
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv),
      mul_one, Real.norm_eq_abs, abs_of_pos (hn.nic.pos _)]
  have he : ∀ σ, ‖(traj n (z.1, n z.1 • (‖z.2‖⁻¹ • z.2)) σ).2‖ =
      n (traj n (z.1, n z.1 • (‖z.2‖⁻¹ • z.2)) σ).1 :=
    hT.energy hn.nic (s := 0) (by rw [h0]; exact hp)
  refine ⟨seg_ordConnected hn hT he ρ, ?_⟩
  rw [Dph, Xr]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun σ hσ => ?_).symm
  rw [mem_setOf_eq, not_lt] at hσ
  rw [u0 _ hσ, zero_mul]

end PaperVerify.IM3

#print axioms PaperVerify.IM3.seg_ordConnected
#print axioms PaperVerify.IM3.Dph_local
