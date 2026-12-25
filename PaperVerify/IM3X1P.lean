import PaperVerify.IM3X1
import PaperVerify.IM3Near

/-!
# (X1) for rays in `𝒫`

`X1_P`: if `kδ + k^{−1/2} + A₂ ≤ ε_s`, then for `β ∈ 𝒫`
`|X_{n₁}(n₂−n₁)(β)| ≤ C(δ + k⁻¹(k^{−1/2} + A₂) + A₁²)`.

Difference from (eq:xray) of the paper (`XrayP`): there is an absolute error term `k^{−3/2}` (in the paper
`k^{−3/2}‖f‖_{C^{35}}`), and `A₂` (a `C²` bound of `f`) has to be small.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

theorem X1_P (𝒩 : CausticClass) : ∃ C εs : ℝ, 0 < C ∧ 0 < εs ∧ ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ k : ℝ, 1 ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n₁ k Gs₁ →
    IsScatGreen 𝒩.r₀ n₂ k Gs₂ → ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ → ∀ A₁ A₂ : ℝ,
    CjBound 1 (n₂ - n₁) A₁ → CjBound 2 (n₂ - n₁) A₂ → A₁ ≤ A₂ →
    k * δ + (Real.sqrt k)⁻¹ + A₂ ≤ εs → ∀ β ∈ Pset 𝒩.r₀,
    |Xr n₁ (n₂ - n₁) β.1 (wm β)| ≤ C * (δ + k⁻¹ * ((Real.sqrt k)⁻¹ + A₂) + A₁ ^ 2) := by
  obtain ⟨C, εs, hC, hε, H⟩ := X1_St 𝒩
  refine ⟨C, εs, hC, hε, ?_⟩
  intro n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₁ A₂ c1 c2 hA hs β hβ
  obtain ⟨hSt, hab⟩ := a0_St hβ
  have hb := Pset_wm 𝒩.r₀_lt hβ
  have hr0 := 𝒩.r₀_pos
  have hr1 := 𝒩.r₀_lt
  have hin : ⟪a0 β, wm β⟫ = -cb β - s0 β := by
    rw [a0, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb, inner_wm hβ]
    ring
  have hz : ‖β.2‖ ^ 2 ≤ ((1 + 𝒩.r₀) / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ.2.2 2
  have hcb : cb β ^ 2 = 1 - ‖β.2‖ ^ 2 := by
    rw [cb, Real.sq_sqrt]
    have : ((1 + 𝒩.r₀) / 2) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hq : 9 / 4 - ((1 + 𝒩.r₀) / 2) ^ 2 ≤ ⟪a0 β, wm β⟫ ^ 2 := by
    have e : ⟪a0 β, wm β⟫ ^ 2 = (s0 β + cb β) ^ 2 := by rw [hin]; ring
    rw [e, s0_sq, hcb]
    linarith
  have e1 : traj n₁ (a0 β, wm β) (s0 β) = (β.1, wm β) := by
    rw [ray_shift h₁ hβ, sub_self, (traj_spec h₁.nic _).2]
  have e2 := Xr_shift h₁.nic (n₂ - n₁) (a0 β) (wm β) (s0 β)
  rw [e1] at e2
  have e3 : Xr n₁ (n₂ - n₁) β.1 (wm β) = Xr n₁ (n₂ - n₁) (a0 β) (wm β) := e2
  rw [e3]
  exact H n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₁ A₂ c1 c2 hA hs (a0 β) (wm β) hSt hab hq

end PaperVerify.IM3

#print axioms PaperVerify.IM3.X1_P
