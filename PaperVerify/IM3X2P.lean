import PaperVerify.IM3X2
import PaperVerify.IM3X1P

/-!
# (X2) for rays in `𝒫`

`X2_P`: `X2_St` carried over to `β ∈ 𝒫` by `a0_St` and `Xr_shift` (in the same way as `X1_P`).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

theorem X2_P (𝒩 : CausticClass) : ∃ C εs : ℝ, 0 < C ∧ 0 < εs ∧ ∀ n₁ n₂ ns, 𝒩.mem n₁ →
    𝒩.mem n₂ → 𝒩.mem ns → ∀ s : ℝ, 0 < s → (∀ x, ns x = n₁ x + s * (n₂ x - n₁ x)) →
    ∀ k : ℝ, 1 ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n₁ k Gs₁ →
    IsScatGreen 𝒩.r₀ n₂ k Gs₂ → ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ →
    ∀ A₀ : ℝ, (∀ x, |n₂ x - n₁ x| ≤ A₀) → ∀ B₁ B₂ : ℝ, CjBound 1 (ns - n₁) B₁ →
    CjBound 2 (ns - n₁) B₂ → B₁ ≤ B₂ → B₂ + (Real.sqrt k)⁻¹ + k * B₁ ≤ εs →
    ∀ β ∈ Pset 𝒩.r₀,
    s * |Xr n₁ (n₂ - n₁) β.1 (wm β)| ≤ C * (s * δ + s * k * A₀ ^ 2 + |s ^ 2 - s| * A₀ ^ 2 +
      k * B₁ ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + B₂)) := by
  obtain ⟨C, εs, hC, hε, H⟩ := X2_St 𝒩
  refine ⟨C, εs, hC, hε, ?_⟩
  intro n₁ n₂ ns h₁ h₂ hs s hs0 hns k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₀ hA B₁ B₂ c1 c2 hB hsm β hβ
  obtain ⟨hSt, hab⟩ := a0_St hβ
  have e1 : traj n₁ (a0 β, wm β) (s0 β) = (β.1, wm β) := by
    rw [ray_shift h₁ hβ, sub_self, (traj_spec h₁.nic _).2]
  have e2 := Xr_shift h₁.nic (n₂ - n₁) (a0 β) (wm β) (s0 β)
  rw [e1] at e2
  have e3 : Xr n₁ (n₂ - n₁) β.1 (wm β) = Xr n₁ (n₂ - n₁) (a0 β) (wm β) := e2
  rw [e3]
  exact H n₁ n₂ ns h₁ h₂ hs s hs0 hns k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₀ hA B₁ B₂ c1 c2 hB hsm
    (a0 β) (wm β) hSt hab

end PaperVerify.IM3

#print axioms PaperVerify.IM3.X2_P
