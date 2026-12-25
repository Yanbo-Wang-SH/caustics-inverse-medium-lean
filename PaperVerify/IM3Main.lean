import PaperVerify.IM3CmainA
import PaperVerify.IM3Lin
import PaperVerify.IM3FarLem

/-!
# Assembly of Theorems 2.2 and 5.1 (first version, conditional)

`cmain_of`: derives `ThmCmain 𝒩` from the hypotheses below (the same `ε₁` for (a) and (b)); `far_of`: with
lem:far, which is proved, derives `ThmFar 𝒩`.

Statements of the paper (hypotheses here; later versions remove them step by step, and the last version is
`IM3Main10`): `Small` (prop:threshold), `XrayP` (lem:phase), `ExactA`, `ExactB` (lem:exact), `StripUnif`
(cor:stripunif).
Published result (hypothesis): `UVInj` (consequence of the main theorem of [UV]).
-/

namespace PaperVerify.IM3

variable (𝒩 : CausticClass)

/-- The pointwise form of (eq:xray) implies the form with `sup_𝒫` -/
lemma xray_sup {ε₁ : ℝ} (h : XrayP 𝒩 ε₁) :
    Xray 𝒩 (fun n₁ n₂ => XP 𝒩.r₀ n₁ (n₁ - n₂)) ε₁ := by
  obtain ⟨C, k₀, H⟩ := h
  refine ⟨|C|, max k₀ 1, fun n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ hkδ A₁ A₂ A₃₅ c₁ c₂ c₃ => ?_⟩
  have hk0 : 0 < k := by linarith [(le_max_right k₀ 1).trans hk]
  have a2 : 0 ≤ A₂ := (norm_nonneg _).trans (c₂ 0 (Nat.zero_le _) 0)
  have a3 : 0 ≤ A₃₅ := (norm_nonneg _).trans (c₃ 0 (Nat.zero_le _) 0)
  have hQ : 0 ≤ δ + k⁻¹ * A₂ + k ^ (-(3 / 2) : ℝ) * A₃₅ + A₁ ^ 2 := by positivity
  refine Real.iSup_le (fun β => ?_) (mul_nonneg (abs_nonneg _) hQ)
  exact (H n₁ n₂ h₁ h₂ k ((le_max_left _ _).trans hk) Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ hkδ A₁ A₂ A₃₅ c₁ c₂ c₃
    β.1 β.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hQ)

/-- **Theorem 2.2, conditional version** -/
theorem cmain_of {ε₁ : ℝ} (hε : 0 < ε₁) {Ns : ℕ} (hS : Small 𝒩 ε₁) (hX : XrayP 𝒩 ε₁)
    (hA : ExactA 𝒩) (hB : ExactB 𝒩) (hU : UVInj 𝒩) (hL : StripUnif 𝒩 Ns) : ThmCmain 𝒩 :=
  ⟨ε₁, hε, cmainA_of 𝒩 hS hX hA hB hU,
    cmainB_of 𝒩 (fun _ _ => XP_nonneg _ _ _) hS (xray_sup 𝒩 hX) (lin_of 𝒩 hL) (interp 𝒩)⟩

/-- **Theorem 5.1, conditional version** -/
theorem far_of {ε₁ : ℝ} (hε : 0 < ε₁) {Ns : ℕ} (hS : Small 𝒩 ε₁) (hX : XrayP 𝒩 ε₁)
    (hA : ExactA 𝒩) (hB : ExactB 𝒩) (hU : UVInj 𝒩) (hL : StripUnif 𝒩 Ns) : ThmFar 𝒩 :=
  thmFar 𝒩 (cmain_of 𝒩 hε hS hX hA hB hU hL)

end PaperVerify.IM3

#print axioms PaperVerify.IM3.cmain_of
#print axioms PaperVerify.IM3.far_of
