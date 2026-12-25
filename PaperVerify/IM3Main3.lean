import PaperVerify.IM3Near

/-!
# Assembly of Theorems 2.2 and 5.1, version 3

lem:packet is no longer needed; prop:threshold is given by `IM3Near.threshold2`.
Remaining hypotheses: the statements `XrayP` (lem:phase), `ExactA`, `ExactB` (lem:exact) and `Strip`
(prop:strip) of the paper, and the published results `SUVRig` ([SUV]) and `UVInj` ([UV]).

`Strip` and `SUVRig` are defined in `IM3Thr2`.
-/

namespace PaperVerify.IM3

variable (𝒩 : CausticClass)

/-- **Theorem 2.2, conditional version (version 3)** -/
theorem cmain_of3 {ε₂ : ℝ} (hε₂ : 0 < ε₂) (hX : XrayP 𝒩 ε₂) (hA : ExactA 𝒩) (hB : ExactB 𝒩)
    (hL : Strip 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) : ThmCmain 𝒩 := by
  obtain ⟨εc, hc, H⟩ := threshold2 𝒩 hR
  obtain ⟨Ns, hS⟩ := stripUnif_of 𝒩 hL
  obtain ⟨C, k₀, HX⟩ := hX
  have hX' : XrayP 𝒩 (min εc ε₂) := ⟨C, k₀, fun n₁ n₂ h₁ h₂ k hk G₁ G₂ g₁ g₂ δ h0 hδ ht =>
    HX n₁ n₂ h₁ h₂ k hk G₁ G₂ g₁ g₂ δ h0 hδ (ht.trans (min_le_right _ _))⟩
  exact cmain_of 𝒩 (lt_min hc hε₂) (H _ (min_le_left _ _)) hX' hA hB hU hS

/-- **Theorem 5.1, conditional version (version 3)** -/
theorem far_of3 {ε₂ : ℝ} (hε₂ : 0 < ε₂) (hX : XrayP 𝒩 ε₂) (hA : ExactA 𝒩) (hB : ExactB 𝒩)
    (hL : Strip 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) : ThmFar 𝒩 :=
  thmFar 𝒩 (cmain_of3 𝒩 hε₂ hX hA hB hL hR hU)

end PaperVerify.IM3

#print axioms PaperVerify.IM3.cmain_of3
#print axioms PaperVerify.IM3.far_of3
