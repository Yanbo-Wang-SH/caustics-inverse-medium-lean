import PaperVerify.IM3CmainA2
import PaperVerify.IM3CmainB2
import PaperVerify.IM3Main3

/-!
# Assembly of Theorems 2.2 and 5.1, version 4

Three hypotheses fewer than `IM3Main3`: lem:phase (`XrayP`) and lem:exact (`ExactA`, `ExactB`) are no longer
needed. Part (a) uses `cmainA_new` (`ray_zero`), part (b) uses `cmainB_new` (`xray_new`), and the threshold is
`threshold2`.

Remaining hypotheses: the statement `Strip` (prop:strip) of the paper, and the published results `SUVRig`
([SUV]) and `UVInj` ([UV]). `Strip` and `SUVRig` are defined in `IM3Thr2`.
-/

namespace PaperVerify.IM3

variable (𝒩 : CausticClass)

/-- **Theorem 2.2, conditional version (version 4)** -/
theorem cmain_of4 (hL : Strip 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) : ThmCmain 𝒩 := by
  obtain ⟨εc, hc, H⟩ := threshold2 𝒩 hR
  obtain ⟨Ns, hS⟩ := stripUnif_of 𝒩 hL
  obtain ⟨εa, ha, HA⟩ := cmainA_new 𝒩
  obtain ⟨εb, hb, HB⟩ := cmainB_new 𝒩 (Ns := Ns)
  have hSm : Small 𝒩 (min εc (min εa εb)) := H _ (min_le_left _ _)
  exact ⟨min εc (min εa εb), lt_min hc (lt_min ha hb),
    HA _ ((min_le_right _ _).trans (min_le_left _ _)) hSm hU,
    HB _ ((min_le_right _ _).trans (min_le_right _ _)) hSm (lin_of 𝒩 hS)⟩

/-- **Theorem 5.1, conditional version (version 4)** -/
theorem far_of4 (hL : Strip 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) : ThmFar 𝒩 :=
  thmFar 𝒩 (cmain_of4 𝒩 hL hR hU)

end PaperVerify.IM3

#print axioms PaperVerify.IM3.cmain_of4
#print axioms PaperVerify.IM3.far_of4
