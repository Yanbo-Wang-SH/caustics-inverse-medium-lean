import PaperVerify.IM3Main4
import PaperVerify.IM3Strip2

/-!
# Assembly of Theorems 2.2 and 5.1, version 5

`Strip` (prop:strip) is replaced by the two inputs of Appendix C: the layer estimate `LayerEst` ((eq:layer) of
the paper: [UV] with Appendix C, Steps 1 and 2) and the estimate at the centre `CenterEst` (Appendix C, Step 4:
[SU04]). Step 3 of Appendix C (layer stripping) is proved (`strip_of`).
Other hypotheses: `SUVRig` ([SUV]) and `UVInj` ([UV]).
-/

namespace PaperVerify.IM3

variable (𝒩 : CausticClass)

/-- **Theorem 2.2, conditional version (version 5)** -/
theorem cmain_of5 (hL : ∀ n₀, 𝒩.mem n₀ → ∃ rb : ℝ, 0 < rb ∧ rb ≤ 𝒩.r₀ ∧
    LayerEst 𝒩 n₀ rb ∧ CenterEst 𝒩 n₀ rb) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) : ThmCmain 𝒩 :=
  cmain_of4 𝒩 (strip_of 𝒩 hL) hR hU

/-- **Theorem 5.1, conditional version (version 5)** -/
theorem far_of5 (hL : ∀ n₀, 𝒩.mem n₀ → ∃ rb : ℝ, 0 < rb ∧ rb ≤ 𝒩.r₀ ∧
    LayerEst 𝒩 n₀ rb ∧ CenterEst 𝒩 n₀ rb) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) : ThmFar 𝒩 :=
  far_of4 𝒩 (strip_of 𝒩 hL) hR hU

end PaperVerify.IM3

#print axioms PaperVerify.IM3.cmain_of5
#print axioms PaperVerify.IM3.far_of5
