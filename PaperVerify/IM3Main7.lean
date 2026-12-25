import PaperVerify.IM3Main6
import PaperVerify.IM3StripSU2

/-!
# Assembly of Theorems 2.2 and 5.1, version 7

The input at the centre is changed from `SULocal` to `SU04T3` ([SU04, Theorem 3] stated for simple metrics).
That the metric is simple on small balls (`simple_small`), and that the normal operator of the ball equals the
integral over full rays for functions supported in a smaller ball (`NgS_eq`), are proved and no longer part of
the hypothesis. Other hypotheses: `UVLocal` (local estimate of [UV]), `SUVRig` ([SUV]), `UVInj` (injectivity,
[UV]).
-/

namespace PaperVerify.IM3

variable (𝒩 : CausticClass)

/-- **prop:strip** (in the form `Strip`) -/
theorem strip_of7 (hUV : UVLocal 𝒩) (hSU : SU04T3 𝒩) : Strip 𝒩 :=
  strip_of6 𝒩 hUV (suLocal_of 𝒩 hSU)

/-- **Theorem 2.2** -/
theorem cmain_of7 (hUV : UVLocal 𝒩) (hSU : SU04T3 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) :
    ThmCmain 𝒩 :=
  cmain_of6 𝒩 hUV (suLocal_of 𝒩 hSU) hR hU

/-- **Theorem 5.1** -/
theorem far_of7 (hUV : UVLocal 𝒩) (hSU : SU04T3 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) :
    ThmFar 𝒩 :=
  far_of6 𝒩 hUV (suLocal_of 𝒩 hSU) hR hU

end PaperVerify.IM3

#print axioms PaperVerify.IM3.strip_of7
#print axioms PaperVerify.IM3.cmain_of7
#print axioms PaperVerify.IM3.far_of7
