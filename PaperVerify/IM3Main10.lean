import PaperVerify.IM3Main9
import PaperVerify.IM3StripUV2

/-!
# Assembly of Theorems 2.2 and 5.1, version 10 (final)

The input from the local estimate of [UV] is changed from `UVLocal` (sup norms, with some steps of
Appendix C, Step 2, included in the hypothesis) to `UVSob`, which has the weighted Sobolev form of the
original (weight `e^{−z/𝗑}`, norms of `L²` type), with the norm of the data written on the unit sphere bundle.
The removal of the weight, the Sobolev embedding and the passage from sup bounds to `L²` bounds are proved
(`uvLocal_of_sob`) and are no longer part of the hypothesis.
The other hypotheses are unchanged: `SU04D` ([SU04]), `SUVRig` ([SUV]), `UVInj` (injectivity, [UV]).
-/

namespace PaperVerify.IM3

variable (𝒩 : CausticClass)

/-- **prop:strip** (in the form `Strip`) -/
theorem strip_of10 (hUV : UVSob 𝒩) (hSU : SU04D 𝒩) : Strip 𝒩 :=
  strip_of9 𝒩 (uvLocal_of_sob 𝒩 hUV) hSU

/-- **Theorem 2.2** -/
theorem cmain_of10 (hUV : UVSob 𝒩) (hSU : SU04D 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) :
    ThmCmain 𝒩 :=
  cmain_of9 𝒩 (uvLocal_of_sob 𝒩 hUV) hSU hR hU

/-- **Theorem 5.1** -/
theorem far_of10 (hUV : UVSob 𝒩) (hSU : SU04D 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) :
    ThmFar 𝒩 :=
  far_of9 𝒩 (uvLocal_of_sob 𝒩 hUV) hSU hR hU

end PaperVerify.IM3

#print axioms PaperVerify.IM3.strip_of10
#print axioms PaperVerify.IM3.cmain_of10
#print axioms PaperVerify.IM3.far_of10
