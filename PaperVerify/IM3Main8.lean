import PaperVerify.IM3Main7
import PaperVerify.IM3StripSU3

/-!
# Assembly of Theorems 2.2 and 5.1, version 8

The input at the centre is changed from `SU04T3` (integral over directions) to `SU04K`, where the normal
operator of [SU04, Theorem 3] is written with the kernel representation of Section 7 of that paper. The
conversion between the two forms (change of variables by the exponential map, polar coordinates, the constant
`½`) is proved (`NgK_eq`) and no longer part of the hypothesis.
The other hypotheses are unchanged: `UVLocal` (local estimate of [UV]), `SUVRig` ([SUV]), `UVInj` (injectivity,
[UV]).
-/

namespace PaperVerify.IM3

variable (𝒩 : CausticClass)

/-- The hypothesis `SULocal` at the centre, from the estimate of [SU04] in kernel form -/
theorem suLocal_of8 (hSU : SU04K 𝒩) : SULocal 𝒩 :=
  suLocal_of 𝒩 (t3_of_K 𝒩 hSU)

/-- **prop:strip** (in the form `Strip`) -/
theorem strip_of8 (hUV : UVLocal 𝒩) (hSU : SU04K 𝒩) : Strip 𝒩 :=
  strip_of6 𝒩 hUV (suLocal_of8 𝒩 hSU)

/-- **Theorem 2.2** -/
theorem cmain_of8 (hUV : UVLocal 𝒩) (hSU : SU04K 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) :
    ThmCmain 𝒩 :=
  cmain_of6 𝒩 hUV (suLocal_of8 𝒩 hSU) hR hU

/-- **Theorem 5.1** -/
theorem far_of8 (hUV : UVLocal 𝒩) (hSU : SU04K 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) :
    ThmFar 𝒩 :=
  far_of6 𝒩 hUV (suLocal_of8 𝒩 hSU) hR hU

end PaperVerify.IM3

#print axioms PaperVerify.IM3.suLocal_of8
#print axioms PaperVerify.IM3.strip_of8
#print axioms PaperVerify.IM3.cmain_of8
#print axioms PaperVerify.IM3.far_of8
