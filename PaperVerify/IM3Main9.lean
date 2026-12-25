import PaperVerify.IM3Main8
import PaperVerify.IM3StripSU4

/-!
# Assembly of Theorems 2.2 and 5.1, version 9

The input at the centre is changed from `SU04K` to `SU04D`: in the kernel representation of [SU04, Theorem 3]
the distance function `ρ` is the Riemannian distance (the infimum of the lengths of `C¹` curves in `B̄_{r₃}`)
and is no longer defined as the length of the connecting geodesic. The two are proved to be equal
(`distR_eq`).
The other hypotheses are unchanged: `UVLocal` (local estimate of [UV]), `SUVRig` ([SUV]), `UVInj` (injectivity,
[UV]).
-/

namespace PaperVerify.IM3

variable (𝒩 : CausticClass)

/-- The hypothesis `SULocal` at the centre, from the estimate of [SU04] -/
theorem suLocal_of9 (hSU : SU04D 𝒩) : SULocal 𝒩 :=
  suLocal_of 𝒩 (t3_of_D 𝒩 hSU)

/-- **prop:strip** (in the form `Strip`) -/
theorem strip_of9 (hUV : UVLocal 𝒩) (hSU : SU04D 𝒩) : Strip 𝒩 :=
  strip_of6 𝒩 hUV (suLocal_of9 𝒩 hSU)

/-- **Theorem 2.2** -/
theorem cmain_of9 (hUV : UVLocal 𝒩) (hSU : SU04D 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) :
    ThmCmain 𝒩 :=
  cmain_of6 𝒩 hUV (suLocal_of9 𝒩 hSU) hR hU

/-- **Theorem 5.1** -/
theorem far_of9 (hUV : UVLocal 𝒩) (hSU : SU04D 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) :
    ThmFar 𝒩 :=
  far_of6 𝒩 hUV (suLocal_of9 𝒩 hSU) hR hU

end PaperVerify.IM3

#print axioms PaperVerify.IM3.suLocal_of9
#print axioms PaperVerify.IM3.strip_of9
#print axioms PaperVerify.IM3.cmain_of9
#print axioms PaperVerify.IM3.far_of9
