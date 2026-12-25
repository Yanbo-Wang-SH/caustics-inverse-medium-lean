import PaperVerify.IM3Main5
import PaperVerify.IM3StripSU

/-!
# Assembly of Theorems 2.2 and 5.1, version 6

prop:strip is no longer a hypothesis. The four steps of Appendix C are proved: Step 1 `lift_bound` (T1), the
compactness argument of Step 2 `layer_of` (T2), Step 3 `strip_of` and Step 4 `center_of` (T4). The inputs are
published results in sup-norm form:

* `UVLocal` (the main theorem of [UV] and the remarks after it on uniformity; local estimate);
* `SULocal` ([SU04, Theorem 3] and the remark after it; stability estimate on a small ball at the centre);
* `SUVRig` ([SUV], Theorem 1.4 and Corollary 6.1) and `UVInj` (injectivity, consequence of [UV]).

The formulations of `UVLocal` and `SULocal` include some steps of Appendix C of the paper (see the
descriptions in `IM3StripUV` and `IM3StripSU`). These steps are proved in later files, see
`IM3Main7`–`IM3Main10`.
-/

namespace PaperVerify.IM3

variable (𝒩 : CausticClass)

/-- **prop:strip** (in the form `Strip`), from the local estimates of [UV] and [SU04] -/
theorem strip_of6 (hUV : UVLocal 𝒩) (hSU : SULocal 𝒩) : Strip 𝒩 :=
  strip_of 𝒩 fun n₀ hn₀ => by
    obtain ⟨rb, hrb, hrb4, hS⟩ := hSU n₀ hn₀
    exact ⟨rb, hrb, by linarith [𝒩.r₀_pos],
      layer_of 𝒩 hrb (fun q₀ h1 h2 => hUV n₀ hn₀ q₀ (hrb.trans_le h1) h2),
      center_of 𝒩 hrb hrb4 hS⟩

/-- **Theorem 2.2**, assuming only the published results [UV] (two statements), [SU04] and [SUV] -/
theorem cmain_of6 (hUV : UVLocal 𝒩) (hSU : SULocal 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) :
    ThmCmain 𝒩 :=
  cmain_of4 𝒩 (strip_of6 𝒩 hUV hSU) hR hU

/-- **Theorem 5.1**, assuming only the published results [UV] (two statements), [SU04] and [SUV] -/
theorem far_of6 (hUV : UVLocal 𝒩) (hSU : SULocal 𝒩) (hR : SUVRig 𝒩) (hU : UVInj 𝒩) :
    ThmFar 𝒩 :=
  far_of4 𝒩 (strip_of6 𝒩 hUV hSU) hR hU

end PaperVerify.IM3

#print axioms PaperVerify.IM3.lift_point
#print axioms PaperVerify.IM3.lift_bound
#print axioms PaperVerify.IM3.layer_of
#print axioms PaperVerify.IM3.Nop_bound
#print axioms PaperVerify.IM3.center_of
#print axioms PaperVerify.IM3.strip_of
#print axioms PaperVerify.IM3.strip_of6
#print axioms PaperVerify.IM3.cmain_of6
#print axioms PaperVerify.IM3.far_of6
