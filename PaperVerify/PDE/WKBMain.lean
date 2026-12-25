import PaperVerify.PDE.WKBAux
import PaperVerify.PDE.WKB
import PaperVerify.PDE.Helmholtz

/-! # The free Green function `Φ_k` is `C²` away from the origin -/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open PaperVerify.LinAlg
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma Phi_contDiffAt (k : ℝ) {w : E} (hw : w ≠ 0) : ContDiffAt ℝ 2 (Phi (E := E) k) w := by
  have e : Phi (E := E) k = fun w => cexp (I * k * ‖w‖) * (((4 * Real.pi * ‖w‖)⁻¹ : ℝ) : ℂ) :=
    funext (Phi_eq_exp k)
  rw [e]
  have hn : ContDiffAt ℝ 2 (fun w : E => ‖w‖) w := contDiffAt_norm ℝ hw
  refine ContDiffAt.mul ?_ ?_
  · exact Complex.contDiff_exp.contDiffAt.comp w (contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp w hn))
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp w ((contDiffAt_const.mul hn).inv
      (mul_ne_zero (by positivity : (4 * Real.pi : ℝ) ≠ 0) (norm_ne_zero_iff.2 hw)))

end PaperVerify.PDE
