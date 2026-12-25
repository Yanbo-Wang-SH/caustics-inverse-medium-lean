import PaperVerify.HilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Hilbert–Schmidt operators are compact (general Hilbert spaces)

Let `H` be a separable complex Hilbert space with Hilbert basis `(e_n)_{n∈ℕ}`. If `∑‖Te_n‖² < ∞`, then `T` is
compact. Proof: `T = Q ∘ repr`, where `Q b = ∑ b_n Te_n` is the operator shown to be compact in `HilbertSchmidt.lean`.
For `H = L²(D)` and `V` the integral operator with kernel `Φ(x−z)`, `∑‖Ve_n‖² = ‖Φ‖²_{L²(D×D)}` (Parseval), which is
finite by `IM8HSKernel.hs_kernel_fin`; for the Parseval step see `IM8IntOp3`.
-/

open Filter Topology

namespace PaperVerify.IM8

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem hs_basis_compact (b : HilbertBasis ℕ ℂ H) (T : H →L[ℂ] F)
    (hT : Summable fun n => ‖T (b n)‖ ^ (2 : ℝ)) : IsCompactOperator T := by
  have hQ := PaperVerify.HS.hsOp_compact (fun n => T (b n)) hT
  have heq : (T : H → F) =
      (PaperVerify.HS.hsOp (fun n => T (b n)) hT) ∘ (b.repr.toContinuousLinearEquiv.toContinuousLinearMap) := by
    funext x
    simp only [Function.comp_apply, PaperVerify.HS.hsOp_apply]
    have hs := b.hasSum_repr x
    have := (hs.mapL T).tsum_eq
    rw [← this]
    simp [map_smul]
  rw [show (T : H → F) = _ from heq]
  exact hQ.comp_clm _

end PaperVerify.IM8

#print axioms PaperVerify.IM8.hs_basis_compact
