import PaperVerify.IM8SphHarm

/-!
# `σ(S²) = 4π`, and sup bounds for spherical harmonics

* **`sigma2_univ`**: the surface measure `volume.toSphere` of Mathlib satisfies `σ(S²) = 3·|B₁| = 4π`;
* **`spherical_addition_4pi`**: an orthonormal basis `Y₀…Y_{n−1}` of `Hl l` satisfies
  `Σ Yᵢ(x)² = n/(4π)` and `|Yᵢ(x)| ≤ √(n/(4π))`; for `n = 2l+1` the sum of squares in degree `l` is `(2l+1)/(4π)`.
-/

open MeasureTheory Metric
open scoped Real

namespace PaperVerify.IM8

theorem sigma2_univ : sigma2.real Set.univ = 4 * π := by
  unfold sigma2
  rw [Measure.toSphere_real_apply_univ, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  push_cast; ring

theorem spherical_addition_4pi (l : ℕ) {n : ℕ} (Y : Fin n → S2 → ℝ) (hON : ON sigma2 Y)
    (hspan : Submodule.span ℝ (Set.range Y) = Hl l) (x : S2) :
    ∑ i, Y i x ^ 2 = n / (4 * π) ∧ ∀ i, |Y i x| ≤ Real.sqrt (n / (4 * π)) := by
  rw [← sigma2_univ]; exact spherical_addition l Y hON hspan x

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sigma2_univ
#print axioms PaperVerify.IM8.spherical_addition_4pi
