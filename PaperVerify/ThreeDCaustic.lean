import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic

/-! # Young's inequality in absorbing form -/

open Real

namespace PaperVerify.ThreeD

/-- Young's inequality:
`a x^q ≤ x/4 + (1-q)(a(4q)^q)^{1/(1-q)}` for `0 < q < 1`. -/
lemma young_absorb {q a x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a * x ^ q ≤ x / 4 + (1 - q) * (a * (4 * q) ^ q) ^ (1 / (1 - q)) := by
  have h4q : 0 < 4 * q := by positivity
  have hp : 1 < 1 / q := by rw [lt_div_iff₀ hq0]; linarith
  have hconj : (1 / q).HolderConjugate (1 / (1 - q)) := by
    rw [Real.holderConjugate_iff_eq_conjExponent hp]
    field_simp
  have hA : 0 ≤ (4 * q) ^ (-q) * x ^ q := by positivity
  have hB : 0 ≤ a * (4 * q) ^ q := by positivity
  have hy := Real.young_inequality_of_nonneg hA hB hconj
  have e1 : (4 * q) ^ (-q) * x ^ q * (a * (4 * q) ^ q) = a * x ^ q := by
    rw [show (4 * q) ^ (-q) * x ^ q * (a * (4 * q) ^ q) = a * x ^ q * ((4 * q) ^ (-q) * (4 * q) ^ q) by ring,
      ← rpow_add h4q, neg_add_cancel, rpow_zero, mul_one]
  have e2 : ((4 * q) ^ (-q) * x ^ q) ^ (1 / q) / (1 / q) = x / 4 := by
    rw [mul_rpow (by positivity) (by positivity), ← rpow_mul h4q.le, ← rpow_mul hx,
      show -q * (1 / q) = -1 by field_simp, show q * (1 / q) = 1 by field_simp, rpow_neg_one, rpow_one]
    field_simp
  have e3 : (a * (4 * q) ^ q) ^ (1 / (1 - q)) / (1 / (1 - q)) = (1 - q) * (a * (4 * q) ^ q) ^ (1 / (1 - q)) := by
    field_simp
  rw [e1, e2, e3] at hy
  exact hy

/-- the absorption step: `φ ≤ A + a φ^q + φ/4` ⇒ `φ ≤ 2A + 2(1-q)(a(4q)^q)^{1/(1-q)}`. -/
theorem cor_almost {φ A a q : ℝ} (hφ : 0 ≤ φ) (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 ≤ a)
    (h : φ ≤ A + a * φ ^ q + φ / 4) :
    φ ≤ 2 * A + 2 * ((1 - q) * (a * (4 * q) ^ q) ^ (1 / (1 - q))) := by
  have := young_absorb hq0 hq1 ha hφ
  linarith

end PaperVerify.ThreeD
