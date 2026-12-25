import Mathlib

/-!
# Two algebraic facts about Hankel functions

* `hankel_no_zero`: for `h = j + iy` with `j, y` real and Wronskian `j y′ − j′ y = x^{−2} ≠ 0`, `h(x) ≠ 0`;
* `hankel_multiplier`: the derivative recurrence `h_l′(x) = (l/x)h_l(x) − h_{l+1}(x)` implies
  `x h_l′/h_l = l − x h_{l+1}/h_l`.
-/

namespace PaperVerify.IM8

theorem hankel_no_zero {j y j' y' x : ℝ} (hx : x ≠ 0) (hW : j * y' - j' * y = (x ^ 2)⁻¹) :
    (j : ℂ) + Complex.I * y ≠ 0 := by
  intro h
  have hj : j = 0 := by have := congrArg Complex.re h; simpa using this
  have hy : y = 0 := by have := congrArg Complex.im h; simpa using this
  rw [hj, hy] at hW
  have : (x ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hx)
  apply this; linarith

theorem hankel_multiplier {h h' h1 : ℂ} {l x : ℝ} (hx : x ≠ 0) (hh : h ≠ 0)
    (hrec : h' = (l / x : ℂ) * h - h1) :
    (x : ℂ) * h' / h = l - (x : ℂ) * h1 / h := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [hrec]; field_simp

end PaperVerify.IM8

#print axioms PaperVerify.IM8.hankel_no_zero
#print axioms PaperVerify.IM8.hankel_multiplier
