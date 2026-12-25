import PaperVerify.IM8SphBesselDer
import PaperVerify.IM8SphBesselZero
import PaperVerify.IM8Hankel

/-!
# Spherical Bessel functions of the second kind `y_l`, the Wronskian, and the Hankel functions `h_l = j_l + i y_l`

* `sby`: `y₀ = −cos x/x`, `y₁ = −cos x/x² − sin x/x`, `y_{l+2} = (2l+3)/x·y_{l+1} − y_l` (DLMF 10.49.4, 10.51.1).
* `sby_hasDerivAt`: for `x ≠ 0`, `y_l′ = (l/x)y_l − y_{l+1}` (DLMF 10.51.2, by induction on `l`).
* `sbj_hasDerivAt`: `j_l′ = (l/x)j_l − j_{l+1}`; `sbj_one`: `j₁ = sin x/x² − cos x/x`.
* **`wronski_rec`**: `j_{l+1}y_l − j_l y_{l+1} = x^{−2}`; **`wronski`**: `j_l y_l′ − j_l′ y_l = x^{−2}` (DLMF 10.50.1).
* `hankel_ne_zero`, `hankel_rec`: the statements of `IM8Hankel` without the assumptions on the Wronskian and the
  derivative recurrence.
-/

open Real

namespace PaperVerify.IM8

noncomputable section

/-- Spherical Bessel functions of the second kind. -/
def sby : ℕ → ℝ → ℝ
  | 0, x => -Real.cos x / x
  | 1, x => -Real.cos x / x ^ 2 - Real.sin x / x
  | (l + 2), x => (2 * l + 3) / x * sby (l + 1) x - sby l x

theorem sby_succ_succ (l : ℕ) (x : ℝ) : sby (l + 2) x = (2 * l + 3) / x * sby (l + 1) x - sby l x := rfl

theorem sby0_der {x : ℝ} (hx : x ≠ 0) : HasDerivAt (sby 0) (((0 : ℕ) : ℝ) / x * sby 0 x - sby 1 x) x := by
  have h : HasDerivAt (fun y => -Real.cos y / y) ((Real.sin x * x - -Real.cos x * 1) / x ^ 2) x := by
    have := (Real.hasDerivAt_cos x).neg.div (hasDerivAt_id x) hx
    exact this.congr_deriv (by simp)
  have e : (fun y => -Real.cos y / y) = sby 0 := by funext y; rfl
  rw [e] at h
  convert h using 1
  simp only [sby]; field_simp; ring

theorem sby1_der {x : ℝ} (hx : x ≠ 0) : HasDerivAt (sby 1) (((1 : ℕ) : ℝ) / x * sby 1 x - sby 2 x) x := by
  have h1 : HasDerivAt (fun y => -Real.cos y / y ^ 2)
      ((Real.sin x * x ^ 2 - -Real.cos x * (2 * x)) / (x ^ 2) ^ 2) x := by
    have := (Real.hasDerivAt_cos x).neg.div ((hasDerivAt_pow 2 x)) (pow_ne_zero 2 hx)
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt (fun y => Real.sin y / y) ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx
  have h := h1.sub h2
  have e : (fun y => -Real.cos y / y ^ 2 - Real.sin y / y) = sby 1 := by funext y; rfl
  rw [show (fun y => -Real.cos y / y ^ 2) - (fun y => Real.sin y / y) =
    (fun y => -Real.cos y / y ^ 2 - Real.sin y / y) from rfl, e] at h
  convert h using 1
  simp only [sby]; push_cast; field_simp; ring

/-- `y_l′ = (l/x) y_l − y_{l+1}`. -/
theorem sby_hasDerivAt : ∀ (l : ℕ) {x : ℝ}, x ≠ 0 →
    HasDerivAt (sby l) ((l : ℝ) / x * sby l x - sby (l + 1) x) x
  | 0, x, hx => sby0_der hx
  | 1, x, hx => sby1_der hx
  | (l + 2), x, hx => by
    have hl := sby_hasDerivAt l hx
    have hl1 := sby_hasDerivAt (l + 1) hx
    have hc : HasDerivAt (fun y : ℝ => (2 * l + 3) / y) (-(2 * l + 3) / x ^ 2) x := by
      have := (hasDerivAt_inv hx).const_mul (2 * (l : ℝ) + 3)
      convert this using 1
      · funext y; simp [div_eq_mul_inv]
      · field_simp
    have h := (hc.mul hl1).sub hl
    have e : (fun y => (2 * (l : ℝ) + 3) / y * sby (l + 1) y - sby l y) = sby (l + 2) := by
      funext y; rfl
    rw [show ((fun y : ℝ => (2 * (l : ℝ) + 3) / y) * sby (l + 1)) - sby l =
      (fun y => (2 * (l : ℝ) + 3) / y * sby (l + 1) y - sby l y) from rfl, e] at h
    convert h using 1
    rw [sby_succ_succ (l + 1), sby_succ_succ l]
    push_cast
    field_simp
    ring

theorem sbj_hasDerivAt (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (sbj l) ((l : ℝ) / x * sbj l x - sbj (l + 1) x) x := by
  have hd : HasDerivAt (sbj l) (deriv (sbj l) x) x := by
    rw [sbj_eq_S0]; rw [show deriv (fun z => ∑' k, g0 l k z) x = ∑' k, g1 l k x from
      (hasDerivAt_S0 l x).deriv]; exact hasDerivAt_S0 l x
  convert hd using 1
  have := sbj_der l x
  field_simp
  linarith

theorem sbj_zero' {x : ℝ} (hx : x ≠ 0) : sbj 0 x = Real.sin x / x := by
  rw [eq_div_iff hx, mul_comm]; exact sbj_zero x

theorem sbj_one {x : ℝ} (hx : x ≠ 0) : sbj 1 x = Real.sin x / x ^ 2 - Real.cos x / x := by
  have h1 := sbj_hasDerivAt 0 hx
  have h2 : HasDerivAt (fun y => Real.sin y / y) ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx
  have heq : sbj 0 =ᶠ[nhds x] fun y => Real.sin y / y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact sbj_zero' hy
  have h3 := h2.congr_of_eventuallyEq heq
  have := h1.unique h3
  rw [sbj_zero' hx] at this
  push_cast at this
  rw [zero_div, zero_mul, zero_sub] at this
  have e : sbj 1 x = -((Real.cos x * x - Real.sin x * 1) / x ^ 2) := by linarith
  rw [e]
  field_simp
  ring

theorem sbj_rec' (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    sbj (l + 2) x = (2 * l + 3) / x * sbj (l + 1) x - sbj l x := by
  have h := sbj_rec l x
  field_simp
  linarith

/-- **The Wronskian (recurrence form).** -/
theorem wronski_rec : ∀ (l : ℕ) {x : ℝ}, x ≠ 0 →
    sbj (l + 1) x * sby l x - sbj l x * sby (l + 1) x = (x ^ 2)⁻¹
  | 0, x, hx => by
    rw [sbj_one hx, sbj_zero' hx]
    simp only [sby]
    field_simp
    linear_combination x * Real.sin_sq_add_cos_sq x
  | (l + 1), x, hx => by
    rw [sbj_rec' l hx, sby_succ_succ l]
    have := wronski_rec l hx
    linear_combination this

/-- **The Wronskian**: `j_l y_l′ − j_l′ y_l = x^{−2}`. -/
theorem wronski (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    sbj l x * ((l : ℝ) / x * sby l x - sby (l + 1) x) -
      ((l : ℝ) / x * sbj l x - sbj (l + 1) x) * sby l x = (x ^ 2)⁻¹ := by
  have := wronski_rec l hx
  linear_combination this

/-- `h_l(x) ≠ 0` for `x ≠ 0`, without further assumptions. -/
theorem hankel_ne_zero (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (sbj l x : ℂ) + Complex.I * sby l x ≠ 0 :=
  hankel_no_zero hx (wronski l hx)

/-- The Hankel multiplier: `x h_l′/h_l = l − x h_{l+1}/h_l`, `h_l′ = j_l′ + i y_l′` (without further assumptions). -/
theorem hankel_rec (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (x : ℂ) * ((((l : ℝ) / x * sbj l x - sbj (l + 1) x : ℝ) : ℂ) +
        Complex.I * (((l : ℝ) / x * sby l x - sby (l + 1) x : ℝ) : ℂ)) /
      ((sbj l x : ℂ) + Complex.I * sby l x) =
    l - (x : ℂ) * ((sbj (l + 1) x : ℂ) + Complex.I * sby (l + 1) x) /
      ((sbj l x : ℂ) + Complex.I * sby l x) := by
  refine hankel_multiplier (l := l) hx (hankel_ne_zero l hx) ?_
  push_cast
  ring

end

end PaperVerify.IM8

#print axioms PaperVerify.IM8.wronski
#print axioms PaperVerify.IM8.hankel_ne_zero
#print axioms PaperVerify.IM8.hankel_rec
#print axioms PaperVerify.IM8.sby_hasDerivAt
