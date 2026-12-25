import Mathlib

/-!
# The spherical Bessel functions `j_l` (series definition, DLMF 10.53.1) and estimates for small arguments

`j_l(x) = ∑_k (−1)^k x^{l+2k} / (2^k k! (2l+2k+1)!!)`.
* `sbj_main`: if `|x| ≤ 1`, then `|j_l(x) − x^l/(2l+1)!!| ≤ x²|x|^l/(2l+1)!!` (relative correction `O(x²)`, uniform
  in `l`).
-/

open Finset Nat

namespace PaperVerify.IM8

/-- The term of index `k`. -/
noncomputable def sbjTerm (l : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  (-1) ^ k * x ^ (l + 2 * k) / (2 ^ k * (k.factorial : ℝ) * ((2 * l + 2 * k + 1)‼ : ℝ))

/-- The spherical Bessel function (series definition). -/
noncomputable def sbj (l : ℕ) (x : ℝ) : ℝ := ∑' k, sbjTerm l x k

theorem dfac_mono (l k : ℕ) : (2 * l + 1)‼ ≤ (2 * l + 2 * k + 1)‼ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * l + 2 * (k + 1) + 1 = (2 * l + 2 * k + 1) + 2 by ring, doubleFactorial_add_two]
    exact ih.trans (Nat.le_mul_of_pos_left _ (by omega))

theorem sbjTerm_bound (l : ℕ) (x : ℝ) (k : ℕ) :
    |sbjTerm l x k| ≤ (x ^ 2 / 2) ^ k * (|x| ^ l / ((2 * l + 1)‼ : ℝ)) := by
  have hd0 : (0 : ℝ) < ((2 * l + 1)‼ : ℝ) := by exact_mod_cast doubleFactorial_pos _
  have hdk : ((2 * l + 1)‼ : ℝ) ≤ ((2 * l + 2 * k + 1)‼ : ℝ) := by exact_mod_cast dfac_mono l k
  have hk1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (factorial_ne_zero k)
  have hden : 2 ^ k * ((2 * l + 1)‼ : ℝ) ≤ 2 ^ k * (k.factorial : ℝ) * ((2 * l + 2 * k + 1)‼ : ℝ) := by
    have : ((2 * l + 1)‼ : ℝ) ≤ (k.factorial : ℝ) * ((2 * l + 2 * k + 1)‼ : ℝ) := by nlinarith
    calc 2 ^ k * ((2 * l + 1)‼ : ℝ) ≤ 2 ^ k * ((k.factorial : ℝ) * ((2 * l + 2 * k + 1)‼ : ℝ)) := by
          gcongr
      _ = _ := by ring
  have hpos : 0 < 2 ^ k * ((2 * l + 1)‼ : ℝ) := by positivity
  unfold sbjTerm
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_pos (by positivity : (0:ℝ) < 2 ^ k * (k.factorial : ℝ) * ((2 * l + 2 * k + 1)‼ : ℝ))]
  calc |x| ^ (l + 2 * k) / (2 ^ k * (k.factorial : ℝ) * ((2 * l + 2 * k + 1)‼ : ℝ))
      ≤ |x| ^ (l + 2 * k) / (2 ^ k * ((2 * l + 1)‼ : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hden
    _ = (x ^ 2 / 2) ^ k * (|x| ^ l / ((2 * l + 1)‼ : ℝ)) := by
        rw [pow_add, pow_mul, sq_abs, div_pow]; field_simp

theorem sbjTerm_summable (l : ℕ) {x : ℝ} (hx : |x| ≤ 1) : Summable (sbjTerm l x) := by
  have hq : x ^ 2 / 2 < 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have hq0 : 0 ≤ x ^ 2 / 2 := by positivity
  refine Summable.of_norm_bounded (g := fun k => (x ^ 2 / 2) ^ k * (|x| ^ l / ((2 * l + 1)‼ : ℝ)))
    ((summable_geometric_of_lt_one hq0 hq).mul_right _) fun k => ?_
  rw [Real.norm_eq_abs]; exact sbjTerm_bound l x k

theorem sbjTerm_zero (l : ℕ) (x : ℝ) : sbjTerm l x 0 = x ^ l / ((2 * l + 1)‼ : ℝ) := by
  simp [sbjTerm]

theorem sbj_main (l : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |sbj l x - x ^ l / ((2 * l + 1)‼ : ℝ)| ≤ x ^ 2 * (|x| ^ l / ((2 * l + 1)‼ : ℝ)) := by
  have hs := sbjTerm_summable l hx
  set c := |x| ^ l / ((2 * l + 1)‼ : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  set q := x ^ 2 / 2 with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := by rw [hqdef]; nlinarith [sq_abs x, abs_nonneg x]
  have htail : sbj l x - x ^ l / ((2 * l + 1)‼ : ℝ) = ∑' k, sbjTerm l x (k + 1) := by
    rw [sbj, hs.tsum_eq_zero_add, sbjTerm_zero]; ring
  rw [htail]
  have hs1 : Summable fun k => sbjTerm l x (k + 1) := (summable_nat_add_iff 1).mpr hs
  have hg : Summable fun k : ℕ => q ^ (k + 1) * c :=
    ((summable_geometric_of_lt_one hq0 (by linarith)).mul_left q).mul_right c |>.congr
      (fun k => by ring)
  calc |∑' k, sbjTerm l x (k + 1)| ≤ ∑' k, |sbjTerm l x (k + 1)| := by
        rw [← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm hs1.norm)
    _ ≤ ∑' k : ℕ, q ^ (k + 1) * c :=
        hs1.abs.tsum_le_tsum (fun k => sbjTerm_bound l x (k + 1)) hg
    _ = q / (1 - q) * c := by
        rw [tsum_mul_right]
        congr 1
        rw [show (fun k : ℕ => q ^ (k + 1)) = fun k => q * q ^ k by funext k; ring, tsum_mul_left,
          tsum_geometric_of_lt_one hq0 (by linarith)]
        field_simp
    _ ≤ x ^ 2 * c := by
        apply mul_le_mul_of_nonneg_right _ hc0
        rw [div_le_iff₀ (by linarith)]
        rw [hqdef]; nlinarith [sq_nonneg x]

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sbj_main
