import PaperVerify.IM3Defs
import PaperVerify.IM8SphBesselY

/-!
# The modulus of spherical Hankel functions (lem:far, Steps 2 and 3)

`hl l x = j_l(x) + i y_l(x)`, `Fh l x = |x h_l(x)|²`.
* `Fh_eq`: `Fh l x = Σ_j c_{l,j} x^{−2j}`, `c_{l,j} = ∏_{i<j} (2i+1)/(2i+2) · (l(l+1) − i(i+1)) ≥ 0`
  (by induction from the three-term recurrence, without the third-order equation);
* `hankel_low`: if `l(l+1) ≤ s²k²` and `s < 1`, then `|k h_l(k)|² ≤ 1/(1−s²)`;
* `hankel_high`: if `0 < ρ < s < 1`, there are `C` and `θ < 1` such that for `l(l+1) > s²k²`
  `|k h_l(k)|² ≤ C θ^l |kρ h_l(kρ)|²` ((eq:evan)).
-/

open Finset
open PaperVerify.IM8

namespace PaperVerify.IM3

/-- `j_l + i y_l` -/
noncomputable def hl (l : ℕ) (x : ℝ) : ℂ := (sbj l x : ℂ) + Complex.I * (sby l x : ℂ)

/-- `|x h_l(x)|²` -/
noncomputable def Fh (l : ℕ) (x : ℝ) : ℝ := x ^ 2 * (sbj l x ^ 2 + sby l x ^ 2)

lemma norm_hl_sq (l : ℕ) (x : ℝ) : ‖(x : ℂ) * hl l x‖ ^ 2 = Fh l x := by
  have e : (x : ℂ) * hl l x = ((x * sbj l x : ℝ) : ℂ) + ((x * sby l x : ℝ) : ℂ) * Complex.I := by
    simp only [hl]; push_cast; ring
  rw [e, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity), Fh]; ring

/-- The inner product of two consecutive orders -/
noncomputable def Ph (l : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 * (sbj l x * sbj (l + 1) x + sby l x * sby (l + 1) x)

lemma Fh_zero {x : ℝ} (hx : x ≠ 0) : Fh 0 x = 1 := by
  rw [Fh, sbj_zero' hx]
  simp only [sby]
  field_simp
  linarith [Real.sin_sq_add_cos_sq x]

lemma Fh_one {x : ℝ} (hx : x ≠ 0) : Fh 1 x = 1 + x⁻¹ ^ 2 := by
  rw [Fh, sbj_one hx]
  simp only [sby]
  field_simp
  linear_combination (1 + x ^ 2) * Real.sin_sq_add_cos_sq x

lemma Ph_zero {x : ℝ} (hx : x ≠ 0) : Ph 0 x = x⁻¹ := by
  rw [Ph, sbj_zero' hx, sbj_one hx]
  simp only [sby]
  field_simp
  linear_combination Real.sin_sq_add_cos_sq x

lemma Ph_succ (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Ph (l + 1) x = (2 * l + 3) * x⁻¹ * Fh (l + 1) x - Ph l x := by
  rw [Ph, Ph, Fh, sbj_rec' l hx, sby_succ_succ]
  field_simp
  ring

lemma Fh_succ_succ (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Fh (l + 2) x = (2 * l + 3) ^ 2 * x⁻¹ ^ 2 * Fh (l + 1) x - 2 * (2 * l + 3) * x⁻¹ * Ph l x +
      Fh l x := by
  rw [Fh, Ph, Fh, Fh, sbj_rec' l hx, sby_succ_succ]
  field_simp
  ring

/-- `(2j+1)/(2j+2)` -/
noncomputable def bt (j : ℕ) : ℝ := (2 * j + 1) / (2 * j + 2)

/-- The coefficients `c_{l,j}` -/
noncomputable def cf (l : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => cf l j * (bt j * (((l : ℝ) - j) * (l + j + 1)))

lemma cf_succ (l j : ℕ) : cf l (j + 1) = cf l j * (bt j * (((l : ℝ) - j) * (l + j + 1))) := rfl

lemma bt_mul (j : ℕ) : bt j * (2 * j + 2) = 2 * j + 1 := by
  unfold bt; field_simp

lemma bt_nonneg (j : ℕ) : 0 ≤ bt j := by unfold bt; positivity

lemma bt_le (j : ℕ) : bt j ≤ 1 := by
  unfold bt; rw [div_le_one (by positivity)]; linarith

/-- `(l+1+j) c_{l,j} = (l+1−j) c_{l+1,j}` -/
lemma cf_shift (l j : ℕ) : ((l : ℝ) + 1 + j) * cf l j = ((l : ℝ) + 1 - j) * cf (l + 1) j := by
  induction j with
  | zero => simp [cf]
  | succ j ih =>
    rw [cf_succ, cf_succ]
    push_cast
    linear_combination (((l : ℝ) + 2 + j) * (l - j) * bt j) * ih

lemma cf_a (l j : ℕ) : cf l (j + 1) = bt j * ((l : ℝ) - j) * (l + 1 - j) * cf (l + 1) j := by
  rw [cf_succ]
  linear_combination (bt j * ((l : ℝ) - j)) * cf_shift l j

lemma cf_b (l j : ℕ) :
    cf (l + 2) (j + 1) = bt j * ((l : ℝ) + 3 + j) * (l + 2 + j) * cf (l + 1) j := by
  have h := cf_shift (l + 1) j
  push_cast at h
  rw [cf_succ]
  push_cast
  linear_combination (-(bt j * ((l : ℝ) + 3 + j))) * h

lemma cf_diff (l j : ℕ) :
    cf (l + 2) (j + 1) = (2 * l + 3) ^ 2 * cf (l + 1) j - 2 * (2 * l + 3) * ((l + 1 + j) * cf l j) +
      cf l (j + 1) := by
  rw [cf_b, cf_a l j, cf_shift l j]
  linear_combination ((2 * (l : ℝ) + 3) * cf (l + 1) j) * bt_mul j

lemma cf_zero_of_lt (l : ℕ) : ∀ j, l < j → cf l j = 0
  | 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h1 | h1
    · rw [cf_succ, cf_zero_of_lt l j h1, zero_mul]
    · rw [cf_succ, h1]; simp

lemma cf_nonneg (l : ℕ) : ∀ j, 0 ≤ cf l j
  | 0 => zero_le_one
  | j + 1 => by
    rcases le_or_gt j l with h | h
    · rw [cf_succ]
      have : (0 : ℝ) ≤ (l : ℝ) - j := by rw [sub_nonneg]; exact_mod_cast h
      exact mul_nonneg (cf_nonneg l j) (mul_nonneg (bt_nonneg j) (by positivity))
    · rw [cf_zero_of_lt l (j + 1) (by omega)]

/-- The expansions, three of them by simultaneous induction -/
lemma expand_aux {x : ℝ} (hx : x ≠ 0) (l : ℕ) :
    (∀ N, l < N → Fh l x = ∑ j ∈ range N, cf l j * x⁻¹ ^ (2 * j)) ∧
    (∀ N, l < N → Ph l x = ∑ j ∈ range N, ((l : ℝ) + 1 + j) * cf l j * x⁻¹ ^ (2 * j + 1)) ∧
    (∀ N, l + 1 < N → Fh (l + 1) x = ∑ j ∈ range N, cf (l + 1) j * x⁻¹ ^ (2 * j)) := by
  have trunc : ∀ (m N : ℕ) (g : ℕ → ℝ), m < N → (∀ j, m < j → g j = 0) →
      ∑ j ∈ range N, g j = ∑ j ∈ range (m + 1), g j := fun m N g hN hg => by
    refine (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => hg j ?_).symm
    simp only [mem_range] at hj; omega
  induction l with
  | zero =>
    refine ⟨fun N hN => ?_, fun N hN => ?_, fun N hN => ?_⟩
    · rw [trunc 0 N _ hN fun j hj => by rw [cf_zero_of_lt 0 j hj, zero_mul], Fh_zero hx]
      simp [cf]
    · rw [trunc 0 N _ hN fun j hj => by rw [cf_zero_of_lt 0 j hj]; ring, Ph_zero hx]
      simp [cf]
    · rw [trunc 1 N _ hN fun j hj => by rw [cf_zero_of_lt 1 j hj, zero_mul], Fh_one hx]
      simp [sum_range_succ, cf, bt]
      ring
  | succ l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h3, fun N hN => ?_, fun N hN => ?_⟩
    · rw [Ph_succ l hx, h3 N hN, h2 N (by omega), mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      have := cf_shift l j
      push_cast
      rw [pow_succ]
      linear_combination (-(x⁻¹ ^ (2 * j) * x⁻¹)) * this
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
      rw [Fh_succ_succ l hx, h3 M (by omega), h2 M (by omega), h1 (M + 1) (by omega),
        sum_range_succ' _ M, sum_range_succ' _ M, mul_sum, mul_sum, ← add_assoc,
        ← sum_sub_distrib, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      have := cf_diff l j
      rw [this]
      ring

theorem Fh_eq (l : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Fh l x = ∑ j ∈ range (l + 1), cf l j * x⁻¹ ^ (2 * j) := (expand_aux hx l).1 _ (Nat.lt_succ_self l)

lemma Fh_ge_one (l : ℕ) {x : ℝ} (hx : x ≠ 0) : 1 ≤ Fh l x := by
  rw [Fh_eq l hx, sum_range_succ']
  have : 0 ≤ ∑ j ∈ range l, cf l (j + 1) * x⁻¹ ^ (2 * (j + 1)) :=
    sum_nonneg fun j _ => mul_nonneg (cf_nonneg _ _) (by rw [pow_mul]; positivity)
  have e : cf l 0 * x⁻¹ ^ (2 * 0) = 1 := by simp [cf]
  rw [e]; linarith

lemma cf_le (l : ℕ) : ∀ j, cf l j ≤ ((l : ℝ) * (l + 1)) ^ j
  | 0 => by simp [cf]
  | j + 1 => by
    rcases le_or_gt j l with h | h
    · have h0 : (0 : ℝ) ≤ (l : ℝ) - j := by rw [sub_nonneg]; exact_mod_cast h
      rw [cf_succ, pow_succ]
      refine mul_le_mul (cf_le l j) ?_ (mul_nonneg (bt_nonneg j) (by positivity)) (by positivity)
      have h1 : ((l : ℝ) - j) * (l + j + 1) ≤ l * (l + 1) := by nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      calc bt j * (((l : ℝ) - j) * (l + j + 1)) ≤ 1 * (((l : ℝ) - j) * (l + j + 1)) :=
            mul_le_mul_of_nonneg_right (bt_le j) (by positivity)
        _ ≤ _ := by linarith
    · rw [cf_zero_of_lt l (j + 1) (by omega)]; positivity

/-- **The low-frequency multiplier is bounded** -/
theorem hankel_low {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (l : ℕ) {k : ℝ} (hk : 0 < k)
    (hl : (l : ℝ) * (l + 1) ≤ s ^ 2 * k ^ 2) : Fh l k ≤ (1 - s ^ 2)⁻¹ := by
  have hs2 : s ^ 2 < 1 := by nlinarith
  rw [Fh_eq l hk.ne']
  have h1 : ∀ j ∈ range (l + 1), cf l j * k⁻¹ ^ (2 * j) ≤ (s ^ 2) ^ j := fun j _ => by
    calc cf l j * k⁻¹ ^ (2 * j) ≤ (s ^ 2 * k ^ 2) ^ j * k⁻¹ ^ (2 * j) :=
          mul_le_mul_of_nonneg_right ((cf_le l j).trans (pow_le_pow_left₀ (by positivity) hl j))
            (by positivity)
      _ = (s ^ 2) ^ j := by
          rw [pow_mul k⁻¹, ← mul_pow]; congr 1; field_simp
  refine (sum_le_sum h1).trans ?_
  have hsum := summable_geometric_of_lt_one (sq_nonneg s) hs2
  rw [← tsum_geometric_of_lt_one (sq_nonneg s) hs2]
  exact hsum.sum_le_tsum _ fun j _ => by positivity

/-- Absorption into an exponential: a form of `(m+1)² θ^m ≤ C θ'^m` -/
lemma poly_geom {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ((m : ℝ) + 1) ^ 2 * (q ^ 2) ^ m ≤ C * q ^ m := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (r := q) (by rwa [abs_of_pos hq0])
  obtain ⟨B, hB⟩ := h.bddAbove_range
  refine ⟨4 * max B 1, by positivity, fun m => ?_⟩
  have h1 : (m : ℝ) ^ 2 * q ^ m ≤ B := hB ⟨m, rfl⟩
  have h2 : q ^ m ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have h3 : ((m : ℝ) + 1) ^ 2 * q ^ m ≤ 4 * max B 1 := by
    have a1 := le_max_left B 1
    have a2 := le_max_right B 1
    have a3 : 0 ≤ ((m : ℝ) - 1) ^ 2 * q ^ m := by positivity
    nlinarith
  rw [← pow_mul, mul_comm 2 m, pow_mul, sq (q ^ m), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

/-- **Exponential decay of the high-frequency multiplier** ((eq:evan)) -/
theorem hankel_high {ρ s : ℝ} (hρ : 0 < ρ) (hρs : ρ < s) (hs1 : s < 1) :
    ∃ C θ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ ∀ (l : ℕ) (k : ℝ), 0 < k →
      s ^ 2 * k ^ 2 < (l : ℝ) * (l + 1) → Fh l k ≤ C * θ ^ l * Fh l (k * ρ) := by
  have hs0 : 0 < s := hρ.trans hρs
  -- choose `d` with `Λ = (1 − d²)(s/ρ)² > 1`
  obtain ⟨d, hd0, hd1, hΛ⟩ : ∃ d : ℝ, 0 < d ∧ d < 1 ∧ 1 < (1 - d ^ 2) * (s / ρ) ^ 2 := by
    have hr : 1 < s / ρ := by rwa [one_lt_div hρ]
    set r := s / ρ
    refine ⟨(r - 1) / (r + 1), by apply div_pos <;> linarith, ?_, ?_⟩
    · rw [div_lt_one (by linarith)]; linarith
    · have hr1 : 0 < r + 1 := by linarith
      have e : (1 - ((r - 1) / (r + 1)) ^ 2) * r ^ 2 = 4 * r ^ 3 / (r + 1) ^ 2 := by
        field_simp; ring
      rw [e, one_lt_div (by positivity)]
      nlinarith [mul_pos (sub_pos.2 hr) (sub_pos.2 hr), mul_pos (by linarith : 0 < r) (sub_pos.2 hr)]
  set Λ := (1 - d ^ 2) * (s / ρ) ^ 2 with hΛd
  have hΛ0 : 0 < Λ := by linarith
  have hρ1 : ρ < 1 := hρs.trans hs1
  -- `q⁴ ≥ max(Λ⁻¹, ρ²)`
  set t := max Λ⁻¹ ρ with ht
  have ht0 : 0 < t := lt_max_of_lt_right hρ
  have ht1 : t < 1 := max_lt (inv_lt_one_of_one_lt₀ hΛ) hρ1
  set q := t ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos ht0 _
  have hq1 : q < 1 := Real.rpow_lt_one ht0.le ht1 (by norm_num)
  have hq4 : q ^ 4 = t := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  obtain ⟨C, hC, hCm⟩ := poly_geom hq0 hq1
  set θ := q ^ (d : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hq0 _
  have hθ1 : θ < 1 := Real.rpow_lt_one hq0.le hq1 hd0
  refine ⟨2 * C / q, θ, by positivity, hθ0, hθ1, fun l k hk hl => ?_⟩
  have hkρ : 0 < k * ρ := by positivity
  set m := ⌊d * l⌋₊ with hm
  have hm1 : (m : ℝ) ≤ d * l := Nat.floor_le (by positivity)
  have hm2 : d * l < m + 1 := Nat.lt_floor_add_one _
  set b : ℕ → ℝ := fun j => cf l j * (k * ρ)⁻¹ ^ (2 * j) with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j => mul_nonneg (cf_nonneg _ _) (by positivity)
  have hml : m ≤ l := by
    have : (m : ℝ) ≤ l := hm1.trans (mul_le_of_le_one_left (Nat.cast_nonneg l) hd1.le)
    exact_mod_cast this
  -- growth in one step
  have step : ∀ j, j < m → Λ * (((j : ℝ) + 1) * b j) ≤ ((j : ℝ) + 2) * b (j + 1) := by
    intro j hj
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
    have h1 : (j : ℝ) * (j + 1) ≤ d ^ 2 * (l * (l + 1)) := by
      have a1 : (j : ℝ) + 1 ≤ d * l := hjm.trans hm1
      have a2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have a3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have a4 : (j : ℝ) * (j + 1) ≤ (d * l) * (d * l) := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg d) a3]
    have h2 : ((l : ℝ) - j) * (l + j + 1) = l * (l + 1) - j * (j + 1) := by ring
    have h3 : (1 - d ^ 2) * (s ^ 2 * k ^ 2) ≤ ((l : ℝ) - j) * (l + j + 1) := by
      rw [h2]
      have : (1 - d ^ 2) * (s ^ 2 * k ^ 2) ≤ (1 - d ^ 2) * (l * (l + 1)) :=
        mul_le_mul_of_nonneg_left hl.le (by nlinarith)
      nlinarith
    have h4 : (j : ℝ) + 1 ≤ ((j : ℝ) + 2) * bt j := by
      unfold bt
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have h5 : b (j + 1) = b j * (bt j * ((((l : ℝ) - j) * (l + j + 1)) * (k * ρ)⁻¹ ^ 2)) := by
      simp only [hb]
      rw [cf_succ, show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]; ring
    have h6 : Λ ≤ (((l : ℝ) - j) * (l + j + 1)) * (k * ρ)⁻¹ ^ 2 := by
      calc Λ = (1 - d ^ 2) * (s ^ 2 * k ^ 2) * (k * ρ)⁻¹ ^ 2 := by rw [hΛd]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
    rw [h5]
    have h7 : ((j : ℝ) + 1) * Λ ≤ (((j : ℝ) + 2) * bt j) *
        ((((l : ℝ) - j) * (l + j + 1)) * (k * ρ)⁻¹ ^ 2) :=
      mul_le_mul h4 h6 hΛ0.le (by have := bt_nonneg j; positivity)
    have := mul_le_mul_of_nonneg_right h7 (hb0 j)
    linarith
  have grow : ∀ n i, i + n = m → Λ ^ n * (((i : ℝ) + 1) * b i) ≤ ((m : ℝ) + 1) * b m := by
    intro n
    induction n with
    | zero => intro i hi; simp only [add_zero] at hi; subst hi; simp
    | succ n ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have h2 := step i (by omega)
      push_cast at h1
      calc Λ ^ (n + 1) * (((i : ℝ) + 1) * b i) = Λ ^ n * (Λ * (((i : ℝ) + 1) * b i)) := by
            rw [pow_succ]; ring
        _ ≤ Λ ^ n * (((i : ℝ) + 2) * b (i + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Λ ^ n * (((i : ℝ) + 1 + 1) * b (i + 1)) := by ring_nf
        _ ≤ _ := h1
  set T := Fh l (k * ρ) with hT
  have hTb : T = ∑ j ∈ range (l + 1), b j := Fh_eq l hkρ.ne'
  have hbm : b m ≤ T := by
    rw [hTb]; exact single_le_sum (fun j _ => hb0 j) (mem_range.2 (by omega))
  have hT0 : 0 ≤ T := (hb0 m).trans hbm
  have ht2 : ∀ n, q ^ (4 * n) = t ^ n := fun n => by rw [pow_mul, hq4]
  -- bound for each term
  have term : ∀ j ∈ range (l + 1), cf l j * k⁻¹ ^ (2 * j) ≤
      (if j < m + 1 then ((m : ℝ) + 1) * (q ^ 2) ^ m * T else 0) + (q ^ 2) ^ m * b j := by
    intro j hj
    have e : cf l j * k⁻¹ ^ (2 * j) = b j * ρ ^ (2 * j) := by
      simp only [hb]
      rw [mul_assoc, ← mul_pow]; congr 2; field_simp
    rw [e]
    have hρt : ρ ≤ t := le_max_right _ _
    rcases le_or_gt m (2 * j) with h | h
    · have h1 : ρ ^ (2 * j) ≤ (q ^ 2) ^ m := by
        calc ρ ^ (2 * j) ≤ t ^ (2 * j) := pow_le_pow_left₀ hρ.le hρt _
          _ = q ^ (4 * (2 * j)) := (ht2 _).symm
          _ ≤ q ^ (2 * m) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
          _ = (q ^ 2) ^ m := pow_mul _ _ _
      have h2 : b j * ρ ^ (2 * j) ≤ (q ^ 2) ^ m * b j := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 (hb0 j)
      have h3 : 0 ≤ (if j < m + 1 then ((m : ℝ) + 1) * (q ^ 2) ^ m * T else 0) := by
        split_ifs
        · positivity
        · exact le_rfl
      linarith
    · rw [if_pos (by omega)]
      have h1 := grow (m - j) j (by omega)
      have hΛt : Λ⁻¹ ≤ t := le_max_left _ _
      have h2 : b j ≤ Λ⁻¹ ^ (m - j) * (((m : ℝ) + 1) * b m) := by
        rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        have : Λ ^ (m - j) * b j ≤ Λ ^ (m - j) * (((j : ℝ) + 1) * b j) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [hb0 j, (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
        linarith
      have h3 : Λ⁻¹ ^ (m - j) ≤ (q ^ 2) ^ m := by
        calc Λ⁻¹ ^ (m - j) ≤ t ^ (m - j) := pow_le_pow_left₀ (by positivity) hΛt _
          _ = q ^ (4 * (m - j)) := (ht2 _).symm
          _ ≤ q ^ (2 * m) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
          _ = (q ^ 2) ^ m := pow_mul _ _ _
      have h4 : b j ≤ ((m : ℝ) + 1) * (q ^ 2) ^ m * T := by
        calc b j ≤ Λ⁻¹ ^ (m - j) * (((m : ℝ) + 1) * b m) := h2
          _ ≤ (q ^ 2) ^ m * (((m : ℝ) + 1) * T) := by
              refine mul_le_mul h3 (mul_le_mul_of_nonneg_left hbm (by positivity))
                (mul_nonneg (by positivity) (hb0 m)) (by positivity)
          _ = _ := by ring
      have h5 : ρ ^ (2 * j) ≤ 1 := pow_le_one₀ hρ.le hρ1.le
      have h6 : b j * ρ ^ (2 * j) ≤ b j := mul_le_of_le_one_right (hb0 j) h5
      have h7 : 0 ≤ (q ^ 2) ^ m * b j := mul_nonneg (by positivity) (hb0 j)
      linarith
  have total : Fh l k ≤ 2 * (((m : ℝ) + 1) ^ 2 * (q ^ 2) ^ m) * T := by
    rw [Fh_eq l hk.ne']
    refine (sum_le_sum term).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← hTb, ← sum_filter]
    have h1 : ∑ _j ∈ (range (l + 1)).filter (fun j => j < m + 1), ((m : ℝ) + 1) * (q ^ 2) ^ m * T =
        ((m : ℝ) + 1) * (((m : ℝ) + 1) * (q ^ 2) ^ m * T) := by
      have : (range (l + 1)).filter (fun j => j < m + 1) = range (m + 1) := by
        ext j; simp only [mem_filter, mem_range]; omega
      rw [this, sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    rw [h1]
    have h2 : (q ^ 2) ^ m * T ≤ ((m : ℝ) + 1) ^ 2 * ((q ^ 2) ^ m * T) := by
      refine le_mul_of_one_le_left (by positivity) ?_
      nlinarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    nlinarith
  refine total.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ hT0
  have h8 : q ^ m ≤ q⁻¹ * θ ^ l := by
    have : θ ^ l = q ^ (d * l : ℝ) := by
      rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    rw [this, ← Real.rpow_natCast q m, ← Real.rpow_neg_one, ← Real.rpow_add hq0]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (by linarith)
  calc 2 * (((m : ℝ) + 1) ^ 2 * (q ^ 2) ^ m) ≤ 2 * (C * q ^ m) := by linarith [hCm m]
    _ ≤ 2 * (C * (q⁻¹ * θ ^ l)) := by gcongr
    _ = _ := by ring

end PaperVerify.IM3

#print axioms PaperVerify.IM3.hankel_low
#print axioms PaperVerify.IM3.hankel_high
