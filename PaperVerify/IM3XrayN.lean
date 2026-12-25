import PaperVerify.IM3X2P
import PaperVerify.IM3Cls

/-!
# The new ray estimate: (X1), (X2) and interpolation

`xray_new`: there is `ε₀` (independent of `a`) such that for every `a ∈ (0,1)`, with `P = ‖n₁ − n₂‖_{L²(Ω)}^a`, there
are `C, k₀, p₀` such that for `k ≥ k₀` and `β ∈ 𝒫`:
* if `P ≤ p₀` and `kδ ≤ ε₀`, then `|X_{n₁}(n₁−n₂)(β)| ≤ C(δ + k^{−3/2} + k⁻¹P + P²)` (from (X1));
* unconditionally `|X_{n₁}(n₁−n₂)(β)| ≤ C(δ + kP² + k^{−1/4}P)` (from (X2) with `s = k^{−5/4}/(b₁P)`, where
  `n₁ + s(n₂ − n₁)` is in the enlarged class `ext 𝒩 b`).

`k^{−3/2}` is written as `k⁻¹(√k)⁻¹` and `k^{−1/4}` as `(√√k)⁻¹`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

lemma L2Omega_swap (f g : E3 → ℝ) : L2Omega (f - g) = L2Omega (g - f) := by
  unfold L2Omega
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
  ring

lemma Xr_swap (n f g : E3 → ℝ) (a b : E3) : |Xr n (f - g) a b| = |Xr n (g - f) a b| := by
  have e : (f - g) = fun x => (-1) * (g - f) x := funext fun x => by
    simp only [Pi.sub_apply]; ring
  rw [e, Xr_smul, neg_one_mul, abs_neg]

lemma CjBound.smul {j : ℕ} {f : E3 → ℝ} {M : ℝ} (h : CjBound j f M) (hf : ContDiff ℝ ∞ f)
    {s : ℝ} (hs : 0 ≤ s) : CjBound j (fun x => s * f x) (s * M) := fun i hi x => by
  have e : (fun x => s * f x) = fun x => s • f x := rfl
  rw [e, iteratedFDeriv_const_smul_apply' (hf.of_le (by exact_mod_cast le_top)).contDiffAt,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (h i hi x) hs

set_option maxHeartbeats 1600000 in
theorem xray_new (𝒩 : CausticClass) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a : ℝ, 0 < a → a < 1 →
    ∃ C k₀ p₀ : ℝ, 0 < C ∧ 1 ≤ k₀ ∧ 0 < p₀ ∧ ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ k : ℝ, k₀ ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n₁ k Gs₁ →
    IsScatGreen 𝒩.r₀ n₂ k Gs₂ → ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ →
    ∀ P : ℝ, P = L2Omega (n₁ - n₂) ^ a → ∀ β ∈ Pset 𝒩.r₀,
    (P ≤ p₀ → k * δ ≤ ε₀ → |Xr n₁ (n₁ - n₂) β.1 (wm β)| ≤
      C * (δ + k⁻¹ * (Real.sqrt k)⁻¹ + k⁻¹ * P + P ^ 2)) ∧
    |Xr n₁ (n₁ - n₂) β.1 (wm β)| ≤ C * (δ + k * P ^ 2 + (Real.sqrt (Real.sqrt k))⁻¹ * P) := by
  obtain ⟨C1, ε1, hC1, hε1, H1⟩ := X1_P 𝒩
  refine ⟨ε1 / 3, by positivity, fun a ha0 ha1 => ?_⟩
  have hI := interp 𝒩
  choose B HB using fun j : ℕ => hI j (1 - a) (by linarith) (by linarith)
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun j => |B j| + 1 := ⟨_, rfl⟩
  have hbj : ∀ j, b j = |B j| + 1 := fun j => by rw [hb]
  have hb1 : ∀ j, 1 ≤ b j := fun j => by rw [hbj]; linarith [abs_nonneg (B j)]
  have hbnn : ∀ j, 0 ≤ b j := fun j => by linarith [hb1 j]
  obtain ⟨C2, ε2, hC2, hε2, H2⟩ := X2_P (ext 𝒩 b)
  obtain ⟨εe, hεe, He⟩ := mem_ext_add 𝒩
  have hb10 : 0 < b 1 := lt_of_lt_of_le one_pos (hb1 1)
  have hb20 : 0 < b 2 := lt_of_lt_of_le one_pos (hb1 2)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (b 1 + b 2) / b 1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hb10]; linarith
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (min εe (ε2 / (r + 2))) (ε1 / 3) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]; exact lt_min (lt_min hεe (by positivity)) (by positivity)
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = b 1 + b 2 + b 1 ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = 2 * b 1 ^ 2 + (3 + r) * b 1 + 1 := ⟨_, rfl⟩
  have hK10 : 0 < K1 := by rw [hK1]; positivity
  have hK20 : 0 < K2 := by rw [hK2]; positivity
  refine ⟨C1 * K1 + C2 * K2, max 1 (η⁻¹ ^ 4), ε1 / (3 * (b 1 + b 2)), by positivity,
    le_max_left _ _, by positivity, ?_⟩
  intro n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ P hP β hβ
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < k := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (Real.sqrt (Real.sqrt k))⁻¹ := ⟨_, rfl⟩
  have hsk1 : 1 ≤ Real.sqrt k := by rw [Real.one_le_sqrt]; exact hk1
  have hssk1 : 1 ≤ Real.sqrt (Real.sqrt k) := by rw [Real.one_le_sqrt]; exact hsk1
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by rw [hq]; exact inv_le_one_of_one_le₀ hssk1
  have hq2 : q ^ 2 = (Real.sqrt k)⁻¹ := by rw [hq, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg k)]
  have hq4 : q ^ 4 = k⁻¹ := by
    have : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [this, hq2, inv_pow, Real.sq_sqrt hk0.le]
  have hqq : q ^ 2 ≤ q := by nlinarith
  have hkq : k⁻¹ ≤ q := by
    rw [← hq4]
    have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    nlinarith [sq_nonneg q]
  have hqη : q ≤ η := by
    have h1 : η⁻¹ ^ 4 ≤ k := (le_max_right _ _).trans hk
    have h2 : k⁻¹ ≤ η ^ 4 := by
      have h3 : (0 : ℝ) < η⁻¹ ^ 4 := by positivity
      have := inv_anti₀ h3 h1
      rwa [inv_pow, inv_inv] at this
    rw [← hq4] at h2
    by_contra hc
    push Not at hc
    have := pow_lt_pow_left₀ hc hη0.le (by norm_num : 4 ≠ 0)
    linarith
  have hφ0 : 0 ≤ L2Omega (n₁ - n₂) := L2Omega_nonneg _
  have hP0 : 0 ≤ P := by rw [hP]; exact Real.rpow_nonneg hφ0 _
  have hcj : ∀ j, CjBound j (n₂ - n₁) (b j * P) := fun j i hi x => by
    have h := HB j n₂ n₁ h₂ h₁ i hi x
    rw [sub_sub_cancel, L2Omega_swap n₂ n₁, ← hP] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hP0)
    rw [hbj]; linarith [le_abs_self (B j)]
  have c1 : CjBound 1 (n₂ - n₁) (b 1 * P) := hcj 1
  have c2 : CjBound 2 (n₂ - n₁) ((b 1 + b 2) * P) := fun i hi x =>
    (hcj 2 i hi x).trans (mul_le_mul_of_nonneg_right (by linarith) hP0)
  have hA0 : ∀ x, |n₂ x - n₁ x| ≤ b 1 * P := fun x => c1.abs_le x
  rw [Xr_swap n₁ n₁ n₂]
  obtain ⟨Xv, hXv⟩ : ∃ Xv : ℝ, Xv = |Xr n₁ (n₂ - n₁) β.1 (wm β)| := ⟨_, rfl⟩
  rw [← hXv, ← hq]
  have hX0 : 0 ≤ Xv := by rw [hXv]; exact abs_nonneg _
  have hki : 0 < k⁻¹ := by positivity
  constructor
  · intro hp hkδ
    have hA2 : (b 1 + b 2) * P ≤ ε1 / 3 := by
      have := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ b 1 + b 2)
      have e : (b 1 + b 2) * (ε1 / (3 * (b 1 + b 2))) = ε1 / 3 := by field_simp
      linarith
    have hsq : (Real.sqrt k)⁻¹ ≤ ε1 / 3 := by
      rw [← hq2]
      have hh : η ≤ ε1 / 3 := by rw [hη]; exact min_le_right _ _
      linarith
    have h := H1 n₁ n₂ h₁ h₂ k hk1 Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ (b 1 * P) ((b 1 + b 2) * P) c1 c2
      (mul_le_mul_of_nonneg_right (by linarith) hP0) (by linarith) β hβ
    rw [← hXv] at h
    have hsi : 0 < (Real.sqrt k)⁻¹ := by positivity
    obtain ⟨t1, ht1⟩ : ∃ t1 : ℝ, t1 = k⁻¹ * (Real.sqrt k)⁻¹ := ⟨_, rfl⟩
    obtain ⟨t2, ht2⟩ : ∃ t2 : ℝ, t2 = k⁻¹ * P := ⟨_, rfl⟩
    have ht10 : 0 ≤ t1 := by rw [ht1]; positivity
    have ht20 : 0 ≤ t2 := by rw [ht2]; positivity
    have e : C1 * (δ + k⁻¹ * ((Real.sqrt k)⁻¹ + (b 1 + b 2) * P) + (b 1 * P) ^ 2) =
        C1 * (δ + t1 + (b 1 + b 2) * t2 + b 1 ^ 2 * P ^ 2) := by rw [ht1, ht2]; ring
    rw [e] at h
    rw [← ht1, ← ht2]
    have hS : 0 ≤ δ + t1 + t2 + P ^ 2 := by positivity
    have h5 : δ + t1 + (b 1 + b 2) * t2 + b 1 ^ 2 * P ^ 2 ≤ K1 * (δ + t1 + t2 + P ^ 2) := by
      have m1 := mul_nonneg (show 0 ≤ b 1 + b 2 + b 1 ^ 2 by positivity) (add_nonneg hδ0 ht10)
      have m2 := mul_nonneg (show 0 ≤ b 1 ^ 2 + 1 by positivity) ht20
      have m3 := mul_nonneg (show 0 ≤ b 1 + b 2 + 1 by positivity) (sq_nonneg P)
      rw [hK1]
      linarith
    have h6 := h.trans (mul_le_mul_of_nonneg_left h5 hC1.le)
    have h7 : 0 ≤ C2 * K2 * (δ + t1 + t2 + P ^ 2) := by positivity
    linarith
  · have hS2 : 0 ≤ δ + k * P ^ 2 + q * P := by positivity
    by_cases hPz : P = 0
    · have hz : ∀ x, n₂ x - n₁ x = 0 := fun x => by
        have := hA0 x
        rw [hPz, mul_zero] at this
        exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
      have e : (n₂ - n₁) = fun x => 0 * (n₂ - n₁) x := funext fun x => by
        show n₂ x - n₁ x = 0 * (n₂ x - n₁ x)
        rw [hz x, mul_zero]
      have hXz : Xv = 0 := by rw [hXv, e, Xr_smul, zero_mul, abs_zero]
      rw [hXz]
      positivity
    · have hPp : 0 < P := lt_of_le_of_ne hP0 (Ne.symm hPz)
      obtain ⟨s, hs⟩ : ∃ s : ℝ, s = q / (k * (b 1 * P)) := ⟨_, rfl⟩
      have hs0 : 0 < s := by rw [hs]; positivity
      obtain ⟨w, hw⟩ : ∃ w : ℝ, w = q / k := ⟨_, rfl⟩
      have hw0 : 0 ≤ w := by rw [hw]; positivity
      have es : s * (b 1 * P) = w := by rw [hs, hw]; field_simp
      have hwq : w ≤ q := by rw [hw]; exact div_le_self hq0.le hk1
      have kw : k * w = q := by rw [hw]; field_simp
      have wk : k⁻¹ * q = w := by rw [hw]; ring
      have hsf : ContDiff ℝ ∞ (n₂ - n₁) := h₂.1.sub h₁.1
      have hg : ∀ j, CjBound j (fun x => s * (n₂ x - n₁ x)) (b j) := fun j i hi x => by
        have h := ((hcj j).smul hsf hs0.le) i hi x
        refine h.trans ?_
        have e : s * (b j * P) = w * (b j / b 1) := by rw [hs, hw]; field_simp
        rw [e]
        have h1 : w ≤ 1 := hwq.trans hq1
        have h2 : b j / b 1 ≤ b j := div_le_self (hbnn j) (hb1 1)
        have h3 : 0 ≤ b j / b 1 := div_nonneg (hbnn j) hb10.le
        have := mul_le_mul_of_nonneg_right h1 h3
        linarith
      have hg1 : CjBound 1 (fun x => s * (n₂ x - n₁ x)) w := by
        have h := c1.smul hsf hs0.le
        rw [es] at h
        exact h
      have hmem : (ext 𝒩 b).mem (fun x => n₁ x + s * (n₂ x - n₁ x)) :=
        He b n₁ n₂ h₁ h₂ s hg w hg1 (hwq.trans (hqη.trans (by
          rw [hη]; exact (min_le_left _ _).trans (min_le_left _ _))))
      have m1 := mem_ext_self hbnn h₁
      have m2 := mem_ext_self hbnn h₂
      obtain ⟨ns, hns⟩ : ∃ ns : E3 → ℝ, ns = fun x => n₁ x + s * (n₂ x - n₁ x) := ⟨_, rfl⟩
      rw [← hns] at hmem
      have hnsx : ∀ x, ns x = n₁ x + s * (n₂ x - n₁ x) := fun x => by rw [hns]
      have ed : (ns - n₁) = fun x => s * (n₂ x - n₁ x) := funext fun x => by
        show ns x - n₁ x = _
        rw [hnsx x]; ring
      have d1 : CjBound 1 (ns - n₁) w := by rw [ed]; exact hg1
      have d2 : CjBound 2 (ns - n₁) (r * w) := by
        rw [ed]
        have h := c2.smul hsf hs0.le
        have e : s * ((b 1 + b 2) * P) = r * w := by rw [hs, hr, hw]; field_simp
        rw [e] at h
        exact h
      have hB12 : w ≤ r * w := by
        have := mul_le_mul_of_nonneg_right hr1 hw0
        linarith
      have hsm : r * w + (Real.sqrt k)⁻¹ + k * w ≤ ε2 := by
        rw [kw, ← hq2]
        have h2 : r * w ≤ r * q := mul_le_mul_of_nonneg_left hwq hr0.le
        have h3 : q ≤ ε2 / (r + 2) := hqη.trans (by
          rw [hη]; exact (min_le_left _ _).trans (min_le_right _ _))
        have h4 : (r + 2) * q ≤ ε2 := by
          rw [le_div_iff₀ (by positivity)] at h3; linarith
        linarith
      have h := H2 n₁ n₂ ns m1 m2 hmem s hs0 hnsx k hk1 Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ (b 1 * P) hA0
        w (r * w) d1 d2 hB12 hsm β hβ
      rw [← hXv, ← hq2] at h
      have ha : |s ^ 2 - s| ≤ s ^ 2 + s := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
      have hu0 : 0 ≤ b 1 * P := by positivity
      have tc : |s ^ 2 - s| * (b 1 * P) ^ 2 ≤ s * (b 1 * (q * P)) + s * (b 1 ^ 2 * (k * P ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg (b 1 * P))
        have e1 : (s ^ 2 + s) * (b 1 * P) ^ 2 = s * (s * (b 1 * P) * (b 1 * P)) +
            s * (b 1 * P) ^ 2 := by ring
        rw [e1, es] at h1
        have h2 : w * (b 1 * P) ≤ q * (b 1 * P) := mul_le_mul_of_nonneg_right hwq hu0
        have h3 : (b 1 * P) ^ 2 ≤ b 1 ^ 2 * (k * P ^ 2) := by
          have := mul_nonneg (by positivity : 0 ≤ b 1 ^ 2 * P ^ 2) (sub_nonneg.2 hk1)
          linarith
        have h4 := mul_le_mul_of_nonneg_left h2 hs0.le
        have h5 := mul_le_mul_of_nonneg_left h3 hs0.le
        linarith
      have fd : k * w ^ 2 = s * (b 1 * (q * P)) := by
        have : k * w ^ 2 = (k * w) * w := by ring
        rw [this, kw, ← es]; ring
      have fe : k⁻¹ * q ^ 2 = s * (b 1 * (q * P)) := by
        have : k⁻¹ * q ^ 2 = (k⁻¹ * q) * q := by ring
        rw [this, wk, ← es]; ring
      have ff : k⁻¹ * (r * w) ≤ s * (r * (b 1 * (q * P))) := by
        have h1 := mul_le_mul_of_nonneg_left hkq (mul_nonneg hr0.le hw0)
        have e : r * w * q = s * (r * (b 1 * (q * P))) := by rw [← es]; ring
        linarith
      obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = δ + 2 * b 1 ^ 2 * (k * P ^ 2) + (3 + r) * (b 1 * (q * P)) :=
        ⟨_, rfl⟩
      have hin : s * δ + s * k * (b 1 * P) ^ 2 + |s ^ 2 - s| * (b 1 * P) ^ 2 + k * w ^ 2 +
          k⁻¹ * (q ^ 2 + r * w) ≤ s * Q := by
        have e0 : k⁻¹ * (q ^ 2 + r * w) = k⁻¹ * q ^ 2 + k⁻¹ * (r * w) := by ring
        rw [e0, fd, fe, hQ]
        have tb : s * k * (b 1 * P) ^ 2 = s * (b 1 ^ 2 * (k * P ^ 2)) := by ring
        rw [tb]
        linarith
      have h8 := h.trans (mul_le_mul_of_nonneg_left hin hC2.le)
      have h9 : s * Xv ≤ s * (C2 * Q) := by
        have : C2 * (s * Q) = s * (C2 * Q) := by ring
        linarith
      have h10 : Xv ≤ C2 * Q := le_of_mul_le_mul_left h9 hs0
      have h11 : Q ≤ K2 * (δ + k * P ^ 2 + q * P) := by
        have m1 := mul_nonneg (show 0 ≤ 2 * b 1 ^ 2 + (3 + r) * b 1 by positivity) hδ0
        have m2 := mul_nonneg (show 0 ≤ (3 + r) * b 1 + 1 by positivity)
          (show 0 ≤ k * P ^ 2 by positivity)
        have m3 := mul_nonneg (show 0 ≤ 2 * b 1 ^ 2 + 1 by positivity)
          (show 0 ≤ q * P by positivity)
        rw [hQ, hK2]
        linarith
      have h12 := h10.trans (mul_le_mul_of_nonneg_left h11 hC2.le)
      have h13 : 0 ≤ C1 * K1 * (δ + k * P ^ 2 + q * P) := by positivity
      linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.xray_new
