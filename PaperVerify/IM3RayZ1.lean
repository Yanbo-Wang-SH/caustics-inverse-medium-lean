import PaperVerify.IM3Cls2
import PaperVerify.IM3XrayN

/-!
# Two pointwise estimates for (a)

* `ptA` (`φ ≥ k^{−5/4}`, from (X1)): with `g = k^{−1/8}` and `CjBound 1 (n₁−n₂) (Λφ)`,
  `|X_{n₁}(n₁−n₂)(β)| ≤ C(δ + φ(g² + Λg⁸ + b₂g⁵ + Λ²φ))`;
* `ptB` (fixed direction, from `X2h_P`): the sequence `c` (`c_j ≥ 0`) is fixed and the constant depends only on
  `𝒩` and `c`; `gs` is smooth and vanishes for `|x| ≥ r₀`, `Cg_j` are its derivative bounds, `s·Cg_j ≤ c_j`; then
  `s|X_{n₁} gs| ≤ C((s/t)(δ + kA₀² + A₀²) + sη + s²Cg₀² + k(sCg₁)² + k⁻¹(k^{−1/2} + s(Cg₁+Cg₂)))`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

lemma CjBound.swap {j : ℕ} {f g : E3 → ℝ} {M : ℝ} (h : CjBound j (f - g) M)
    (hs : ContDiff ℝ ∞ (f - g)) : CjBound j (g - f) M := fun i hi x => by
  have e : (g - f) = fun x => (-1 : ℝ) • (f - g) x := funext fun x => by
    simp only [Pi.sub_apply, smul_eq_mul]; ring
  rw [e, iteratedFDeriv_const_smul_apply' (hs.of_le (by exact_mod_cast le_top)).contDiffAt,
    norm_smul, norm_neg, norm_one, one_mul]
  exact h i hi x

set_option maxHeartbeats 1600000 in
theorem ptA (𝒩 : CausticClass) : ∃ C ε₀ b₂ : ℝ, 0 < C ∧ 0 < ε₀ ∧ 0 ≤ b₂ ∧ ∀ n₁ n₂, 𝒩.mem n₁ →
    𝒩.mem n₂ → ∀ k : ℝ, 1 ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n₁ k Gs₁ →
    IsScatGreen 𝒩.r₀ n₂ k Gs₂ → ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ →
    ∀ Λ φ : ℝ, φ = L2Omega (n₁ - n₂) → 0 < φ → CjBound 1 (n₁ - n₂) (Λ * φ) →
    ∀ g : ℝ, g = (Real.sqrt (Real.sqrt (Real.sqrt k)))⁻¹ → k * δ ≤ ε₀ → g ≤ ε₀ →
    Λ * φ + b₂ * φ ^ ((3 : ℝ) / 4) ≤ ε₀ → g ^ 10 ≤ φ → ∀ β ∈ Pset 𝒩.r₀,
    |Xr n₁ (n₁ - n₂) β.1 (wm β)| ≤
      C * (δ + φ * (g ^ 2 + Λ * g ^ 8 + b₂ * g ^ 5 + Λ ^ 2 * φ)) := by
  obtain ⟨C1, ε1, hC1, hε1, H1⟩ := X1_P 𝒩
  obtain ⟨B2, HB2⟩ := interp 𝒩 2 (1 / 4) (by norm_num) (by norm_num)
  refine ⟨C1, ε1 / 3, |B2|, hC1, by positivity, abs_nonneg _, ?_⟩
  intro n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ Λ φ hφ hφ0 c1 g hg hkδ hgε hsm hgφ β hβ
  have hk0 : 0 < k := by linarith
  have hsk1 : 1 ≤ Real.sqrt k := by rw [Real.one_le_sqrt]; exact hk
  have hssk1 : 1 ≤ Real.sqrt (Real.sqrt k) := by rw [Real.one_le_sqrt]; exact hsk1
  have hm1 : 1 ≤ Real.sqrt (Real.sqrt (Real.sqrt k)) := by rw [Real.one_le_sqrt]; exact hssk1
  have hg0 : 0 < g := by rw [hg]; positivity
  have hg1 : g ≤ 1 := by rw [hg]; exact inv_le_one_of_one_le₀ hm1
  have hg2 : g ^ 2 = (Real.sqrt (Real.sqrt k))⁻¹ := by
    rw [hg, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hg4 : g ^ 4 = (Real.sqrt k)⁻¹ := by
    have : g ^ 4 = (g ^ 2) ^ 2 := by ring
    rw [this, hg2, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hg8 : g ^ 8 = k⁻¹ := by
    have : g ^ 8 = (g ^ 4) ^ 2 := by ring
    rw [this, hg4, inv_pow, Real.sq_sqrt hk0.le]
  have hpw : ∀ i j : ℕ, i ≤ j → g ^ j ≤ g ^ i := fun i j hij =>
    pow_le_pow_of_le_one hg0.le hg1 hij
  have hg41 : g ^ 4 ≤ g := by simpa using hpw 1 4 (by norm_num)
  have hΛφ : 0 ≤ Λ * φ := (norm_nonneg _).trans (c1 0 (Nat.zero_le _) 0)
  have hΛ : 0 ≤ Λ := by
    by_contra hc
    push Not at hc
    nlinarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = φ ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; exact Real.rpow_nonneg hφ0.le _
  have hu4 : u ^ 4 = φ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hφ0.le]; norm_num
  have hu3 : u ^ 3 = φ ^ ((3 : ℝ) / 4) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hφ0.le]; norm_num
  rw [← hu3] at hsm
  have hgu : g ^ 3 ≤ u := by
    by_contra hc
    push Not at hc
    have h1 := pow_lt_pow_left₀ hc hu0 (by norm_num : 4 ≠ 0)
    have e : (g ^ 3) ^ 4 = g ^ 12 := by ring
    rw [hu4, e] at h1
    have := hpw 10 12 (by norm_num)
    linarith
  have hfs : ContDiff ℝ ∞ (n₁ - n₂) := h₁.1.sub h₂.1
  have c1' : CjBound 1 (n₂ - n₁) (Λ * φ) := c1.swap hfs
  have hb2 : 0 ≤ |B2| * u ^ 3 := by positivity
  have c2' : CjBound 2 (n₂ - n₁) (Λ * φ + |B2| * u ^ 3) := fun i hi x => by
    have h := HB2 n₂ n₁ h₂ h₁ i hi x
    rw [L2Omega_swap n₂ n₁, ← hφ, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, ← hu3] at h
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self B2) (by positivity : 0 ≤ u ^ 3)
    linarith
  have h := H1 n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ (Λ * φ) (Λ * φ + |B2| * u ^ 3) c1' c2'
    (by linarith) (by rw [← hg4]; linarith) β hβ
  rw [← Xr_swap n₁ n₁ n₂, ← hg8, ← hg4] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hC1.le)
  have t1 : g ^ 8 * g ^ 4 ≤ φ * g ^ 2 := by
    have e : g ^ 8 * g ^ 4 = g ^ 10 * g ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hgφ (by positivity)
  have t2 : g ^ 8 * (|B2| * u ^ 3) ≤ φ * (|B2| * g ^ 5) := by
    have h1 := mul_le_mul_of_nonneg_right hgu (by positivity : 0 ≤ u ^ 3)
    have e1 : u * u ^ 3 = φ := by rw [← hu4]; ring
    rw [e1] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |B2| * g ^ 5)
    have e2 : |B2| * g ^ 5 * (g ^ 3 * u ^ 3) = g ^ 8 * (|B2| * u ^ 3) := by ring
    linarith
  have e3 : δ + g ^ 8 * (g ^ 4 + (Λ * φ + |B2| * u ^ 3)) + (Λ * φ) ^ 2 =
      δ + g ^ 8 * g ^ 4 + φ * (Λ * g ^ 8) + g ^ 8 * (|B2| * u ^ 3) + φ * (Λ ^ 2 * φ) := by ring
  rw [e3]
  have e4 : δ + φ * (g ^ 2 + Λ * g ^ 8 + |B2| * g ^ 5 + Λ ^ 2 * φ) =
      δ + φ * g ^ 2 + φ * (Λ * g ^ 8) + φ * (|B2| * g ^ 5) + φ * (Λ ^ 2 * φ) := by ring
  rw [e4]
  linarith

set_option maxHeartbeats 1600000 in
theorem ptB (𝒩 : CausticClass) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) : ∃ C εB : ℝ, 0 < C ∧ 0 < εB ∧
    ∀ n₁ n₂, 𝒩.mem n₁ → 𝒩.mem n₂ → ∀ gs : E3 → ℝ, ContDiff ℝ ∞ gs →
    (∀ x, 𝒩.r₀ ≤ ‖x‖ → gs x = 0) → ∀ Cg : ℕ → ℝ, (∀ j, CjBound j gs (Cg j)) →
    ∀ s : ℝ, 0 < s → (∀ j, s * Cg j ≤ c j) → ∀ k : ℝ, 1 ≤ k →
    ∀ Gs₁ Gs₂ : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n₁ k Gs₁ → IsScatGreen 𝒩.r₀ n₂ k Gs₂ →
    ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ → ∀ t : ℝ, 0 < t →
    ∀ A₀ : ℝ, (∀ x, |n₂ x - n₁ x| ≤ A₀) → ∀ η : ℝ, (∀ x, |gs x - (n₂ x - n₁ x) / t| ≤ η) →
    s * (Cg 1 + Cg 2) + (Real.sqrt k)⁻¹ + k * (s * Cg 1) ≤ εB → ∀ β ∈ Pset 𝒩.r₀,
    s * |Xr n₁ gs β.1 (wm β)| ≤ C * (s / t * (δ + k * A₀ ^ 2 + A₀ ^ 2) + s * η +
      s ^ 2 * Cg 0 ^ 2 + k * (s * Cg 1) ^ 2 + k⁻¹ * ((Real.sqrt k)⁻¹ + s * (Cg 1 + Cg 2))) := by
  obtain ⟨C2, ε2, hC2, hε2, H2⟩ := X2h_P (ext 𝒩 c)
  obtain ⟨εe, hεe, He⟩ := mem_ext_pert 𝒩
  refine ⟨C2, min ε2 εe, hC2, lt_min hε2 hεe, ?_⟩
  intro n₁ n₂ h₁ h₂ gs hgs hg0 Cg hCg s hs0 hsc k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ t ht0 A₀ hA η hη
    hsm β hβ
  have hk0 : 0 < k := by linarith
  have hCg0 : ∀ j, 0 ≤ Cg j := fun j => (norm_nonneg _).trans (hCg j 0 (Nat.zero_le _) 0)
  have hsi : 0 < (Real.sqrt k)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hk0)
  have hs1 : 0 ≤ s * Cg 1 := mul_nonneg hs0.le (hCg0 1)
  have hs2 : 0 ≤ s * Cg 2 := mul_nonneg hs0.le (hCg0 2)
  have hks : s * Cg 1 ≤ k * (s * Cg 1) := by nlinarith
  obtain ⟨p, hp⟩ : ∃ p : E3 → ℝ, p = fun x => s * gs x := ⟨_, rfl⟩
  have hpx : ∀ x, p x = s * gs x := fun x => by rw [hp]
  have hps : ContDiff ℝ ∞ p := by rw [hp]; exact contDiff_const.mul hgs
  have hp0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → p x = 0 := fun x hx => by rw [hpx, hg0 x hx, mul_zero]
  have hpc : ∀ j, CjBound j p (s * Cg j) := fun j => by rw [hp]; exact (hCg j).smul hgs hs0.le
  have hpc' : ∀ j, CjBound j p (c j) := fun j i hi x => (hpc j i hi x).trans (hsc j)
  have hmem : (ext 𝒩 c).mem (fun x => n₁ x + p x) :=
    He c n₁ p h₁ hps hp0 hpc' (s * Cg 1) (hpc 1)
      (by have := min_le_right ε2 εe; linarith)
  have m1 := mem_ext_self hc h₁
  have m2 := mem_ext_self hc h₂
  obtain ⟨ns, hns⟩ : ∃ ns : E3 → ℝ, ns = fun x => n₁ x + p x := ⟨_, rfl⟩
  rw [← hns] at hmem
  have hnsx : ∀ x, ns x = n₁ x + s * gs x := fun x => by rw [hns, ← hpx]
  have ed : (ns - n₁) = p := funext fun x => by
    show ns x - n₁ x = p x
    rw [hnsx x, hpx]; ring
  have d1 : CjBound 1 (ns - n₁) (s * Cg 1) := by rw [ed]; exact hpc 1
  have d2 : CjBound 2 (ns - n₁) (s * (Cg 1 + Cg 2)) := by
    rw [ed]
    intro i hi x
    have := hpc 2 i hi x
    rw [mul_add]
    linarith
  have hH : ∀ x, |gs x| ≤ Cg 0 := fun x => (hCg 0).abs_le x
  exact H2 n₁ n₂ ns m1 m2 hmem gs s hs0 hnsx t ht0 k hk Gs₁ Gs₂ g₁ g₂ δ hδ0 hδ A₀ hA (Cg 0) hH
    η hη (s * Cg 1) (s * (Cg 1 + Cg 2)) d1 d2 (by rw [mul_add]; linarith)
    (hsm.trans (min_le_left _ _)) β hβ

end PaperVerify.IM3

#print axioms PaperVerify.IM3.ptA
#print axioms PaperVerify.IM3.ptB
