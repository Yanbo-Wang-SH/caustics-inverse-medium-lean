import PaperVerify.IM3Defs
import PaperVerify.ThreeDCaustic

/-!
# Assembly of Theorem 2.2 (b) (conditional version)

`cmainB_of`: derives `CmainB 𝒩 ε₁` from the four statements below ("Proof of Theorem 2.2(b)" in the
paper). `X n₁ n₂` stands for `sup_𝒫 |X₁f|`; here it is an arbitrary nonnegative functional.

* `Small`: (eq:small), the conclusion of Proposition 4.4 (statement of the paper, hypothesis here);
* `Xray`: (eq:xray), the conclusion of Lemma 4.5 (statement of the paper, hypothesis here);
* `Lin`: the conclusion of Proposition 4.10 (statement of the paper, hypothesis here);
* `Interp`: `‖f‖_{C^j} ≤ C φ^{1−θ'}` (standard Sobolev embedding and interpolation; proved in
  `IM3Interp`).
-/

open Real

namespace PaperVerify.IM3

variable (𝒩 : CausticClass)

/-- (eq:small) -/
def Small (ε₁ : ℝ) : Prop := ∃ (κ : ℝ → ℝ) (k₀ : ℝ), Filter.Tendsto κ Filter.atTop (nhds 0) ∧
  ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ → ∀ k : ℝ, k₀ ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ,
    IsScatGreen 𝒩.r₀ n₁ k Gs₁ → IsScatGreen 𝒩.r₀ n₂ k Gs₂ →
    ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ → k * δ ≤ ε₁ → L2Omega (n₁ - n₂) ≤ κ k

/-- (eq:xray) with `m'' = 35`; `A₁, A₂, A₃₅` are any upper bounds of the `C¹, C², C³⁵` norms of `f` -/
def Xray (X : (E3 → ℝ) → (E3 → ℝ) → ℝ) (ε₁ : ℝ) : Prop := ∃ C k₀ : ℝ,
  ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ → ∀ k : ℝ, k₀ ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ,
    IsScatGreen 𝒩.r₀ n₁ k Gs₁ → IsScatGreen 𝒩.r₀ n₂ k Gs₂ →
    ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ → k * δ ≤ ε₁ →
    ∀ A₁ A₂ A₃₅ : ℝ, CjBound 1 (n₁ - n₂) A₁ → CjBound 2 (n₁ - n₂) A₂ →
      CjBound 35 (n₁ - n₂) A₃₅ →
      X n₁ n₂ ≤ C * (δ + k⁻¹ * A₂ + k ^ (-(3 / 2) : ℝ) * A₃₅ + A₁ ^ 2)

/-- Proposition 4.10 (prop:lin); `Ns = N_*` -/
def Lin (X : (E3 → ℝ) → (E3 → ℝ) → ℝ) (Ns : ℕ) : Prop := ∀ N₂ : ℕ, Ns + 1 < N₂ →
  ∃ C : ℝ, ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ → ∀ A : ℝ, CjBound N₂ (n₁ - n₂) A →
    L2Omega (n₁ - n₂) ≤ C * X n₁ n₂ ^ (1 - ((Ns : ℝ) + 1) / N₂) * A ^ (((Ns : ℝ) + 1) / N₂)

/-- Sobolev embedding and interpolation -/
def Interp : Prop := ∀ (j : ℕ) (θ : ℝ), 0 < θ → θ < 1 → ∃ C : ℝ, ∀ n₁ n₂ : E3 → ℝ,
  𝒩.mem n₁ → 𝒩.mem n₂ → CjBound j (n₁ - n₂) (C * L2Omega (n₁ - n₂) ^ (1 - θ))

lemma L2Omega_nonneg (f : E3 → ℝ) : 0 ≤ L2Omega f := Real.sqrt_nonneg _

/-- Uniform bound for the difference of two media of the class -/
lemma CausticClass.diff_bound (𝒩 : CausticClass) (j : ℕ) {n₁ n₂ : E3 → ℝ} (h₁ : 𝒩.mem n₁)
    (h₂ : 𝒩.mem n₂) : CjBound j (n₁ - n₂) (2 * 𝒩.M j) := fun i hi x => by
  have c₁ : ContDiff ℝ i n₁ := h₁.1.of_le (by exact_mod_cast le_top)
  have c₂ : ContDiff ℝ i n₂ := h₂.1.of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_sub_apply c₁.contDiffAt c₂.contDiffAt]
  have a₁ := h₁.2.2.2.1 j i hi x
  have a₂ := h₂.2.2.2.1 j i hi x
  calc _ ≤ ‖iteratedFDeriv ℝ i n₁ x‖ + ‖iteratedFDeriv ℝ i n₂ x‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- Subadditivity for three terms -/
lemma rpow_add3_le {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : (a + b + c) ^ s ≤ a ^ s + b ^ s + c ^ s :=
  (Real.rpow_add_le_add_rpow (add_nonneg ha hb) hc hs0 hs1).trans
    (by linarith [Real.rpow_add_le_add_rpow ha hb hs0 hs1])

/-- Choice of the exponents: given `ϑ, σ`, take `N₂` large and `θ'` small -/
lemma exponents (Ns : ℕ) {ϑ σ : ℝ} (hϑ0 : 0 < ϑ) (hσ : 0 < σ) :
    ∃ (N₂ : ℕ) (θ' : ℝ), Ns + 1 < N₂ ∧ 0 < θ' ∧ θ' < 1 ∧
      ((Ns : ℝ) + 1) / N₂ ≤ ϑ ∧ 0 < ((Ns : ℝ) + 1) / N₂ ∧ ((Ns : ℝ) + 1) / N₂ < 1 ∧
      1 / 2 < (1 - ((Ns : ℝ) + 1) / N₂) * (1 - θ') ∧
      σ * (((Ns : ℝ) + 1) / N₂ + θ' - ((Ns : ℝ) + 1) / N₂ * θ') ≤ 1 - ((Ns : ℝ) + 1) / N₂ := by
  set η : ℝ := min (min ϑ (1 / 8)) (1 / (4 * (σ + 1))) with hη
  have hη0 : 0 < η := by positivity
  have h1 : η ≤ ϑ := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : η ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : η * (4 * (σ + 1)) ≤ 1 := by
    have : η ≤ 1 / (4 * (σ + 1)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨N, hN⟩ := exists_nat_gt (((Ns : ℝ) + 1) / η)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  set θ := ((Ns : ℝ) + 1) / N with hθ
  have hθ0 : 0 < θ := by positivity
  have hθη : θ < η := by
    rw [hθ, div_lt_iff₀ hN0]; rwa [div_lt_iff₀ hη0, mul_comm] at hN
  have hθ1 : θ < 1 := by linarith
  refine ⟨N, η, ?_, hη0, by linarith, hθη.le.trans h1, hθ0, hθ1, by nlinarith, ?_⟩
  · have : (Ns : ℝ) + 1 < N := by rwa [hθ, div_lt_one hN0] at hθ1
    exact_mod_cast this
  · have h4 : θ + η - θ * η ≤ 2 * η := by nlinarith
    have h5 : σ * (θ + η - θ * η) ≤ σ * (2 * η) := mul_le_mul_of_nonneg_left h4 hσ.le
    nlinarith

/-- The scalar part -/
lemma scalar_b {φ δ k s a D B σ ϑ θ' : ℝ} (hφ : 0 ≤ φ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hk : 1 ≤ k)
    (hs0 : 0 < s) (hs1 : s < 1) (ha0 : 0 < a) (ha1 : a < 1) (hD : 0 ≤ D) (hB : 0 ≤ B)
    (hsϑ : 1 - ϑ ≤ s) (hp : 1 < 2 * a * s)
    (hσ : σ * (1 - a * s) ≤ s)
    (hmain : φ ≤ D * (B * (δ + k⁻¹ * φ ^ a + (φ ^ a) ^ 2)) ^ s)
    (hsmall : D * B ^ s * φ ^ (2 * a * s - 1) ≤ 1 / 4) :
    φ ≤ (2 * (D * B ^ s) + 2 * ((1 - a * s) *
      (D * B ^ s * (4 * (a * s)) ^ (a * s)) ^ (1 / (1 - a * s)))) * (δ ^ (1 - ϑ) + k ^ (-σ)) := by
  have hk0 : 0 < k := by linarith
  set E := D * B ^ s with hE
  have hE0 : 0 ≤ E := mul_nonneg hD (rpow_nonneg hB _)
  have hq0 : 0 < a * s := by positivity
  have hq1 : a * s < 1 := by nlinarith
  have hφa : 0 ≤ φ ^ a := rpow_nonneg hφ _
  have e1 : (B * (δ + k⁻¹ * φ ^ a + (φ ^ a) ^ 2)) ^ s ≤
      B ^ s * (δ ^ s + (k⁻¹) ^ s * φ ^ (a * s) + φ ^ (2 * a * s)) := by
    rw [mul_rpow hB (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hB _)
    refine (rpow_add3_le hδ0 (by positivity) (by positivity) hs0.le hs1.le).trans (le_of_eq ?_)
    rw [mul_rpow (by positivity) hφa, ← rpow_mul hφ, ← rpow_natCast, ← rpow_mul hφ, ← rpow_mul hφ]
    norm_num
    ring_nf
  have e2 : φ ^ (2 * a * s) = φ ^ (2 * a * s - 1) * φ := by
    rcases hφ.eq_or_lt with h0 | h0
    · rw [← h0, zero_rpow (by linarith), mul_zero]
    · rw [← rpow_add_one h0.ne', sub_add_cancel]
  have e3 : φ ≤ E * δ ^ s + E * (k⁻¹) ^ s * φ ^ (a * s) + φ / 4 := by
    have h1 : φ ≤ E * (δ ^ s + (k⁻¹) ^ s * φ ^ (a * s) + φ ^ (2 * a * s)) := by
      rw [hE, mul_assoc]; exact hmain.trans (mul_le_mul_of_nonneg_left e1 hD)
    have h2 : E * φ ^ (2 * a * s) ≤ φ / 4 := by
      rw [e2, ← mul_assoc]
      have := mul_le_mul_of_nonneg_right hsmall hφ
      linarith
    nlinarith
  have hks : 0 ≤ (k⁻¹) ^ s := by positivity
  have e4 := ThreeD.cor_almost hφ hq0 hq1 (mul_nonneg hE0 hks) e3
  have hr0 : 0 < 1 - a * s := by linarith
  set Q := E * (4 * (a * s)) ^ (a * s) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have e5 : (E * (k⁻¹) ^ s * (4 * (a * s)) ^ (a * s)) ^ (1 / (1 - a * s)) ≤
      Q ^ (1 / (1 - a * s)) * k ^ (-σ) := by
    rw [show E * (k⁻¹) ^ s * (4 * (a * s)) ^ (a * s) = Q * (k⁻¹) ^ s by rw [hQ]; ring,
      mul_rpow hQ0 hks]
    refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hQ0 _)
    rw [← rpow_mul (by positivity), inv_rpow hk0.le, ← rpow_neg hk0.le]
    refine rpow_le_rpow_of_exponent_le hk ?_
    have : σ ≤ s * (1 / (1 - a * s)) := by
      rw [mul_one_div, le_div_iff₀ hr0]; exact hσ
    linarith
  have e6 : δ ^ s ≤ δ ^ (1 - ϑ) := by
    rcases hδ0.eq_or_lt with h0 | h0
    · subst h0
      rw [zero_rpow hs0.ne']; exact zero_rpow_nonneg _
    · exact rpow_le_rpow_of_exponent_ge h0 hδ1 hsϑ
  set P := Q ^ (1 / (1 - a * s)) with hP
  have hP0 : 0 ≤ P := rpow_nonneg hQ0 _
  have hkσ : 0 ≤ k ^ (-σ) := by positivity
  have hδϑ : 0 ≤ δ ^ (1 - ϑ) := rpow_nonneg hδ0 _
  have f1 : E * δ ^ s ≤ E * δ ^ (1 - ϑ) := mul_le_mul_of_nonneg_left e6 hE0
  have f2 := mul_le_mul_of_nonneg_left e5 hr0.le
  have f3 : 0 ≤ E * k ^ (-σ) := by positivity
  have f4 : 0 ≤ (1 - a * s) * P * δ ^ (1 - ϑ) := by positivity
  nlinarith

/-- **Theorem 2.2 (b), conditional version**: assumes (eq:small), (eq:xray), prop:lin and interpolation. -/
theorem cmainB_of {X : (E3 → ℝ) → (E3 → ℝ) → ℝ} {Ns : ℕ} {ε₁ : ℝ}
    (hX0 : ∀ n₁ n₂, 0 ≤ X n₁ n₂)
    (hS : Small 𝒩 ε₁) (hXr : Xray 𝒩 X ε₁) (hL : Lin 𝒩 X Ns) (hI : Interp 𝒩) :
    CmainB 𝒩 ε₁ := by
  intro ϑ σ hϑ0 hϑ1 hσ
  obtain ⟨N₂, θ', hN₂, hθ'0, hθ'1, hθϑ, hθ0, hθ1, hhalf, hexp⟩ := exponents Ns hϑ0 hσ
  set θ := ((Ns : ℝ) + 1) / N₂ with hθ
  obtain ⟨κ, k₁, hκ, HS⟩ := hS
  obtain ⟨C₁, k₂, HX⟩ := hXr
  obtain ⟨C₂, HL⟩ := hL N₂ hN₂
  obtain ⟨B₁, HB₁⟩ := hI 1 θ' hθ'0 hθ'1
  obtain ⟨B₂, HB₂⟩ := hI 2 θ' hθ'0 hθ'1
  obtain ⟨B₃, HB₃⟩ := hI 35 θ' hθ'0 hθ'1
  set s := 1 - θ with hs
  set a := 1 - θ' with ha
  set D := |C₂| * (2 * |𝒩.M N₂|) ^ θ with hD
  have hD0 : 0 ≤ D := by positivity
  set B := |C₁| * (1 + |B₂| + |B₃| + B₁ ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  set E := D * B ^ s with hE
  have hE0 : 0 ≤ E := by positivity
  have hp : 0 < 2 * a * s - 1 := by nlinarith
  -- absorb `φ^p`
  have hκ2 : ∀ᶠ k in Filter.atTop, E * |κ k| ^ (2 * a * s - 1) < 1 / 4 := by
    have h1 : Filter.Tendsto (fun k => E * |κ k| ^ (2 * a * s - 1)) Filter.atTop (nhds 0) := by
      have h2 : Filter.Tendsto (fun k => |κ k|) Filter.atTop (nhds 0) := by simpa using hκ.abs
      have h3 := (h2.rpow_const (Or.inr hp.le)).const_mul E
      rwa [zero_rpow hp.ne', mul_zero] at h3
    exact (tendsto_order.1 h1).2 _ (by norm_num)
  obtain ⟨k₃, hk₃⟩ := Filter.eventually_atTop.1 hκ2
  refine ⟨max (max k₁ k₂) (max k₃ (max 1 ε₁)),
    2 * (D * B ^ s) + 2 * ((1 - a * s) *
      (D * B ^ s * (4 * (a * s)) ^ (a * s)) ^ (1 / (1 - a * s))), fun n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ hG₁ hG₂ δ hδ0 hδ hkδ => ?_⟩
  · have hk1 : k₁ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
    have hk2 : k₂ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
    have hk3 : k₃ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
    have hk4 : 1 ≤ k :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk
    have hk5 : ε₁ ≤ k :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hk
    have hk0 : 0 < k := by linarith
    have hδ1 : δ ≤ 1 := by
      by_contra hc
      push Not at hc
      nlinarith
    set φ := L2Omega (n₁ - n₂) with hφ
    have hφ0 : 0 ≤ φ := L2Omega_nonneg _
    have hφa : 0 ≤ φ ^ a := rpow_nonneg hφ0 _
    have hsm : φ ≤ |κ k| := (HS n₁ n₂ h₁ h₂ k hk1 Gs₁ Gs₂ hG₁ hG₂ δ hδ0 hδ hkδ).trans (le_abs_self _)
    have hx := HX n₁ n₂ h₁ h₂ k hk2 Gs₁ Gs₂ hG₁ hG₂ δ hδ0 hδ hkδ _ _ _ (HB₁ n₁ n₂ h₁ h₂)
      (HB₂ n₁ n₂ h₁ h₂) (HB₃ n₁ n₂ h₁ h₂)
    have hl := HL n₁ n₂ h₁ h₂ _ (𝒩.diff_bound N₂ h₁ h₂)
    have hk32 : k ^ (-(3 / 2) : ℝ) ≤ k⁻¹ := by
      rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hk4 (by norm_num)
    have hk32' : 0 ≤ k ^ (-(3 / 2) : ℝ) := by positivity
    have hki : 0 ≤ k⁻¹ := by positivity
    have hX1 : X n₁ n₂ ≤ B * (δ + k⁻¹ * φ ^ a + (φ ^ a) ^ 2) := by
      have t1 : k⁻¹ * (B₂ * φ ^ a) ≤ |B₂| * (k⁻¹ * φ ^ a) := by
        have := mul_le_mul_of_nonneg_right (le_abs_self B₂) (mul_nonneg hki hφa)
        linarith
      have t2 : k ^ (-(3 / 2) : ℝ) * (B₃ * φ ^ a) ≤ |B₃| * (k⁻¹ * φ ^ a) := by
        calc k ^ (-(3 / 2) : ℝ) * (B₃ * φ ^ a) ≤ k ^ (-(3 / 2) : ℝ) * (|B₃| * φ ^ a) := by
              gcongr; exact le_abs_self _
          _ ≤ k⁻¹ * (|B₃| * φ ^ a) := by gcongr
          _ = _ := by ring
      have t3 : 0 ≤ δ + k⁻¹ * (|B₂| * φ ^ a) + k⁻¹ * (|B₃| * φ ^ a) + (B₁ * φ ^ a) ^ 2 := by
        positivity
      have t4 : δ + k⁻¹ * (B₂ * φ ^ a) + k ^ (-(3 / 2) : ℝ) * (B₃ * φ ^ a) + (B₁ * φ ^ a) ^ 2 ≤
          (1 + |B₂| + |B₃| + B₁ ^ 2) * (δ + k⁻¹ * φ ^ a + (φ ^ a) ^ 2) := by
        have u1 : 0 ≤ k⁻¹ * φ ^ a := mul_nonneg hki hφa
        have u2 : 0 ≤ (φ ^ a) ^ 2 := sq_nonneg _
        have v2 := abs_nonneg B₂
        have v3 := abs_nonneg B₃
        have v1 := sq_nonneg B₁
        have w1 := mul_nonneg v2 hδ0
        have w2 := mul_nonneg v3 hδ0
        have w3 := mul_nonneg v1 hδ0
        have w4 := mul_nonneg v2 u2
        have w5 := mul_nonneg v3 u2
        have w6 := mul_nonneg v1 u1
        rw [mul_pow]
        nlinarith
      have t5 : 0 ≤ (1 + |B₂| + |B₃| + B₁ ^ 2) * (δ + k⁻¹ * φ ^ a + (φ ^ a) ^ 2) := by positivity
      calc X n₁ n₂ ≤ _ := hx
        _ ≤ |C₁| * (δ + k⁻¹ * (B₂ * φ ^ a) + k ^ (-(3 / 2) : ℝ) * (B₃ * φ ^ a) +
              (B₁ * φ ^ a) ^ 2) + |C₁| * 0 := by
            by_cases hz : 0 ≤ δ + k⁻¹ * (B₂ * φ ^ a) + k ^ (-(3 / 2) : ℝ) * (B₃ * φ ^ a) +
              (B₁ * φ ^ a) ^ 2
            · rw [mul_zero, add_zero]
              exact mul_le_mul_of_nonneg_right (le_abs_self _) hz
            · -- the bound `B_j φ^a` is an upper bound of a norm, hence nonnegative
              exfalso
              apply hz
              have n2 : 0 ≤ B₂ * φ ^ a := (norm_nonneg _).trans (HB₂ n₁ n₂ h₁ h₂ 0 (Nat.zero_le _) 0)
              have n3 : 0 ≤ B₃ * φ ^ a := (norm_nonneg _).trans (HB₃ n₁ n₂ h₁ h₂ 0 (Nat.zero_le _) 0)
              positivity
        _ ≤ |C₁| * ((1 + |B₂| + |B₃| + B₁ ^ 2) * (δ + k⁻¹ * φ ^ a + (φ ^ a) ^ 2)) := by
            rw [mul_zero, add_zero]
            exact mul_le_mul_of_nonneg_left t4 (abs_nonneg _)
        _ = _ := by rw [hB]; ring
    have hmain : φ ≤ D * (B * (δ + k⁻¹ * φ ^ a + (φ ^ a) ^ 2)) ^ s := by
      have hM : (2 * 𝒩.M N₂) ^ θ ≤ (2 * |𝒩.M N₂|) ^ θ := by
        have : 0 ≤ 𝒩.M N₂ := (norm_nonneg _).trans (h₁.2.2.2.1 N₂ 0 (Nat.zero_le _) 0)
        rw [abs_of_nonneg this]
      have hXs := rpow_nonneg (hX0 n₁ n₂) s
      have hMn : 0 ≤ (2 * 𝒩.M N₂) ^ θ := by
        have : 0 ≤ 𝒩.M N₂ := (norm_nonneg _).trans (h₁.2.2.2.1 N₂ 0 (Nat.zero_le _) 0)
        positivity
      calc φ ≤ C₂ * X n₁ n₂ ^ s * (2 * 𝒩.M N₂) ^ θ := hl
        _ ≤ |C₂| * X n₁ n₂ ^ s * (2 * |𝒩.M N₂|) ^ θ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hXs) hM hMn (by positivity)
        _ = D * X n₁ n₂ ^ s := by rw [hD]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (rpow_le_rpow (hX0 _ _) hX1 (by linarith)) hD0
    have hsmall : D * B ^ s * φ ^ (2 * a * s - 1) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (rpow_le_rpow hφ0 hsm hp.le) hE0).trans (hk₃ k hk3).le
    exact scalar_b (θ' := θ') hφ0 hδ0 hδ1 hk4 (by linarith) (by linarith) (by linarith)
      (by linarith) hD0 hB0 (by linarith) (by linarith)
      (by
        have : 1 - a * s = θ + θ' - θ * θ' := by rw [ha, hs]; ring
        rw [this]; exact hexp) hmain hsmall

end PaperVerify.IM3

#print axioms PaperVerify.IM3.cmainB_of
