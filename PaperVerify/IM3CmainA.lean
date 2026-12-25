import PaperVerify.IM3Cpt
import PaperVerify.IM3Packet
import PaperVerify.IM3Interp
import PaperVerify.IM3Res
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# The compactness argument for Theorem 2.2 (a) (conditional version)

`cmainA_of`: derives `CmainA 𝒩 ε₁` from the statements below ("Proof of Theorem 2.2(a)" in the paper).

Statements of the paper (hypotheses here):
* `Small 𝒩 ε₁`: (eq:small), prop:threshold;
* `XrayP 𝒩 ε₁`: (eq:xray), lem:phase, written pointwise for `β ∈ 𝒫`;
* `ExactA 𝒩`, `ExactB 𝒩`: (eq:exact), (eq:linpart), lem:exact.

Published result (hypothesis):
* `UVInj 𝒩`: consequence of the main theorem of [UV]: `X_n` is injective on continuous functions
  supported in `B̄_{r₀}`.

Everything else is proved: compactness of the class, compactness of `v_j`, continuity of `X_n` in the
medium, interpolation, norms of the wave packets, and the rays outside `𝒫`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## Statements of the hypotheses -/

/-- `U_n(a)(x) = ∫_{∂Ω} G(x,η) a(η) dS(η)` -/
noncomputable def Ufld (Gs : E3 → E3 → ℂ) (k : ℝ) (a : E3 → ℂ) (x : E3) : ℂ :=
  ∫ η : S2, (PDE.Phi k (x - η) + Gs x η) * a η ∂sigma2

/-- `D_{n,β}(h) = 2k⁴ ∫_{Ω₀} n h U_n(a) U_n(b̄) dx` -/
noncomputable def Dlin (r₀ : ℝ) (n : E3 → ℝ) (Gs : E3 → E3 → ℂ) (k : ℝ) (a b : E3 → ℂ)
    (h : E3 → ℝ) : ℂ :=
  2 * (k : ℂ) ^ 4 * ∫ x in ball (0 : E3) r₀,
    ((n x * h x : ℝ) : ℂ) * (Ufld Gs k a x * Ufld Gs k (fun η => (starRingEnd ℂ) (b η)) x)

/-- (eq:xray), pointwise for `β ∈ 𝒫` -/
def XrayP (𝒩 : CausticClass) (ε₁ : ℝ) : Prop := ∃ C k₀ : ℝ,
  ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ → ∀ k : ℝ, k₀ ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ,
    IsScatGreen 𝒩.r₀ n₁ k Gs₁ → IsScatGreen 𝒩.r₀ n₂ k Gs₂ →
    ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ → k * δ ≤ ε₁ →
    ∀ A₁ A₂ A₃₅ : ℝ, CjBound 1 (n₁ - n₂) A₁ → CjBound 2 (n₁ - n₂) A₂ →
      CjBound 35 (n₁ - n₂) A₃₅ → ∀ β ∈ Pset 𝒩.r₀,
      |Xr n₁ (n₁ - n₂) β.1 (wm β)| ≤ C * (δ + k⁻¹ * A₂ + k ^ (-(3 / 2) : ℝ) * A₃₅ + A₁ ^ 2)

/-- (eq:exact). The first part is written for a difference, using that `D` is linear in `h`; in the
second part `P(ñ) − P(n) = k²⟨(𝒮_k[ñ] − 𝒮_k[n])a, b⟩` -/
def ExactA (𝒩 : CausticClass) : Prop := ∃ C kst : ℝ, ∀ n : E3 → ℝ, 𝒩.mem n → ∀ k : ℝ, kst ≤ k →
  ∀ Gs : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n k Gs → ∀ β ∈ Pset 𝒩.r₀, ∀ ς, IsExit n β ς →
    (∀ h h' : E3 → ℝ, Continuous h → Continuous h' → (∀ x, 𝒩.r₀ ≤ ‖x‖ → h x = 0) →
      (∀ x, 𝒩.r₀ ≤ ‖x‖ → h' x = 0) → ∀ A : ℝ, (∀ x, |h x - h' x| ≤ A) →
      ‖Dlin 𝒩.r₀ n Gs k (pkt k β) (pkt k ς) h - Dlin 𝒩.r₀ n Gs k (pkt k β) (pkt k ς) h'‖ ≤
        C * k * A) ∧
    ∀ n' : E3 → ℝ, 𝒩.mem n' → ∀ Gs' : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n' k Gs' →
      ∀ A : ℝ, (∀ x, |n' x - n x| ≤ A) →
      ‖(k : ℂ) ^ 2 * pairing (fun ξ η => Gs' ξ η - Gs ξ η) (fun η => pkt k β η) (fun ξ => pkt k ς ξ) -
        Dlin 𝒩.r₀ n Gs k (pkt k β) (pkt k ς) (n' - n)‖ ≤ C * k ^ 2 * A ^ 2

/-- (eq:linpart) -/
def ExactB (𝒩 : CausticClass) : Prop := ∃ (C kst : ℝ) (H : (E3 → ℝ) → E3 × E3 → ℝ → ℂ), 0 < C ∧
  (∀ n, 𝒩.mem n → ∀ β ∈ Pset 𝒩.r₀, ∀ k : ℝ, kst ≤ k → C⁻¹ ≤ ‖H n β k‖ ∧ ‖H n β k‖ ≤ C) ∧
  ∀ h : E3 → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ ball 0 𝒩.r₀ →
    ∃ Ch kh : ℝ, ∀ n, 𝒩.mem n → ∀ k : ℝ, kh ≤ k → ∀ Gs : E3 → E3 → ℂ, IsScatGreen 𝒩.r₀ n k Gs →
      ∀ β ∈ Pset 𝒩.r₀, ∀ ς, IsExit n β ς →
      ‖(k : ℂ)⁻¹ * Dlin 𝒩.r₀ n Gs k (pkt k β) (pkt k ς) h -
        Complex.I * H n β k * (Xr n h β.1 (wm β) : ℂ)‖ ≤ Ch * k ^ (-(1 / 4) : ℝ)

/-- Injectivity from [UV] (published result) -/
def UVInj (𝒩 : CausticClass) : Prop := ∀ n, 𝒩.mem n → ∀ v : E3 → ℝ, Continuous v →
  (∀ x, 𝒩.r₀ ≤ ‖x‖ → v x = 0) → (∀ a b : E3, ‖a‖ = 1 → ‖b‖ = 1 → Xr n v a b = 0) → v = 0

/-! ## Preparation -/

/-- Smooth approximation with support strictly inside `B_{r₀}` -/
lemma smooth_approx {r₀ : ℝ} {w : E3 → ℝ} (hw : Continuous w) (h0 : ∀ x, r₀ ≤ ‖x‖ → w x = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ h : E3 → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      tsupport h ⊆ ball 0 r₀ ∧ ∀ x, |w x - h x| ≤ 5 * ε := by
  have hcs : HasCompactSupport w := HasCompactSupport.intro (isCompact_closedBall (0 : E3) r₀)
    fun x hx => h0 x (by have : r₀ < ‖x‖ := by simpa using hx
                         exact this.le)
  obtain ⟨g, hg, hgw⟩ := (hcs.uniformContinuous_of_continuous hw).exists_contDiff_dist_le hε
  let b : ContDiffBump (0 : ℝ) := ⟨2 * ε, 4 * ε, by positivity, by linarith⟩
  set h : E3 → ℝ := fun x => g x * (1 - b (g x)) with hh
  have hgw' : ∀ x, |g x - w x| < ε := fun x => by
    have := hgw x; rwa [Real.dist_eq] at this
  have hsub : tsupport h ⊆ {x | ε ≤ |w x|} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const hw.abs)
    by_contra hc
    simp only [mem_setOf_eq, not_le] at hc
    apply hx
    have h1 : |g x| < 2 * ε := by
      have := abs_add_le (g x - w x) (w x); rw [sub_add_cancel] at this; linarith [hgw' x]
    have h2 : b (g x) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact h1.le)
    simp only [hh, h2, sub_self, mul_zero]
  have hsub2 : tsupport h ⊆ ball 0 r₀ := fun x hx => by
    have h1 : ε ≤ |w x| := hsub hx
    rw [mem_ball_zero_iff]
    by_contra hc
    push Not at hc
    rw [h0 x hc, abs_zero] at h1; linarith
  refine ⟨h, ?_, ?_, hsub2, fun x => ?_⟩
  · exact hg.mul (contDiff_const.sub (b.contDiff.comp hg))
  · exact (isCompact_closedBall (0 : E3) r₀).of_isClosed_subset (isClosed_tsupport h)
      (hsub2.trans ball_subset_closedBall)
  · have h3 : |g x * b (g x)| ≤ 4 * ε := by
      rw [abs_mul]
      by_cases h4 : |g x| < 4 * ε
      · have h5 : |b (g x)| ≤ 1 := by rw [abs_of_nonneg b.nonneg]; exact b.le_one
        have := mul_le_mul h4.le h5 (abs_nonneg _) (by positivity)
        linarith
      · push Not at h4
        have h5 : b (g x) = 0 := b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact h4)
        rw [h5, abs_zero, mul_zero]; positivity
    have h6 : w x - h x = -(g x - w x) + g x * b (g x) := by simp only [hh]; ring
    rw [h6]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith [hgw' x]

lemma Dlin_smul (r₀ : ℝ) (n : E3 → ℝ) (Gs : E3 → E3 → ℂ) (k : ℝ) (a b : E3 → ℂ) (h : E3 → ℝ)
    (c : ℝ) : Dlin r₀ n Gs k a b (fun x => c * h x) = c * Dlin r₀ n Gs k a b h := by
  rw [Dlin, Dlin, mul_left_comm (c : ℂ), ← integral_const_mul (c : ℂ)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only; push_cast; ring

/-- The pairing of two wave packets is `≤ Cδ/k` -/
lemma pairing_pkt : ∃ C : ℝ, 0 < C ∧ ∀ (Gs₁ Gs₂ : E3 → E3 → ℂ) (δ : ℝ), 0 ≤ δ →
    DataBound Gs₁ Gs₂ δ → ∀ k : ℝ, 2 ≤ k → ∀ β ς : E3 × E3, ‖β.1‖ = 1 → ‖ς.1‖ = 1 →
    ‖pairing (fun ξ η => Gs₁ ξ η - Gs₂ ξ η) (fun η => pkt k β η) (fun ξ => pkt k ς ξ)‖ ≤ C * δ / k := by
  obtain ⟨C, hC, H⟩ := pkt_sq
  refine ⟨C, hC, fun Gs₁ Gs₂ δ hδ0 hδ k hk β ς hβ hς => ?_⟩
  have hk0 : 0 < k := by linarith
  have mm : ∀ β, MemLp (fun η : S2 => pkt k β η) 2 sigma2 := fun β => by
    have hc : Continuous fun η : S2 => pkt k β η := (pkt_cont k β).comp continuous_subtype_val
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact MemLp.of_bound hc.aestronglyMeasurable B (Eventually.of_forall fun η => hB η (mem_univ _))
  have nn : ∀ β : E3 × E3, ‖β.1‖ = 1 → ‖(mm β).toLp _‖ ≤ Real.sqrt (C / k) := fun β hβ => by
    refine Real.le_sqrt_of_sq_le ?_
    rw [Lp.norm_toLp, toReal_eLpNorm_sq (mm β)]
    exact H k hk β hβ
  have h := hδ ((mm β).toLp _) ((mm ς).toLp _)
  have e : pairing (fun ξ η => Gs₁ ξ η - Gs₂ ξ η) ((mm β).toLp _) ((mm ς).toLp _) =
      pairing (fun ξ η => Gs₁ ξ η - Gs₂ ξ η) (fun η => pkt k β η) (fun ξ => pkt k ς ξ) := by
    rw [pairing, pairing]
    refine integral_congr_ae ?_
    filter_upwards [(mm ς).coeFn_toLp] with ξ hξ
    rw [hξ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(mm β).coeFn_toLp] with η hη
    rw [hη]
  rw [e] at h
  have hs : 0 ≤ Real.sqrt (C / k) := Real.sqrt_nonneg _
  calc _ ≤ _ := h
    _ ≤ δ * Real.sqrt (C / k) * Real.sqrt (C / k) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (nn β hβ) hδ0) (nn ς hς) (norm_nonneg _) (by positivity)
    _ = C * δ / k := by
        rw [mul_assoc, Real.mul_self_sqrt (by positivity)]; ring

lemma CjBound.abs_le {j : ℕ} {f : E3 → ℝ} {A : ℝ} (h : CjBound j f A) (x : E3) : |f x| ≤ A := by
  have := h 0 (Nat.zero_le _) x
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this

lemma CjBound.lip {j : ℕ} (hj : 1 ≤ j) {f : E3 → ℝ} (hf : Differentiable ℝ f) {A : ℝ}
    (h : CjBound j f A) (x y : E3) : |f x - f y| ≤ A * ‖x - y‖ := by
  rw [← Real.norm_eq_abs]
  refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => hf z)
    (fun z _ => ?_) (mem_univ y) (mem_univ x)
  rw [← norm_iteratedFDeriv_one]; exact h 1 hj z

/-! ## The two cases -/

section

variable {𝒩 : CausticClass}

/-- The data of a sequence of counterexamples: `f_j = n₁ⱼ − n₂ⱼ`, `v_j = f_j/φ_j` -/
structure Bad (𝒩 : CausticClass) (ε₁ Λ : ℝ) (n₁ n₂ : ℕ → E3 → ℝ) (k δ φ : ℕ → ℝ)
    (G₁ G₂ : ℕ → E3 → E3 → ℂ) : Prop where
  m₁ : ∀ j, 𝒩.mem (n₁ j)
  m₂ : ∀ j, 𝒩.mem (n₂ j)
  g₁ : ∀ j, IsScatGreen 𝒩.r₀ (n₁ j) (k j) (G₁ j)
  g₂ : ∀ j, IsScatGreen 𝒩.r₀ (n₂ j) (k j) (G₂ j)
  δ0 : ∀ j, 0 ≤ δ j
  bd : ∀ j, DataBound (G₁ j) (G₂ j) (δ j)
  thr : ∀ j, k j * δ j ≤ ε₁
  φeq : ∀ j, φ j = L2Omega (n₁ j - n₂ j)
  φ0 : ∀ j, 0 < φ j
  c1 : ∀ j, CjBound 1 (n₁ j - n₂ j) (Λ * φ j)
  kt : Tendsto k atTop atTop
  φt : Tendsto φ atTop (𝓝 0)
  δφ : Tendsto (fun j => δ j / φ j) atTop (𝓝 0)

lemma Bad.comp {ε₁ Λ : ℝ} {n₁ n₂ : ℕ → E3 → ℝ} {k δ φ : ℕ → ℝ} {G₁ G₂ : ℕ → E3 → E3 → ℂ}
    (h : Bad 𝒩 ε₁ Λ n₁ n₂ k δ φ G₁ G₂) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Bad 𝒩 ε₁ Λ (n₁ ∘ ψ) (n₂ ∘ ψ) (k ∘ ψ) (δ ∘ ψ) (φ ∘ ψ) (G₁ ∘ ψ) (G₂ ∘ ψ) :=
  ⟨fun j => h.m₁ _, fun j => h.m₂ _, fun j => h.g₁ _, fun j => h.g₂ _, fun j => h.δ0 _,
    fun j => h.bd _, fun j => h.thr _, fun j => h.φeq _, fun j => h.φ0 _, fun j => h.c1 _,
    h.kt.comp hψ.tendsto_atTop, h.φt.comp hψ.tendsto_atTop, h.δφ.comp hψ.tendsto_atTop⟩

/-- `v_j = f_j/φ_j` -/
noncomputable def vj (n₁ n₂ : ℕ → E3 → ℝ) (φ : ℕ → ℝ) (j : ℕ) (x : E3) : ℝ :=
  (φ j)⁻¹ * (n₁ j - n₂ j) x

variable {ε₁ Λ : ℝ} {n₁ n₂ : ℕ → E3 → ℝ} {k δ φ : ℕ → ℝ} {G₁ G₂ : ℕ → E3 → E3 → ℂ}

lemma Bad.fv (h : Bad 𝒩 ε₁ Λ n₁ n₂ k δ φ G₁ G₂) (j : ℕ) :
    (n₁ j - n₂ j) = fun x => φ j * vj n₁ n₂ φ j x := by
  funext x; rw [vj, ← mul_assoc, mul_inv_cancel₀ (h.φ0 j).ne', one_mul]

lemma Bad.vabs (h : Bad 𝒩 ε₁ Λ n₁ n₂ k δ φ G₁ G₂) (j : ℕ) (x : E3) : |vj n₁ n₂ φ j x| ≤ Λ := by
  have h1 := (h.c1 j).abs_le x
  have h2 := h.φ0 j
  rw [vj, abs_mul, abs_of_pos (inv_pos.2 h2), inv_mul_le_iff₀ h2]; linarith

lemma Bad.vlip (h : Bad 𝒩 ε₁ Λ n₁ n₂ k δ φ G₁ G₂) (j : ℕ) (x y : E3) :
    |vj n₁ n₂ φ j x - vj n₁ n₂ φ j y| ≤ Λ * ‖x - y‖ := by
  have hd : Differentiable ℝ (n₁ j - n₂ j) := (h.m₁ j).nic.diff.sub (h.m₂ j).nic.diff
  have h1 := (h.c1 j).lip le_rfl hd x y
  have h2 := h.φ0 j
  rw [vj, vj, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 h2), inv_mul_le_iff₀ h2]; linarith

lemma Bad.vcont (h : Bad 𝒩 ε₁ Λ n₁ n₂ k δ φ G₁ G₂) (j : ℕ) : Continuous (vj n₁ n₂ φ j) :=
  continuous_const.mul ((h.m₁ j).1.continuous.sub (h.m₂ j).1.continuous)

lemma Bad.vzero (h : Bad 𝒩 ε₁ Λ n₁ n₂ k δ φ G₁ G₂) (j : ℕ) (x : E3) (hx : 𝒩.r₀ ≤ ‖x‖) :
    vj n₁ n₂ φ j x = 0 := by
  simp [vj, (h.m₁ j).2.2.1 x hx, (h.m₂ j).2.2.1 x hx]

/-- First case: `k_jφ_j ≥ c > 0`, by (eq:xray) -/
lemma case_large (hX : XrayP 𝒩 ε₁) (h : Bad 𝒩 ε₁ Λ n₁ n₂ k δ φ G₁ G₂) {c : ℝ} (hc : 0 < c)
    (hkφ : ∀ j, c ≤ k j * φ j) {β : E3 × E3} (hβ : β ∈ Pset 𝒩.r₀) :
    Tendsto (fun j => Xr (n₁ j) (vj n₁ n₂ φ j) β.1 (wm β)) atTop (𝓝 0) := by
  obtain ⟨C, k₀, H⟩ := hX
  obtain ⟨B₂, HB₂⟩ := interp 𝒩 2 (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨B₃, HB₃⟩ := interp 𝒩 35 (1 / 4) (by norm_num) (by norm_num)
  set D := (|B₂| + |B₃|) * c ^ (-(1 / 4) : ℝ) with hD
  have hlim : Tendsto (fun j => |C| * (δ j / φ j + D * k j ^ (-(3 / 4) : ℝ) + Λ ^ 2 * φ j)) atTop
      (𝓝 0) := by
    have t1 : Tendsto (fun j => k j ^ (-(3 / 4) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp h.kt
    have := ((h.δφ.add (t1.const_mul D)).add (h.φt.const_mul (Λ ^ 2))).const_mul |C|
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [h.kt.eventually_ge_atTop (max k₀ 1)] with j hj
  have hk1 : 1 ≤ k j := (le_max_right _ _).trans hj
  have hk0 : 0 < k j := by linarith
  have hφ := h.φ0 j
  have b2 := HB₂ (n₁ j) (n₂ j) (h.m₁ j) (h.m₂ j)
  have b3 := HB₃ (n₁ j) (n₂ j) (h.m₁ j) (h.m₂ j)
  rw [← h.φeq j] at b2 b3
  have hx := H (n₁ j) (n₂ j) (h.m₁ j) (h.m₂ j) (k j) ((le_max_left _ _).trans hj) (G₁ j) (G₂ j)
    (h.g₁ j) (h.g₂ j) (δ j) (h.δ0 j) (h.bd j) (h.thr j) _ _ _ (h.c1 j) b2 b3 β hβ
  have e : Xr (n₁ j) (n₁ j - n₂ j) β.1 (wm β) = φ j * Xr (n₁ j) (vj n₁ n₂ φ j) β.1 (wm β) := by
    rw [h.fv j]; exact Xr_smul _ _ _ _
  rw [e, abs_mul, abs_of_pos hφ] at hx
  norm_num at hx
  set P := φ j ^ (3 / 4 : ℝ) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hφ _
  have hk32 : k j ^ (-(3 / 2) : ℝ) ≤ (k j)⁻¹ := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hk1 (by norm_num)
  have hk32' : 0 ≤ k j ^ (-(3 / 2) : ℝ) := by positivity
  -- `k⁻¹φ^{3/4} ≤ c^{−1/4}k^{−3/4} φ`
  have key : (k j)⁻¹ * P ≤ c ^ (-(1 / 4) : ℝ) * k j ^ (-(3 / 4) : ℝ) * φ j := by
    have q1 : (k j * φ j) ^ (-(1 / 4) : ℝ) ≤ c ^ (-(1 / 4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hc (hkφ j) (by norm_num)
    have q2 : (k j)⁻¹ * P = (k j * φ j) ^ (-(1 / 4) : ℝ) * k j ^ (-(3 / 4) : ℝ) * φ j := by
      rw [Real.mul_rpow hk0.le hφ.le, hP, ← Real.rpow_neg_one]
      have q3 : k j ^ (-1 : ℝ) = k j ^ (-(1 / 4) : ℝ) * k j ^ (-(3 / 4) : ℝ) := by
        rw [← Real.rpow_add hk0]; norm_num
      have q4 : φ j ^ (3 / 4 : ℝ) = φ j ^ (-(1 / 4) : ℝ) * φ j := by
        conv_rhs => rw [← Real.rpow_one (φ j), ← Real.rpow_mul hφ.le]
        rw [← Real.rpow_add hφ]; norm_num
      rw [q3, q4]; ring
    rw [q2]
    gcongr
  have s2 : (k j)⁻¹ * (B₂ * P) ≤ |B₂| * ((k j)⁻¹ * P) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self B₂) (by positivity : 0 ≤ (k j)⁻¹ * P)
    linarith
  have s3 : k j ^ (-(3 / 2) : ℝ) * (B₃ * P) ≤ |B₃| * ((k j)⁻¹ * P) := by
    calc _ ≤ k j ^ (-(3 / 2) : ℝ) * (|B₃| * P) := by gcongr; exact le_abs_self _
      _ ≤ (k j)⁻¹ * (|B₃| * P) := by gcongr
      _ = _ := by ring
  have n2 : 0 ≤ B₂ * P := by
    have h34 := (norm_nonneg _).trans (b2 0 (Nat.zero_le _) 0)
    rwa [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] at h34
  have n3 : 0 ≤ B₃ * P := by
    have h34 := (norm_nonneg _).trans (b3 0 (Nat.zero_le _) 0)
    rwa [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] at h34
  set Q := δ j + (k j)⁻¹ * (B₂ * P) + k j ^ (-(3 / 2) : ℝ) * (B₃ * P) + (Λ * φ j) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by have := h.δ0 j; positivity
  have hQ1 : Q ≤ φ j * (δ j / φ j + D * k j ^ (-(3 / 4) : ℝ) + Λ ^ 2 * φ j) := by
    have u1 := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ |B₂| + |B₃|)
    have u2 : φ j * (δ j / φ j) = δ j := by field_simp
    rw [hQ, mul_add, mul_add, u2, hD]
    nlinarith
  have hx2 : φ j * |Xr (n₁ j) (vj n₁ n₂ φ j) β.1 (wm β)| ≤ |C| * Q := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self C) hQ0)
    convert hx using 2
  rw [Real.norm_eq_abs]
  refine le_of_mul_le_mul_left (hx2.trans ?_) hφ
  calc |C| * Q ≤ |C| * (φ j * (δ j / φ j + D * k j ^ (-(3 / 4) : ℝ) + Λ ^ 2 * φ j)) :=
        mul_le_mul_of_nonneg_left hQ1 (abs_nonneg _)
    _ = _ := by ring

/-- Second case: `k_jφ_j → 0`, by lem:exact -/
lemma case_small (hA : ExactA 𝒩) (hB : ExactB 𝒩) (h : Bad 𝒩 ε₁ Λ n₁ n₂ k δ φ G₁ G₂)
    (hkφ : Tendsto (fun j => k j * φ j) atTop (𝓝 0)) {w : E3 → ℝ} (hwc : Continuous w)
    (hw0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → w x = 0) (hv : TendstoUniformly (vj n₁ n₂ φ) w atTop)
    {β : E3 × E3} (hβ : β ∈ Pset 𝒩.r₀) :
    Tendsto (fun j => Xr (n₂ j) (vj n₁ n₂ φ j) β.1 (wm β)) atTop (𝓝 0) := by
  obtain ⟨C₁, k₁, H₁⟩ := hA
  obtain ⟨C₂, k₂, H, hC₂, HH, H₂⟩ := hB
  obtain ⟨C₃, hC₃, H₃⟩ := pairing_pkt
  have hb := Pset_wm 𝒩.r₀_lt hβ
  have hμ := 𝒩.μ_pos
  have hM : 0 ≤ 𝒩.M 0 := ((h.m₁ 0).nic.pos 0).le.trans ((h.m₁ 0).nic.le 0)
  set R := C₂ * (|C₁| * 6) + 8 / 𝒩.μ * 𝒩.M 0 * 6 with hR
  have hR0 : 0 ≤ R := by positivity
  rw [Metric.tendsto_atTop']
  intro ε' hε'
  set ε := ε' / (2 * (R + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨g, hg, hgc, hgs, hgw⟩ := smooth_approx hwc hw0 hε0
  obtain ⟨Ch, kh, Hh⟩ := H₂ g hg hgc hgs
  have hg0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → g x = 0 := fun x hx => by
    refine image_eq_zero_of_notMem_tsupport fun h' => ?_
    have := hgs h'; rw [mem_ball_zero_iff] at this; linarith
  -- the part tending to zero
  have hlim : Tendsto (fun j => C₂ * (C₃ * (δ j / φ j) + |C₁| * Λ ^ 2 * (k j * φ j) +
      |Ch| * k j ^ (-(1 / 4) : ℝ))) atTop (𝓝 0) := by
    have t1 : Tendsto (fun j => k j ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h.kt
    have := (((h.δφ.const_mul C₃).add (hkφ.const_mul (|C₁| * Λ ^ 2))).add
      (t1.const_mul |Ch|)).const_mul C₂
    simpa using this
  have hev : ∀ᶠ j in atTop, dist (Xr (n₂ j) (vj n₁ n₂ φ j) β.1 (wm β)) 0 < ε' := by
    filter_upwards [h.kt.eventually_ge_atTop (max (max k₁ k₂) (max kh 2)),
      Metric.tendstoUniformly_iff.1 hv ε hε0, (tendsto_order.1 hlim).2 (ε' / 2) (by positivity)]
      with j hj hvj hsj
    have hk1 : k₁ ≤ k j := ((le_max_left _ _).trans (le_max_left _ _)).trans hj
    have hk2 : k₂ ≤ k j := ((le_max_right _ _).trans (le_max_left _ _)).trans hj
    have hk3 : kh ≤ k j := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
    have hk4 : 2 ≤ k j := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
    have hk0 : 0 < k j := by linarith
    have hφ := h.φ0 j
    obtain ⟨ς, hς, hς1⟩ := exists_exit (h.m₂ j).nic hμ 𝒩.r₀_pos.le 𝒩.r₀_lt hβ
    set v := vj n₁ n₂ φ j with hvdef
    set 𝔇 := Dlin 𝒩.r₀ (n₂ j) (G₂ j) (k j) (pkt (k j) β) (pkt (k j) ς) with h𝔇
    obtain ⟨a1, a2⟩ := H₁ (n₂ j) (h.m₂ j) (k j) hk1 (G₂ j) (h.g₂ j) β hβ ς hς
    have hvg : ∀ x, |v x - g x| ≤ 6 * ε := fun x => by
      have q1 := hvj x
      rw [Real.dist_eq, abs_sub_comm] at q1
      have q2 := abs_sub_le (v x) (w x) (g x)
      linarith [hgw x]
    -- `k⁻¹|D(v)|`
    have d1 : ‖𝔇 v‖ ≤ k j * (C₃ * (δ j / φ j) + |C₁| * Λ ^ 2 * (k j * φ j)) := by
      have q1 := a2 (n₁ j) (h.m₁ j) (G₁ j) (h.g₁ j) (Λ * φ j) fun x => (h.c1 j).abs_le x
      have q2 := H₃ (G₁ j) (G₂ j) (δ j) (h.δ0 j) (h.bd j) (k j) hk4 β ς hβ.1 hς1
      have q3 : 𝔇 (n₁ j - n₂ j) = φ j * 𝔇 v := by
        rw [h.fv j]; exact Dlin_smul _ _ _ _ _ _ _ _
      set 𝔭 := pairing (fun ξ η => G₁ j ξ η - G₂ j ξ η) (fun η => pkt (k j) β η)
        (fun ξ => pkt (k j) ς ξ)
      have q4 : ‖𝔇 (n₁ j - n₂ j)‖ ≤ k j ^ 2 * (C₃ * δ j / k j) + |C₁| * k j ^ 2 * (Λ * φ j) ^ 2 := by
        have r1 : 𝔇 (n₁ j - n₂ j) = (k j : ℂ) ^ 2 * 𝔭 - ((k j : ℂ) ^ 2 * 𝔭 - 𝔇 (n₁ j - n₂ j)) := by
          ring
        rw [r1]
        refine (norm_sub_le _ _).trans (add_le_add ?_ (q1.trans ?_))
        · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0]
          exact mul_le_mul_of_nonneg_left q2 (sq_nonneg _)
        · gcongr; exact le_abs_self _
      rw [q3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφ] at q4
      refine le_of_mul_le_mul_left (q4.trans (le_of_eq ?_)) hφ
      field_simp
    have d2 : ‖𝔇 v - 𝔇 g‖ ≤ |C₁| * k j * (6 * ε) := by
      refine (a1 v g (h.vcont j) hg.continuous (h.vzero j) hg0 (6 * ε) hvg).trans ?_
      gcongr; exact le_abs_self _
    have d3 : ‖(k j : ℂ)⁻¹ * 𝔇 g‖ ≤ C₃ * (δ j / φ j) + |C₁| * Λ ^ 2 * (k j * φ j) + |C₁| * (6 * ε) := by
      have r1 : ‖𝔇 g‖ ≤ ‖𝔇 v‖ + ‖𝔇 v - 𝔇 g‖ := by
        have := norm_sub_le (𝔇 v) (𝔇 v - 𝔇 g); rwa [sub_sub_cancel] at this
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk0,
        inv_mul_le_iff₀ hk0]
      nlinarith
    have d4 := Hh (n₂ j) (h.m₂ j) (k j) hk3 (G₂ j) (h.g₂ j) β hβ ς hς
    obtain ⟨b1, b2⟩ := HH (n₂ j) (h.m₂ j) β hβ (k j) hk2
    set hh := H (n₂ j) β (k j)
    set Xg := Xr (n₂ j) g β.1 (wm β) with hXg
    have hkq : 0 ≤ k j ^ (-(1 / 4) : ℝ) := by positivity
    have d5 : |Xg| ≤ C₂ * (C₃ * (δ j / φ j) + |C₁| * Λ ^ 2 * (k j * φ j) + |C₁| * (6 * ε) +
        |Ch| * k j ^ (-(1 / 4) : ℝ)) := by
      have r1 : ‖Complex.I * hh * (Xg : ℂ)‖ ≤ ‖(k j : ℂ)⁻¹ * 𝔇 g‖ + |Ch| * k j ^ (-(1 / 4) : ℝ) := by
        have r2 := norm_sub_le ((k j : ℂ)⁻¹ * 𝔇 g) ((k j : ℂ)⁻¹ * 𝔇 g - Complex.I * hh * (Xg : ℂ))
        rw [sub_sub_cancel] at r2
        refine r2.trans (add_le_add le_rfl (d4.trans ?_))
        gcongr; exact le_abs_self _
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at r1
      have r3 : C₂⁻¹ * |Xg| ≤ ‖hh‖ * |Xg| := mul_le_mul_of_nonneg_right b1 (abs_nonneg _)
      rw [← inv_mul_le_iff₀ hC₂]
      linarith
    have d6 : |Xr (n₂ j) v β.1 (wm β) - Xg| ≤ 8 / 𝒩.μ * 𝒩.M 0 * (6 * ε) := by
      have nic := (h.m₂ j).nic
      have r1 := Xr_add nic hμ 𝒩.r₀_lt (h := fun x => v x - g x) (h' := g)
        ((h.vcont j).sub hg.continuous) (fun x hx => by rw [hvdef, h.vzero j x hx, hg0 x hx, sub_zero])
        hg.continuous hg0 hβ.1 hb
      have r2 : (fun x => v x - g x + g x) = v := by funext x; ring
      rw [r2] at r1
      rw [r1, hXg, add_sub_cancel_right]
      exact Xr_le nic hμ 𝒩.r₀_lt (fun x hx => by rw [hvdef, h.vzero j x hx, hg0 x hx, sub_zero]) hvg hβ.1 hb
    rw [dist_zero_right, Real.norm_eq_abs]
    have d7 : |Xr (n₂ j) v β.1 (wm β)| ≤ |Xr (n₂ j) v β.1 (wm β) - Xg| + |Xg| := by
      have := abs_add_le (Xr (n₂ j) v β.1 (wm β) - Xg) Xg; rwa [sub_add_cancel] at this
    have d8 : R * ε ≤ ε' / 2 := by
      have : (R + 1) * ε = ε' / 2 := by rw [hε]; field_simp
      nlinarith
    have d9 : C₂ * (C₃ * (δ j / φ j) + |C₁| * Λ ^ 2 * (k j * φ j) + |C₁| * (6 * ε) +
        |Ch| * k j ^ (-(1 / 4) : ℝ)) + 8 / 𝒩.μ * 𝒩.M 0 * (6 * ε) =
        C₂ * (C₃ * (δ j / φ j) + |C₁| * Λ ^ 2 * (k j * φ j) + |Ch| * k j ^ (-(1 / 4) : ℝ)) + R * ε := by
      rw [hR]; ring
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact ⟨N, fun j hj => hN j (le_of_lt hj)⟩

end

/-! ## Assembly -/

/-- **Theorem 2.2 (a), conditional version** -/
theorem cmainA_of (𝒩 : CausticClass) {ε₁ : ℝ} (hS : Small 𝒩 ε₁) (hX : XrayP 𝒩 ε₁)
    (hA : ExactA 𝒩) (hB : ExactB 𝒩) (hU : UVInj 𝒩) : CmainA 𝒩 ε₁ := by
  intro Λ hΛ
  by_contra hcon
  push Not at hcon
  choose n₁ n₂ m₁ m₂ k hk G₁ G₂ g₁ g₂ δ δ0 bd thr c1 hlt using fun j : ℕ => hcon (j : ℝ) (j : ℝ)
  have hμ := 𝒩.μ_pos
  set φ : ℕ → ℝ := fun j => L2Omega (n₁ j - n₂ j) with hφ
  have hφ0 : ∀ j, 0 < φ j := fun j =>
    (mul_nonneg (Nat.cast_nonneg j) (δ0 j)).trans_lt (hlt j)
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_natCast_atTop_atTop
  have hφt : Tendsto φ atTop (𝓝 0) := by
    obtain ⟨κ, k₀, hκ, H⟩ := hS
    refine squeeze_zero' (Eventually.of_forall fun j => (hφ0 j).le) ?_ (hκ.comp hkt)
    filter_upwards [hkt.eventually_ge_atTop k₀] with j hj
    exact H _ _ (m₁ j) (m₂ j) _ hj _ _ (g₁ j) (g₂ j) _ (δ0 j) (bd j) (thr j)
  have hδφ : Tendsto (fun j => δ j / φ j) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun j => div_nonneg (δ0 j) (hφ0 j).le) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop 0] with j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    rw [div_le_div_iff₀ (hφ0 j) hj']
    have : (j : ℝ) * δ j < φ j := hlt j
    linarith
  have B0 : Bad 𝒩 ε₁ Λ n₁ n₂ k δ φ G₁ G₂ :=
    ⟨m₁, m₂, g₁, g₂, δ0, bd, thr, fun j => rfl, hφ0, c1, hkt, hφt, hδφ⟩
  -- pass to a subsequence
  obtain ⟨m, ψ₁, hm, hψ₁, hU₁⟩ := class_compact 𝒩 B0.m₁
  have B1 := B0.comp hψ₁
  obtain ⟨m', ψ₂, hm', hψ₂, hU₂⟩ := class_compact 𝒩 B1.m₂
  have B2 := B1.comp hψ₂
  obtain ⟨w, ψ₃, hwc, hw0, hψ₃, hvw⟩ := lip_compact 𝒩.r₀_lt B2.vabs B2.vlip B2.vcont B2.vzero
  have B3 := B2.comp hψ₃
  set N₁ := ((n₁ ∘ ψ₁) ∘ ψ₂) ∘ ψ₃ with hN₁
  set N₂ := ((n₂ ∘ ψ₁) ∘ ψ₂) ∘ ψ₃ with hN₂
  set Φ := ((φ ∘ ψ₁) ∘ ψ₂) ∘ ψ₃ with hΦ
  set K := ((k ∘ ψ₁) ∘ ψ₂) ∘ ψ₃ with hK
  have sub : ∀ {F : ℕ → E3 → ℝ} {f : E3 → ℝ} {ψ : ℕ → ℕ}, StrictMono ψ →
      (∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (F j)) (iteratedFDeriv ℝ l f) atTop) →
      ∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (F (ψ j))) (iteratedFDeriv ℝ l f) atTop :=
    fun hψ h l u hu => hψ.tendsto_atTop.eventually (h l u hu)
  have F₁ : ∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (N₁ j)) (iteratedFDeriv ℝ l m) atTop :=
    sub (ψ := ψ₂ ∘ ψ₃) (F := fun j => n₁ (ψ₁ j)) (hψ₂.comp hψ₃) hU₁
  have F₂ : ∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (N₂ j)) (iteratedFDeriv ℝ l m') atTop :=
    sub (ψ := ψ₃) (F := fun j => (n₂ ∘ ψ₁) (ψ₂ j)) hψ₃ hU₂
  have hv : TendstoUniformly (vj N₁ N₂ Φ) w atTop := hvw
  -- the two limits agree
  have hmm : m = m' := by
    funext x
    have ev : ∀ {F : ℕ → E3 → ℝ} {f : E3 → ℝ},
        (∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (F j)) (iteratedFDeriv ℝ l f) atTop) →
        Tendsto (fun j => F j x) atTop (𝓝 (f x)) := fun h => by
      have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E3) ℝ 0).continuous.tendsto _).comp
        ((h 0).tendsto_at x)
      simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this
    have h1 := (ev F₁).sub (ev F₂)
    have h2 : Tendsto (fun j => N₁ j x - N₂ j x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => (B3.c1 j).abs_le x) ?_
      simpa using B3.φt.const_mul Λ
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
  subst hmm
  have T₁ := GF_tendsto B3.m₁ hm F₁
  have T₂ := GF_tendsto B3.m₂ hm F₂
  -- `X_m w = 0` on `𝒫`
  have hP : ∀ β ∈ Pset 𝒩.r₀, Xr m w β.1 (wm β) = 0 := by
    intro β hβ
    have hb := Pset_wm 𝒩.r₀_lt hβ
    by_cases hsm : Tendsto (fun j => K j * Φ j) atTop (𝓝 0)
    · have h1 := case_small hA hB B3 hsm hwc hw0 hv hβ
      have h2 := Xr_tendsto hμ 𝒩.r₀_lt (fun j => (B3.m₂ j).nic) hm.nic T₂ hv B3.vcont hwc B3.vzero
        hw0 B3.vabs hβ.1 hb
      exact tendsto_nhds_unique h2 h1
    · obtain ⟨c, hc, hfr⟩ : ∃ c : ℝ, 0 < c ∧ ∃ᶠ j in atTop, c ≤ K j * Φ j := by
        by_contra hno
        push Not at hno
        apply hsm
        rw [tendsto_order]
        refine ⟨fun a ha => ?_, fun a ha => ?_⟩
        · filter_upwards [B3.kt.eventually_ge_atTop 0] with j hj
          exact ha.trans_le (mul_nonneg hj (B3.φ0 j).le)
        · have := hno a ha
          exact this
      obtain ⟨χ, hχ, hχc⟩ := extraction_of_frequently_atTop hfr
      have B4 := B3.comp hχ
      have h1 := case_large hX B4 hc hχc hβ
      have hv4 : TendstoUniformly (vj (N₁ ∘ χ) (N₂ ∘ χ) (Φ ∘ χ)) w atTop :=
        fun u hu => hχ.tendsto_atTop.eventually (hv u hu)
      have T₄ : TendstoUniformly (fun j => GF ((N₁ ∘ χ) j)) (GF m) atTop :=
        fun u hu => hχ.tendsto_atTop.eventually (T₁ u hu)
      have h2 := Xr_tendsto hμ 𝒩.r₀_lt (fun j => (B4.m₁ j).nic) hm.nic T₄ hv4 B4.vcont hwc B4.vzero
        hw0 B4.vabs hβ.1 hb
      exact tendsto_nhds_unique h2 h1
  -- injectivity
  have hw : w = 0 := hU m hm w hwc hw0 fun a b ha hb => by
    rcases Xr_eq_P hm.nic hμ 𝒩.r₀_pos.le 𝒩.r₀_lt hw0 ha hb with h | ⟨β, hβ, h⟩
    · exact h
    · rw [h]; exact hP β hβ
  -- contradiction with `‖v_j‖_{L²} = 1`
  set V := Real.sqrt (volume.real (ball (0 : E3) 1)) with hV
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformly_iff.1 hv (1 / (2 * (V + 1))) (by positivity)).exists
  have hs := diff_Sm (B3.m₁ j) (B3.m₂ j)
  have h1 : ∀ x, |(N₁ j - N₂ j) x| ≤ 1 / (2 * (V + 1)) * Φ j := fun x => by
    have h2 := (hj x).le
    rw [hw, Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, vj, abs_mul,
      abs_of_pos (inv_pos.2 (B3.φ0 j)), inv_mul_le_iff₀ (B3.φ0 j)] at h2
    linarith
  have h3 := nL_le_of_bound 𝒩.r₀_lt hs h1
  rw [← nL_eq_L2Omega 𝒩.r₀_lt hs, ← B3.φeq j] at h3
  have h4 : 1 / (2 * (V + 1)) * V ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h5 : Φ j ≤ 1 / 2 * Φ j := by
    calc Φ j ≤ 1 / (2 * (V + 1)) * Φ j * V := h3
      _ = 1 / (2 * (V + 1)) * V * Φ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (B3.φ0 j).le
  linarith [B3.φ0 j]

end PaperVerify.IM3

#print axioms PaperVerify.IM3.cmainA_of
