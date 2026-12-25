import PaperVerify.IM3Thr2

/-!
# Reduction of prop:strip (Appendix C), part 1: statements of the hypotheses, and tools

`Strip` is reduced to two hypotheses closer to the literature. Both are stated with pointwise sup norms; since
`h` is smooth, they follow from the Sobolev form in the paper and the Sobolev embedding, with two more
derivatives per layer:

* `LayerEst 𝒩 n₀ rb`: (eq:layer) of the paper (the main theorem of [UV] with Appendix C, Steps 1 and 2). If `u` is
  supported in `|x| ≤ ρ` (`rb ≤ ρ ≤ r₀`), then the `C^s` norm of `u` on `|x| ≥ ρ − δ` is `≤ C_s‖X_n u‖_{C^{s+3}}`.
* `CenterEst 𝒩 n₀ rb`: Appendix C, Step 4 ([SU04, Theorem 3]).
  `‖h‖_{L²(B_{rb})} ≤ C(‖X_n h‖_{C¹} + ‖h‖_{C¹(|x| ≥ rb)})`.

The norm of `X_n u` consists of the derivatives of `Xt n u` on `S² × S²` (as in `Strip`).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The layer estimate ((eq:layer) of the paper in sup norms) -/
def LayerEst (𝒩 : CausticClass) (n₀ : E3 → ℝ) (rb : ℝ) : Prop :=
  ∃ (δ ε : ℝ) (N : ℕ), 0 < δ ∧ 0 < ε ∧ ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n →
    CjBound N (n - n₀) ε → ∀ ρ : ℝ, rb ≤ ρ → ρ ≤ 𝒩.r₀ → ∀ u : E3 → ℝ, ContDiff ℝ ∞ u →
    (∀ x, ρ ≤ ‖x‖ → u x = 0) → ∀ A : ℝ,
    (∀ i ≤ s + 3, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 → ‖iteratedFDeriv ℝ i (Xt n u) q‖ ≤ A) →
    ∀ i ≤ s, ∀ x, ρ - δ ≤ ‖x‖ → ‖iteratedFDeriv ℝ i u x‖ ≤ C * A

/-- The estimate at the centre (Appendix C, Step 4) -/
def CenterEst (𝒩 : CausticClass) (n₀ : E3 → ℝ) (rb : ℝ) : Prop :=
  ∃ (ε C : ℝ) (N : ℕ), 0 < ε ∧ 0 ≤ C ∧ ∀ n, 𝒩.mem n → CjBound N (n - n₀) ε →
    ∀ h : E3 → ℝ, ContDiff ℝ ∞ h → (∀ x, 𝒩.r₀ ≤ ‖x‖ → h x = 0) → ∀ A B : ℝ,
    (∀ i ≤ 1, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 → ‖iteratedFDeriv ℝ i (Xt n h) q‖ ≤ A) →
    (∀ i ≤ 1, ∀ x, rb ≤ ‖x‖ → ‖iteratedFDeriv ℝ i h x‖ ≤ B) →
    Real.sqrt (∫ x in ball (0 : E3) rb, h x ^ 2) ≤ C * (A + B)

/-! ## Tools -/

lemma iter_zero_of_eventually {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) {x : E3}
    (h : ∀ᶠ y in 𝓝 x, f y = 0) (i : ℕ) : iteratedFDeriv ℝ i f x = 0 := by
  have e : f =ᶠ[𝓝 x] fun y => (0 : ℝ) • f y := h.mono fun y hy => by
    show f y = (0 : ℝ) • f y
    rw [zero_smul]; exact hy
  rw [(e.iteratedFDeriv ℝ i).eq_of_nhds,
    iteratedFDeriv_const_smul_apply' (hf.of_le (by exact_mod_cast le_top)).contDiffAt, zero_smul]

/-- If a smooth function vanishes for `|x| ≥ r`, all its derivatives vanish for `|x| ≥ r` (including the sphere) -/
lemma iter_zero_of_ge {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ x, r ≤ ‖x‖ → f x = 0) (i : ℕ) {x : E3} (hx : r ≤ ‖x‖) :
    iteratedFDeriv ℝ i f x = 0 := by
  have hint : ∀ y : E3, r < ‖y‖ → iteratedFDeriv ℝ i f y = 0 := fun y hy => by
    refine iter_zero_of_eventually hf ?_ i
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      using h0 z (le_of_lt hz)
  have hc : Continuous fun y => iteratedFDeriv ℝ i f y :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hcl : IsClosed {y : E3 | iteratedFDeriv ℝ i f y = 0} := isClosed_eq hc continuous_const
  have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
  have hmem : x ∈ closure {y : E3 | r < ‖y‖} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(1 + ε / (2 * ‖x‖)) • x, ?_, ?_⟩
    · have h1 : 0 < ε / (2 * ‖x‖) := by positivity
      rw [mem_setOf_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have : (1 + ε / (2 * ‖x‖)) * ‖x‖ = ‖x‖ + ε / 2 := by field_simp
      rw [this]; linarith
    · have e : x - (1 + ε / (2 * ‖x‖)) • x = (-(ε / (2 * ‖x‖))) • x := by
        rw [add_smul, one_smul, neg_smul]; abel
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      have : ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by field_simp
      rw [this]; linarith
  exact hcl.closure_subset_iff.2 (fun y hy => hint y hy) hmem

/-- On `S² × S²` the derivatives of `Xt` and `Gx` agree -/
lemma Xt_Gx_iter (n f : E3 → ℝ) (i : ℕ) {q : E6} (hq1 : ‖q.1‖ = 1) (hq2 : ‖q.2‖ = 1) :
    iteratedFDeriv ℝ i (Xt n f) q = iteratedFDeriv ℝ i (Gx n f) q := by
  have e : Xt n f =ᶠ[𝓝 q] Gx n f := by
    have o1 : IsOpen {q : E6 | 3 / 4 < ‖q.1‖ ^ 2 ∧ ‖q.1‖ ^ 2 < 5 / 4} := by
      have hc : Continuous fun q : E6 => ‖q.1‖ ^ 2 := by fun_prop
      exact isOpen_Ioo.preimage hc
    have o2 : IsOpen {q : E6 | 3 / 4 < ‖q.2‖ ^ 2 ∧ ‖q.2‖ ^ 2 < 5 / 4} := by
      have hc : Continuous fun q : E6 => ‖q.2‖ ^ 2 := by fun_prop
      exact isOpen_Ioo.preimage hc
    filter_upwards [o1.mem_nhds (by rw [mem_setOf_eq, hq1]; norm_num),
      o2.mem_nhds (by rw [mem_setOf_eq, hq2]; norm_num)] with y y1 y2
    rw [Gx, chS_one y1.1.le y1.2.le, chS_one y2.1.le y2.2.le, one_mul, one_mul]
  exact (e.iteratedFDeriv ℝ i).eq_of_nhds

/-- `Gx` is additive in the integrand -/
lemma Gx_add {𝒩 : CausticClass} {n u w : E3 → ℝ} (hn : 𝒩.mem n) (cu : Continuous u)
    (u0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → u x = 0) (cw : Continuous w) (w0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → w x = 0)
    (q : E6) : Gx n (fun x => u x + w x) q = Gx n u q + Gx n w q := by
  by_cases hq : chS q.1 = 0 ∨ chS q.2 = 0
  · have e1 : chS q.1 * chS q.2 = 0 := mul_eq_zero.2 hq
    rw [Gx, Gx, Gx, e1, zero_mul, zero_mul, zero_mul, add_zero]
  · push Not at hq
    rw [Gx, Gx, Gx, Xt, Xt, Xt,
      Xr_add hn.nic 𝒩.μ_pos 𝒩.r₀_lt cu u0 cw w0 (m0_eq hq.1).2 (m0_eq hq.2).2]
    ring

lemma sqrt_add_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

end PaperVerify.IM3

#print axioms PaperVerify.IM3.iter_zero_of_ge
#print axioms PaperVerify.IM3.Xt_Gx_iter
#print axioms PaperVerify.IM3.Gx_add
