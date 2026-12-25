import PaperVerify.IM3X2

/-!
# The enlarged class (used with (X2))

`ext 𝒩 c`: `M_j` is replaced by `M_j + c_j`, and `n₋`, `μ` are halved.
* `mem_ext_self`: `𝒩 ⊂ ext 𝒩 c` (for `c_j ≥ 0`);
* `mem_ext_add`: if `n₁ ∈ 𝒩`, the derivatives of `g = s(n₂ − n₁)` are `≤ c_j` and its `C¹` norm is
  small, then `n₁ + g ∈ ext 𝒩 c`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The enlarged class -/
noncomputable def ext (𝒩 : CausticClass) (c : ℕ → ℝ) : CausticClass where
  r₀ := 𝒩.r₀
  M := fun j => 𝒩.M j + c j
  nm := 𝒩.nm / 2
  μ := 𝒩.μ / 2
  r₀_pos := 𝒩.r₀_pos
  r₀_lt := 𝒩.r₀_lt
  nm_pos := half_pos 𝒩.nm_pos
  μ_pos := half_pos 𝒩.μ_pos

section

variable {𝒩 : CausticClass} {c : ℕ → ℝ} {n n₁ n₂ : E3 → ℝ}

lemma mem_ext_self (hc : ∀ j, 0 ≤ c j) (h : 𝒩.mem n) : (ext 𝒩 c).mem n := by
  refine ⟨h.1, fun x => ?_, h.2.2.1, fun j => (h.2.2.2.1 j).mono le_rfl ?_, fun x => ?_⟩
  · exact (half_le_self 𝒩.nm_pos.le).trans (h.2.1 x)
  · show 𝒩.M j ≤ 𝒩.M j + c j
    linarith [hc j]
  · exact (half_le_self 𝒩.μ_pos.le).trans (h.2.2.2.2 x)

lemma fd_sq {N : E3 → ℝ} (hN : Differentiable ℝ N) (x : E3) :
    fderiv ℝ (fun z => N z ^ 2) x x = 2 * N x * fderiv ℝ N x x := by
  have h := ((hN x).hasFDerivAt.pow 2).fderiv
  rw [h]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
theorem mem_ext_add (𝒩 : CausticClass) : ∃ ε : ℝ, 0 < ε ∧ ∀ (c : ℕ → ℝ) n₁ n₂, 𝒩.mem n₁ →
    𝒩.mem n₂ → ∀ s : ℝ, (∀ j, CjBound j (fun x => s * (n₂ x - n₁ x)) (c j)) →
    ∀ ε₁ : ℝ, CjBound 1 (fun x => s * (n₂ x - n₁ x)) ε₁ → ε₁ ≤ ε →
    (ext 𝒩 c).mem (fun x => n₁ x + s * (n₂ x - n₁ x)) := by
  have hμ := 𝒩.μ_pos
  have hnm := 𝒩.nm_pos
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = 6 * |𝒩.M 0| + 2 * |𝒩.M 1| + 4 := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKd]; positivity
  refine ⟨min (min 1 (𝒩.nm / 2)) (𝒩.μ / (2 * K)), lt_min (lt_min one_pos (by positivity))
    (by positivity), ?_⟩
  intro c n₁ n₂ h₁ h₂ s hg ε₁ hg1 hε
  have he1 : ε₁ ≤ 1 := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he2 : ε₁ ≤ 𝒩.nm / 2 := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have he3 : ε₁ ≤ 𝒩.μ / (2 * K) := hε.trans (min_le_right _ _)
  have he0 : 0 ≤ ε₁ := (norm_nonneg _).trans (hg1 0 (Nat.zero_le _) 0)
  obtain ⟨g, hgd⟩ : ∃ g : E3 → ℝ, g = fun x => s * (n₂ x - n₁ x) := ⟨_, rfl⟩
  rw [← hgd] at hg hg1
  have hgs : ContDiff ℝ ∞ g := by rw [hgd]; exact contDiff_const.mul (h₂.1.sub h₁.1)
  have hgx : ∀ x, g x = s * (n₂ x - n₁ x) := fun x => by rw [hgd]
  have hg0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → g x = 0 := fun x hx => by
    rw [hgx, h₁.nic.one x hx, h₂.nic.one x hx, sub_self, mul_zero]
  have hgabs : ∀ x, |g x| ≤ ε₁ := fun x => hg1.abs_le x
  have hNs : ContDiff ℝ ∞ (fun x => n₁ x + g x) := h₁.1.add hgs
  have e0 : (fun x => n₁ x + s * (n₂ x - n₁ x)) = fun x => n₁ x + g x := by
    funext x; rw [hgx]
  rw [e0]
  refine ⟨hNs, fun x => ?_, fun x hx => ?_, fun j i hi x => ?_, fun x => ?_⟩
  · show 𝒩.nm / 2 ≤ n₁ x + g x
    have := h₁.2.1 x
    have := (abs_le.1 (hgabs x)).1
    linarith
  · show n₁ x + g x = 1
    rw [hg0 x hx, h₁.nic.one x hx, add_zero]
  · have e : (fun x => n₁ x + g x) = n₁ + g := rfl
    rw [e, iteratedFDeriv_add_apply (h₁.1.of_le (by exact_mod_cast le_top)).contDiffAt
      (hgs.of_le (by exact_mod_cast le_top)).contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add (h₁.2.2.2.1 j i hi x) (hg j i hi x))
  · show 𝒩.μ / 2 ≤ 2 * (n₁ x + g x) ^ 2 + fderiv ℝ (fun y => (n₁ y + g y) ^ 2) x x
    have d1 : Differentiable ℝ n₁ := h₁.nic.diff
    have dg : Differentiable ℝ g := hgs.differentiable (by simp)
    have hnt := h₁.2.2.2.2 x
    rw [fd_sq d1] at hnt
    have h9 := fd_sq (d1.add dg) x
    simp only [Pi.add_apply] at h9
    rw [h9, fderiv_add (d1 x) (dg x), ContinuousLinearMap.add_apply]
    by_cases hx : 1 < ‖x‖
    · have hz : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt (continuous_const (y := 𝒩.r₀)) continuous_norm).mem_nhds
          (show 𝒩.r₀ < ‖x‖ by linarith [𝒩.r₀_lt])] with y hy using hg0 y (le_of_lt hy)
      have h4 : g x = 0 := hz.eq_of_nhds
      have h5 : fderiv ℝ g x = 0 := by rw [hz.fderiv_eq]; simp
      rw [h4, h5]
      simp only [add_zero, ContinuousLinearMap.zero_apply]
      linarith
    · push Not at hx
      have b0 : |n₁ x| ≤ |𝒩.M 0| := by
        rw [abs_of_pos (h₁.nic.pos x)]
        exact (h₁.nic.le x).trans (le_abs_self _)
      have b1 : |fderiv ℝ n₁ x x| ≤ |𝒩.M 1| := by
        have h6 := (fderiv ℝ n₁ x).le_opNorm x
        have h7 : ‖fderiv ℝ n₁ x‖ ≤ 𝒩.M 1 := by
          rw [← norm_iteratedFDeriv_one]; exact h₁.2.2.2.1 1 1 le_rfl x
        rw [Real.norm_eq_abs] at h6
        have h8 : ‖fderiv ℝ n₁ x‖ * ‖x‖ ≤ |𝒩.M 1| * 1 :=
          mul_le_mul (h7.trans (le_abs_self _)) hx (norm_nonneg _) (abs_nonneg _)
        linarith
      have b2 : |fderiv ℝ g x x| ≤ ε₁ := by
        have h6 := (fderiv ℝ g x).le_opNorm x
        have h7 : ‖fderiv ℝ g x‖ ≤ ε₁ := by
          rw [← norm_iteratedFDeriv_one]; exact hg1 1 le_rfl x
        rw [Real.norm_eq_abs] at h6
        have h8 : ‖fderiv ℝ g x‖ * ‖x‖ ≤ ε₁ * 1 := mul_le_mul h7 hx (norm_nonneg _) he0
        linarith
      have b3 := hgabs x
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = n₁ x := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v : ℝ, v = g x := ⟨_, rfl⟩
      obtain ⟨p, hp⟩ : ∃ p : ℝ, p = fderiv ℝ n₁ x x := ⟨_, rfl⟩
      obtain ⟨q, hq⟩ : ∃ q : ℝ, q = fderiv ℝ g x x := ⟨_, rfl⟩
      rw [← hp] at hnt b1
      rw [← hu] at hnt b0
      rw [← hv] at b3
      rw [← hq] at b2
      rw [← hu, ← hv, ← hp, ← hq]
      obtain ⟨m0, hm0⟩ : ∃ m0 : ℝ, m0 = |𝒩.M 0| := ⟨_, rfl⟩
      obtain ⟨m1, hm1⟩ : ∃ m1 : ℝ, m1 = |𝒩.M 1| := ⟨_, rfl⟩
      rw [← hm0] at b0 hKd
      rw [← hm1] at b1 hKd
      have hm00 : 0 ≤ m0 := by rw [hm0]; positivity
      have hm10 : 0 ≤ m1 := by rw [hm1]; positivity
      have hKε : K * ε₁ ≤ 𝒩.μ / 2 := by
        have := mul_le_mul_of_nonneg_left he3 hK.le
        have e : K * (𝒩.μ / (2 * K)) = 𝒩.μ / 2 := by field_simp
        linarith
      -- the difference is 2(2uv + v²) + 2(v p + (u+v) q)
      have ed : 2 * (u + v) ^ 2 + 2 * (u + v) * (p + q) =
          (2 * u ^ 2 + 2 * u * p) + (2 * (2 * u * v + v ^ 2) + 2 * (v * p + (u + v) * q)) := by ring
      rw [ed]
      have a1 : |u * v| ≤ m0 * ε₁ := by rw [abs_mul]; exact mul_le_mul b0 b3 (abs_nonneg _) hm00
      have a2 : v ^ 2 ≤ ε₁ := by
        have : v ^ 2 ≤ ε₁ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b3 2
        nlinarith
      have a3 : |v * p| ≤ ε₁ * m1 := by rw [abs_mul]; exact mul_le_mul b3 b1 (abs_nonneg _) he0
      have a4 : |(u + v) * q| ≤ (m0 + 1) * ε₁ := by
        rw [abs_mul]
        have : |u + v| ≤ m0 + 1 := (abs_add_le _ _).trans (by linarith)
        exact mul_le_mul this b2 (abs_nonneg _) (by linarith)
      have c1 := (abs_le.1 a1).1
      have c3 := (abs_le.1 a3).1
      have c4 := (abs_le.1 a4).1
      have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
      have eK : K * ε₁ = 6 * (m0 * ε₁) + 2 * (ε₁ * m1) + 4 * ε₁ := by rw [hKd]; ring
      nlinarith

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.mem_ext_self
#print axioms PaperVerify.IM3.mem_ext_add
