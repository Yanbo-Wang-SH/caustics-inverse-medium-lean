import PaperVerify.IM3CmainB
import PaperVerify.IM3Conv

/-!
# `‖f‖_{C^j} ≤ C φ^{1−θ}` (Sobolev embedding and interpolation): proof of `IM3CmainB.Interp`

Here `f = n₁ − n₂` and `φ = ‖f‖_{L²(Ω)}`. The Fourier transform is not used:
1. along one direction, `a_m = ‖∂_v^m g‖₂` satisfies `a_{m+1}² ≤ a_m a_{m+2}` (integration by parts), so
   `a_1^N ≤ a_0^{N−1} a_N`;
2. applying this once in each direction multiplies the exponent by `1 − 1/N` each time, which gives
   `‖∂_{v₁}⋯∂_{v_m} f‖₂ ≤ C φ^{1−θ}`;
3. `g = −Φ₀ * Δg` and `norm_conv_sq_le` give `sup|g| ≤ C‖Δg‖₂`.
-/

open MeasureTheory Metric Set Function Laplacian
open PaperVerify.PDE
open scoped ContDiff

namespace PaperVerify.IM3

/-- The directional derivative -/
noncomputable def dd (v : E3) (g : E3 → ℝ) : E3 → ℝ := fun x => fderiv ℝ g x v

/-- Successive directional derivatives -/
noncomputable def Dl : List E3 → (E3 → ℝ) → E3 → ℝ
  | [], g => g
  | v :: l, g => dd v (Dl l g)

/-- Smooth with support in `B̄_r` -/
def Sm (r : ℝ) (g : E3 → ℝ) : Prop := ContDiff ℝ ∞ g ∧ tsupport g ⊆ closedBall 0 r

lemma Sm.dd {r : ℝ} {g : E3 → ℝ} (h : Sm r g) (v : E3) : Sm r (dd v g) := by
  refine ⟨(h.1.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiff_const, ?_⟩
  refine (closure_mono fun x hx => ?_).trans ((tsupport_fderiv_subset ℝ).trans h.2)
  intro h0
  apply hx
  show fderiv ℝ g x v = 0
  rw [h0]; rfl

lemma Sm.Dl {r : ℝ} {g : E3 → ℝ} (h : Sm r g) : ∀ l, Sm r (Dl l g)
  | [] => h
  | v :: l => (h.Dl l).dd v

lemma Sm.hcs {r : ℝ} {g : E3 → ℝ} (h : Sm r g) : HasCompactSupport g :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport g) h.2

lemma Sm.c1 {r : ℝ} {g : E3 → ℝ} (h : Sm r g) : ContDiff ℝ 1 g := by
  exact_mod_cast contDiff_infty.1 h.1 1

lemma Sm.zero {r : ℝ} {g : E3 → ℝ} (h : Sm r g) {x : E3} (hx : r < ‖x‖) : g x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => by
    have := h.2 h'
    rw [mem_closedBall_zero_iff] at this
    linarith

/-- The `L²` norm -/
noncomputable def nL (g : E3 → ℝ) : ℝ := Real.sqrt (∫ x, g x ^ 2)

lemma nL_nonneg (g : E3 → ℝ) : 0 ≤ nL g := Real.sqrt_nonneg _

lemma nL_sq (g : E3 → ℝ) : nL g ^ 2 = ∫ x, g x ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

lemma Sm.int_sq {r : ℝ} {g : E3 → ℝ} (h : Sm r g) : Integrable fun x => g x ^ 2 := by
  have : HasCompactSupport fun x => g x ^ 2 := h.hcs.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  exact (h.1.continuous.pow 2).integrable_of_hasCompactSupport this

/-- `a_{1}² ≤ a_0 a_2` -/
lemma Sm.logconv {r : ℝ} {g : E3 → ℝ} (h : Sm r g) (v : E3) :
    nL (IM3.dd v g) ^ 2 ≤ nL g * nL (IM3.dd v (IM3.dd v g)) := by
  have h1 := h.dd v
  have h2 := h1.dd v
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ)
    (μ := (volume : Measure E3)) (f := g) (g := IM3.dd v g) (v := v)
    ((h1.1.continuous.mul h1.1.continuous).integrable_of_hasCompactSupport h1.hcs.mul_left)
    ((h.1.continuous.mul h2.1.continuous).integrable_of_hasCompactSupport h2.hcs.mul_left)
    ((h.1.continuous.mul h1.1.continuous).integrable_of_hasCompactSupport h1.hcs.mul_left)
    (fun x _ => h.c1.differentiable (by norm_num) x)
    (fun x _ => h1.c1.differentiable (by norm_num) x)
  have e : nL (IM3.dd v g) ^ 2 = -∫ x, g x * IM3.dd v (IM3.dd v g) x := by
    rw [nL_sq]
    have : ∫ x, IM3.dd v g x ^ 2 = ∫ x, fderiv ℝ g x v * IM3.dd v g x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by
        show IM3.dd v g x ^ 2 = IM3.dd v g x * IM3.dd v g x
        ring)
    rw [this]
    have ibp' : ∫ x, g x * IM3.dd v (IM3.dd v g) x = -∫ x, fderiv ℝ g x v * IM3.dd v g x := ibp
    rw [ibp', neg_neg]
  have cs := norm_integral_sq_le (μ := (volume : Measure E3))
    (F := fun x => g x * IM3.dd v (IM3.dd v g) x) (f := fun x => |g x|)
    (g := fun x => |IM3.dd v (IM3.dd v g) x|)
    (fun x => by rw [Real.norm_eq_abs, abs_mul]) (by simpa using h.int_sq) (by simpa using h2.int_sq)
  simp only [sq_abs] at cs
  rw [← nL_sq, ← nL_sq, ← mul_pow] at cs
  rw [e]
  have h3 := (abs_le_of_sq_le_sq' cs (mul_nonneg (nL_nonneg _) (nL_nonneg _))).2
  exact (neg_le_abs _).trans h3

/-- A log-convex sequence: `a_1^N ≤ a_0^{N−1} a_N` -/
lemma logconv_seq {a : ℕ → ℝ} (h0 : ∀ m, 0 ≤ a m) (h : ∀ m, a (m + 1) ^ 2 ≤ a m * a (m + 2))
    (N : ℕ) : a 1 ^ (N + 1) ≤ a 0 ^ N * a (N + 1) := by
  rcases (h0 1).eq_or_lt with h1 | h1
  · rw [← h1, zero_pow (Nat.succ_ne_zero N)]
    exact mul_nonneg (pow_nonneg (h0 0) _) (h0 _)
  have hpos : ∀ m, 0 < a m ∧ 0 < a (m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, h1⟩
      rcases (h0 0).eq_or_lt with h2 | h2
      · have := h 0
        rw [← h2, zero_mul] at this
        nlinarith [pow_pos h1 2]
      · exact h2
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rcases (h0 (m + 2)).eq_or_lt with h2 | h2
      · have := h m
        rw [← h2, mul_zero] at this
        nlinarith [pow_pos ih.2 2]
      · exact h2
  have hr : ∀ m, a 1 * a m ≤ a 0 * a (m + 1) := by
    intro m
    induction m with
    | zero => rw [mul_comm]
    | succ m ih =>
      have h2 := h m
      have p := hpos m
      have : a 1 * a (m + 1) * a m ≤ a 0 * a (m + 2) * a m := by nlinarith [h0 0]
      exact le_of_mul_le_mul_right this p.1
  induction N with
  | zero => simp
  | succ N ih =>
    calc a 1 ^ (N + 1 + 1) = a 1 ^ (N + 1) * a 1 := pow_succ _ _
      _ ≤ a 0 ^ N * a (N + 1) * a 1 := mul_le_mul_of_nonneg_right ih h1.le
      _ = a 0 ^ N * (a 1 * a (N + 1)) := by ring
      _ ≤ a 0 ^ N * (a 0 * a (N + 1 + 1)) := mul_le_mul_of_nonneg_left (hr _) (pow_nonneg (h0 0) _)
      _ = _ := by ring

/-- `‖∂_v g‖₂^{N+1} ≤ ‖g‖₂^N ‖∂_v^{N+1} g‖₂` -/
lemma Sm.interp1 {r : ℝ} {g : E3 → ℝ} (h : Sm r g) (v : E3) (N : ℕ) :
    nL (IM3.dd v g) ^ (N + 1) ≤ nL g ^ N * nL (IM3.Dl (List.replicate (N + 1) v) g) :=
  logconv_seq (a := fun m => nL (IM3.Dl (List.replicate m v) g)) (fun _ => nL_nonneg _)
    (fun m => (h.Dl (List.replicate m v)).logconv v) N

/-! ## Relation with `iteratedFDeriv` -/

lemma Dl_eq {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) : ∀ (i : ℕ) (m : Fin i → E3) (x : E3),
    Dl (List.ofFn m) g x = iteratedFDeriv ℝ i g x m := by
  intro i
  induction i with
  | zero => intro m x; simp [Dl]
  | succ i ih =>
    intro m x
    rw [List.ofFn_succ, iteratedFDeriv_succ_apply_left]
    show fderiv ℝ (Dl (List.ofFn fun j => m j.succ) g) x (m 0) = _
    have e : Dl (List.ofFn fun j => m j.succ) g =
        fun y => iteratedFDeriv ℝ i g y (fun j => m j.succ) := funext fun y => ih _ y
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ i g) x :=
      (hg.differentiable_iteratedFDeriv (m := i) (by exact_mod_cast WithTop.coe_lt_top i)) x
    rw [e]
    have h2 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E3) ℝ
      (fun j => m j.succ)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    have e2 : (fun y => iteratedFDeriv ℝ i g y (fun j => m j.succ)) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E3) ℝ (fun j => m j.succ)) ∘
        iteratedFDeriv ℝ i g := rfl
    rw [e2, h2]
    rfl

lemma Dl_le {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) {j : ℕ} {A : ℝ} (hA : CjBound j g A) (l : List E3)
    (hl : l.length ≤ j) (hl1 : ∀ v ∈ l, ‖v‖ ≤ 1) (x : E3) : |Dl l g x| ≤ A := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _) x)
  have e : l = List.ofFn (fun i : Fin l.length => l.get i) := (List.ofFn_get l).symm
  rw [e, Dl_eq hg, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have h1 : ∏ i : Fin l.length, ‖l.get i‖ ≤ 1 := by
    calc ∏ i : Fin l.length, ‖l.get i‖ ≤ ∏ _i : Fin l.length, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hl1 _ (List.get_mem l i)
      _ = 1 := by simp
  calc _ ≤ A * 1 := mul_le_mul (hA _ hl x) h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hA0
    _ = A := mul_one A

/-- Conversely, a bound uniform over lists of unit vectors gives `CjBound` -/
lemma cjBound_of_Dl {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) {j : ℕ} {A : ℝ} (hA0 : 0 ≤ A)
    (h : ∀ l : List E3, l.length ≤ j → (∀ v ∈ l, ‖v‖ ≤ 1) → ∀ x, |Dl l g x| ≤ A) :
    CjBound j g A := by
  intro i hi x
  refine ContinuousMultilinearMap.opNorm_le_bound hA0 fun m => ?_
  have e : m = fun a => ‖m a‖ • (‖m a‖⁻¹ • m a) := by
    funext a
    rcases eq_or_ne (m a) 0 with h0 | h0
    · simp [h0]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
  have h1 : iteratedFDeriv ℝ i g x m =
      (∏ a, ‖m a‖) • iteratedFDeriv ℝ i g x (fun a => ‖m a‖⁻¹ • m a) := by
    conv_lhs => rw [e]
    exact ContinuousMultilinearMap.map_smul_univ _ _ _
  rw [h1, norm_smul, mul_comm, ← Dl_eq hg, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)]
  refine mul_le_mul_of_nonneg_right (h _ (by simpa using hi) (fun v hv => ?_) x)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hv
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_le_one

/-! ## The supremum is controlled by the `L²` norm of the Laplacian -/

lemma Sm.sup_le {g : E3 → ℝ} {r : ℝ} (hr : r < 1) (h : Sm r g) (x : E3) :
    g x ^ 2 ≤ Jc 1 * ∫ y, (Δ g y) ^ 2 := by
  have h2 : ContDiff ℝ 2 g := by exact_mod_cast contDiff_infty.1 h.1 2
  have hc : ContDiff ℝ 2 fun y => (g y : ℂ) := Complex.ofRealCLM.contDiff.comp h2
  have hcs : HasCompactSupport fun y => (g y : ℂ) :=
    h.hcs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have e : ∀ y, Δ (fun y => (g y : ℂ)) y = ((Δ g y : ℝ) : ℂ) := fun y =>
    laplacian_clm_comp Complex.ofRealCLM h2 y
  have hrep := helm_rep finE3 0 hc hcs x
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero] at hrep
  simp_rw [e] at hrep
  have hL : Continuous fun y => ((Δ g y : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (laplacian_continuous h2)
  have hLs : HasCompactSupport fun y => ((Δ g y : ℝ) : ℂ) := by
    refine HasCompactSupport.intro h.hcs.isCompact fun y hy => ?_
    rw [laplacian_eq_zero_of_notMem_tsupport hy]; simp
  have hb := norm_conv_sq_le 0 (hL.memLp_of_hasCompactSupport hLs) (ρ := 1) (fun y hy => by
    have : y ∉ tsupport g := fun h' => by
      have := h.2 h'
      rw [mem_closedBall_zero_iff] at this
      linarith
    rw [laplacian_eq_zero_of_notMem_tsupport this]; simp) x
  have e2 : conv 0 (fun y => ((Δ g y : ℝ) : ℂ)) x = -(g x : ℂ) := hrep
  rw [e2, norm_neg] at hb
  simpa [Complex.norm_real] using hb

lemma laplacian_eq_dd {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) (x : E3) :
    Δ g x = ∑ i, dd (bas E3 i) (dd (bas E3 i) g) x := by
  have h2 : ContDiff ℝ 2 g := by exact_mod_cast contDiff_infty.1 hg 2
  rw [laplacian_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((h2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  show _ = fderiv ℝ (fun y => fderiv ℝ g y (bas E3 i)) x (bas E3 i)
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-! ## Assembly -/

lemma diff_Sm {𝒩 : CausticClass} {n₁ n₂ : E3 → ℝ} (h₁ : 𝒩.mem n₁) (h₂ : 𝒩.mem n₂) :
    Sm 𝒩.r₀ (n₁ - n₂) := by
  refine ⟨h₁.1.sub h₂.1, closure_minimal (fun x hx => ?_) isClosed_closedBall⟩
  rw [mem_closedBall_zero_iff]
  by_contra hc
  push Not at hc
  exact hx (by simp [h₁.2.2.1 x hc.le, h₂.2.2.1 x hc.le])

lemma nL_eq_L2Omega {g : E3 → ℝ} {r : ℝ} (hr : r < 1) (h : Sm r g) : L2Omega g = nL g := by
  rw [L2Omega, nL, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  have : 1 ≤ ‖x‖ := by simpa using hx
  rw [h.zero (by linarith)]; simp

lemma nL_le_of_bound {g : E3 → ℝ} {r A : ℝ} (hr : r < 1) (h : Sm r g)
    (hA : ∀ x, |g x| ≤ A) : nL g ≤ A * Real.sqrt (volume.real (ball (0 : E3) 1)) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  rw [← nL_eq_L2Omega hr h, L2Omega]
  have h1 : ∫ x in ball (0 : E3) 1, g x ^ 2 ≤ ∫ _x in ball (0 : E3) 1, A ^ 2 :=
    setIntegral_mono h.int_sq.integrableOn (integrableOn_const measure_ball_lt_top.ne) fun x => by
      show g x ^ 2 ≤ A ^ 2
      rw [← sq_abs (g x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hA x) 2
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
  calc _ ≤ Real.sqrt (A ^ 2 * volume.real (ball (0 : E3) 1)) := Real.sqrt_le_sqrt h1
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA0]

/-- Lowering the exponent: if `0 ≤ φ ≤ Φ` and `e ≤ e'`, then `φ^{e'} ≤ C φ^e` -/
lemma rpow_lower {φ Φ e e' : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Φ) (he0 : 0 < e) (he : e ≤ e') :
    φ ^ e' ≤ Φ ^ (e' - e) * φ ^ e := by
  rcases h0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow he0.ne', mul_zero]
  · have : φ ^ e' = φ ^ (e' - e) * φ ^ e := by rw [← Real.rpow_add h]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0 h1 (by linarith)) (Real.rpow_nonneg h0 _)

/-- `L²` interpolation: `‖∂_{v₁}⋯∂_{v_m} f‖₂ ≤ C φ^{1−θ}` -/
lemma l2_interp (𝒩 : CausticClass) (m : ℕ) : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ → ∀ l : List E3, l.length = m → (∀ v ∈ l, ‖v‖ ≤ 1) →
      nL (Dl l (n₁ - n₂)) ≤ C * L2Omega (n₁ - n₂) ^ (1 - θ) := by
  set W := Real.sqrt (volume.real (ball (0 : E3) 1)) with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  set Φ := 2 * |𝒩.M 0| * W with hΦ
  have hΦ0 : 0 ≤ Φ := by positivity
  have hφΦ : ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ → L2Omega (n₁ - n₂) ≤ Φ := by
    intro n₁ n₂ h₁ h₂
    have hs := diff_Sm h₁ h₂
    rw [nL_eq_L2Omega 𝒩.r₀_lt hs]
    refine nL_le_of_bound 𝒩.r₀_lt hs fun x => ?_
    have := Dl_le hs.1 (𝒩.diff_bound 0 h₁ h₂) [] (by simp) (by simp) x
    exact this.trans (by linarith [le_abs_self (𝒩.M 0)])
  induction m with
  | zero =>
    intro θ hθ0 hθ1
    refine ⟨Φ ^ (1 - (1 - θ)), Real.rpow_nonneg hΦ0 _, fun n₁ n₂ h₁ h₂ l hl _ => ?_⟩
    rw [List.length_eq_zero_iff.1 hl]
    show nL (n₁ - n₂) ≤ _
    rw [← nL_eq_L2Omega 𝒩.r₀_lt (diff_Sm h₁ h₂)]
    have := rpow_lower (L2Omega_nonneg (n₁ - n₂)) (hφΦ n₁ n₂ h₁ h₂) (by linarith : 0 < 1 - θ)
      (by linarith : 1 - θ ≤ 1)
    rwa [Real.rpow_one] at this
  | succ m ih =>
    intro θ hθ0 hθ1
    obtain ⟨C, hC0, hC⟩ := ih (θ / 2) (by linarith) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / θ)
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    set A := 2 * |𝒩.M (m + (N + 1))| * W with hA
    have hA0 : 0 ≤ A := by positivity
    set b : ℝ := (N : ℝ) / (N + 1) with hb
    have hb0 : 0 ≤ b := by positivity
    have hb1 : 1 - θ / 2 ≤ b := by
      rw [hb, le_div_iff₀ hN1]
      rw [div_lt_iff₀ hθ0] at hN
      nlinarith
    have hb2 : b ≤ 1 := by rw [hb, div_le_one hN1]; linarith
    set e := (1 - θ / 2) * b with he
    have he1 : 1 - θ ≤ e := by nlinarith
    refine ⟨C ^ b * A ^ (1 / ((N : ℝ) + 1)) * Φ ^ (e - (1 - θ)),
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hC0 _) (Real.rpow_nonneg hA0 _))
        (Real.rpow_nonneg hΦ0 _), fun n₁ n₂ h₁ h₂ l hl hl1 => ?_⟩
    obtain ⟨v, l', rfl⟩ : ∃ v l', l = v :: l' := by
      cases l with
      | nil => simp at hl
      | cons v l' => exact ⟨v, l', rfl⟩
    have hl' : l'.length = m := by simpa using hl
    have hv : ‖v‖ ≤ 1 := hl1 v (by simp)
    have hl1' : ∀ w ∈ l', ‖w‖ ≤ 1 := fun w hw => hl1 w (by simp [hw])
    have hs := diff_Sm h₁ h₂
    set φ := L2Omega (n₁ - n₂) with hφ
    have hφ0 : 0 ≤ φ := L2Omega_nonneg _
    have hg := hs.Dl l'
    set g := Dl l' (n₁ - n₂) with hgd
    have i1 := hg.interp1 v N
    have i2 : nL (Dl (List.replicate (N + 1) v) g) ≤ A := by
      have hs' := hg.Dl (List.replicate (N + 1) v)
      refine nL_le_of_bound 𝒩.r₀_lt hs' fun x => ?_
      have e1 : ∀ q : ℕ, Dl (List.replicate q v) g = Dl (List.replicate q v ++ l') (n₁ - n₂) := by
        intro q
        induction q with
        | zero => rfl
        | succ q ihq =>
          show dd v (Dl (List.replicate q v) g) = dd v (Dl (List.replicate q v ++ l') (n₁ - n₂))
          rw [ihq]
      rw [e1]
      refine (Dl_le hs.1 (𝒩.diff_bound (m + (N + 1)) h₁ h₂) _ (by simp [hl']; omega)
        (fun w hw => ?_) x).trans (by linarith [le_abs_self (𝒩.M (m + (N + 1)))])
      rcases List.mem_append.1 hw with h | h
      · rw [List.eq_of_mem_replicate h]; exact hv
      · exact hl1' w h
    have i3 := hC n₁ n₂ h₁ h₂ l' hl' hl1'
    have p1 := nL_nonneg (dd v g)
    have p2 := nL_nonneg g
    have i4 : nL (dd v g) ^ (N + 1) ≤ (C * φ ^ (1 - θ / 2)) ^ N * A :=
      i1.trans (mul_le_mul (pow_le_pow_left₀ p2 i3 N) i2 (nL_nonneg _) (by positivity))
    have i5 : nL (dd v g) ≤ ((C * φ ^ (1 - θ / 2)) ^ N * A) ^ (1 / ((N : ℝ) + 1)) := by
      have := Real.rpow_le_rpow (by positivity) i4 (by positivity : 0 ≤ 1 / ((N : ℝ) + 1))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul p1, Nat.cast_add, Nat.cast_one,
        mul_one_div_cancel hN1.ne', Real.rpow_one] at this
    show nL (dd v g) ≤ _
    refine i5.trans ?_
    have hφe : 0 ≤ φ ^ (1 - θ / 2) := Real.rpow_nonneg hφ0 _
    rw [Real.mul_rpow (by positivity) hA0, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div, ← hb, Real.mul_rpow hC0 hφe, ← Real.rpow_mul hφ0, ← he]
    have h6 := rpow_lower hφ0 (hφΦ n₁ n₂ h₁ h₂) (by linarith : 0 < 1 - θ) he1
    have h7 : 0 ≤ C ^ b * A ^ (1 / ((N : ℝ) + 1)) :=
      mul_nonneg (Real.rpow_nonneg hC0 _) (Real.rpow_nonneg hA0 _)
    calc C ^ b * φ ^ e * A ^ (1 / ((N : ℝ) + 1)) = C ^ b * A ^ (1 / ((N : ℝ) + 1)) * φ ^ e := by ring
      _ ≤ C ^ b * A ^ (1 / ((N : ℝ) + 1)) * (Φ ^ (e - (1 - θ)) * φ ^ (1 - θ)) :=
          mul_le_mul_of_nonneg_left h6 h7
      _ = _ := by ring

/-- Supremum bound for a single order -/
lemma sup_interp (𝒩 : CausticClass) (m : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ → ∀ l : List E3, l.length = m → (∀ v ∈ l, ‖v‖ ≤ 1) →
      ∀ x, |Dl l (n₁ - n₂) x| ≤ C * L2Omega (n₁ - n₂) ^ (1 - θ) := by
  obtain ⟨C, hC0, hC⟩ := l2_interp 𝒩 (m + 2) θ hθ0 hθ1
  set d : ℝ := (Fintype.card (Fin (Module.finrank ℝ E3)) : ℝ) with hd
  refine ⟨Real.sqrt (Jc 1 * (d * (d * C ^ 2))), Real.sqrt_nonneg _,
    fun n₁ n₂ h₁ h₂ l hl hl1 x => ?_⟩
  have hs := diff_Sm h₁ h₂
  have hg := hs.Dl l
  set g := Dl l (n₁ - n₂) with hgd
  set P := L2Omega (n₁ - n₂) ^ (1 - θ) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg (L2Omega_nonneg _) _
  have hb1 : ∀ i, ‖bas E3 i‖ ≤ 1 := fun i => ((bas E3).orthonormal.1 i).le
  have h1 := hg.sup_le 𝒩.r₀_lt x
  have hi : ∀ i, Integrable fun y => dd (bas E3 i) (dd (bas E3 i) g) y ^ 2 := fun i =>
    ((hg.dd _).dd _).int_sq
  have h2 : ∫ y, (Δ g y) ^ 2 ≤ d * (d * (C * P) ^ 2) := by
    have h3 : ∫ y, (Δ g y) ^ 2 ≤ ∫ y, d * ∑ i, dd (bas E3 i) (dd (bas E3 i) g) y ^ 2 := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        ((integrable_finsetSum _ fun i _ => hi i).const_mul d)
        (Filter.Eventually.of_forall fun y => ?_)
      show (Δ g y) ^ 2 ≤ d * ∑ i, dd (bas E3 i) (dd (bas E3 i) g) y ^ 2
      rw [laplacian_eq_dd hg.1]
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i => dd (bas E3 i) (dd (bas E3 i) g) y)
      simpa [hd] using this
    refine h3.trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h4 : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E3))),
        ∫ y, dd (bas E3 i) (dd (bas E3 i) g) y ^ 2 ≤ (C * P) ^ 2 := fun i _ => by
      rw [← nL_sq]
      refine pow_le_pow_left₀ (nL_nonneg _) ?_ 2
      refine hC n₁ n₂ h₁ h₂ (bas E3 i :: bas E3 i :: l) (by simp [hl]) fun w hw => ?_
      simp only [List.mem_cons] at hw
      rcases hw with h | h | h
      · rw [h]; exact hb1 i
      · rw [h]; exact hb1 i
      · exact hl1 w h
    refine (Finset.sum_le_sum h4).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have h5 : g x ^ 2 ≤ Jc 1 * (d * (d * C ^ 2)) * P ^ 2 := by
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (Jc_nonneg 1)).trans (le_of_eq (by ring)))
  have hK : 0 ≤ Jc 1 * (d * (d * C ^ 2)) := mul_nonneg (Jc_nonneg 1) (by positivity)
  have h6 : |g x| ^ 2 ≤ (Real.sqrt (Jc 1 * (d * (d * C ^ 2))) * P) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt hK]; exact h5
  exact (abs_le_of_sq_le_sq' h6 (by positivity)).2

/-- **The interpolation inequality**: the hypothesis `Interp` of `IM3CmainB` holds -/
theorem interp (𝒩 : CausticClass) : Interp 𝒩 := by
  intro j θ hθ0 hθ1
  choose C hC0 hC using fun m => sup_interp 𝒩 m hθ0 hθ1
  refine ⟨∑ m ∈ Finset.range (j + 1), C m, fun n₁ n₂ h₁ h₂ => ?_⟩
  have hP0 : 0 ≤ L2Omega (n₁ - n₂) ^ (1 - θ) := Real.rpow_nonneg (L2Omega_nonneg _) _
  refine cjBound_of_Dl (diff_Sm h₁ h₂).1
    (mul_nonneg (Finset.sum_nonneg fun m _ => hC0 m) hP0) fun l hl hl1 x => ?_
  refine (hC l.length n₁ n₂ h₁ h₂ l rfl hl1 x).trans (mul_le_mul_of_nonneg_right ?_ hP0)
  exact Finset.single_le_sum (f := C) (fun m _ => hC0 m) (Finset.mem_range.2 (by omega))

/-- **Theorem 2.2 (b), conditional version**: assumes only (eq:small), (eq:xray) and prop:lin of the paper -/
theorem cmainB_of' (𝒩 : CausticClass) {X : (E3 → ℝ) → (E3 → ℝ) → ℝ} {Ns : ℕ} {ε₁ : ℝ}
    (hX0 : ∀ n₁ n₂, 0 ≤ X n₁ n₂) (hS : Small 𝒩 ε₁) (hXr : Xray 𝒩 X ε₁) (hL : Lin 𝒩 X Ns) :
    CmainB 𝒩 ε₁ := cmainB_of 𝒩 hX0 hS hXr hL (interp 𝒩)

end PaperVerify.IM3

#print axioms PaperVerify.IM3.interp
#print axioms PaperVerify.IM3.cmainB_of'
