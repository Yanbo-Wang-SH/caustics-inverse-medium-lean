import PaperVerify.ODE.CkBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two general tools (used for prop:lin)

* `paramInt`: if `F` is smooth on `ℝ × V`, then `g(q) = ∫₀¹ F(s,q) ds` is smooth and
  `‖D^i g‖ ≤ sup ‖D^i F‖`;
* `landau`: for a smooth real-valued function with bounded derivatives,
  `‖D^j g‖ ≤ C(N) S^{1−j/N} A^{j/N}` for `j ≤ N`, where `S ≥ sup|g|` and `A ≥ sup‖D^N g‖`
  (interpolation inequality for sup norms).
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## Integrals with a parameter -/

/-- The derivative of order `i` in `q` at fixed `s` -/
lemma slice_iter {F : ℝ × V → ℝ} (hF : ContDiff ℝ ∞ F) (i : ℕ) (s : ℝ) (q : V) :
    iteratedFDeriv ℝ i (fun q => F (s, q)) q =
      (iteratedFDeriv ℝ i F (s, q)).compContinuousLinearMap
        fun _ => ContinuousLinearMap.inr ℝ ℝ V := by
  have h1 : (fun q => F (s, q)) = (fun z => F ((s, (0 : V)) + z)) ∘ ContinuousLinearMap.inr ℝ ℝ V := by
    funext q; simp
  have h2 : ContDiff ℝ ∞ fun z => F ((s, (0 : V)) + z) := hF.comp (contDiff_const.add contDiff_id)
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ h2 q (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp

lemma slice_norm {F : ℝ × V → ℝ} (hF : ContDiff ℝ ∞ F) (i : ℕ) (s : ℝ) (q : V) :
    ‖iteratedFDeriv ℝ i (fun q => F (s, q)) q‖ ≤ ‖iteratedFDeriv ℝ i F (s, q)‖ := by
  have h1 : (fun q => F (s, q)) = (fun z => F ((s, (0 : V)) + z)) ∘ ContinuousLinearMap.inr ℝ ℝ V := by
    funext q; simp
  have h2 : ContDiff ℝ ∞ fun z => F ((s, (0 : V)) + z) := hF.comp (contDiff_const.add contDiff_id)
  rw [h1]
  refine (ODE.norm_iteratedFDeriv_comp_contraction h2 _ (ContinuousLinearMap.norm_inr_le_one ℝ ℝ V)
    q (by exact_mod_cast le_top)).trans ?_
  rw [iteratedFDeriv_comp_add_left]
  simp

lemma slice_cont {F : ℝ × V → ℝ} (hF : ContDiff ℝ ∞ F) (i : ℕ) :
    Continuous fun p : ℝ × V => iteratedFDeriv ℝ i (fun q => F (p.1, q)) p.2 := by
  simp_rw [slice_iter hF]
  have hL : Continuous fun f : ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ × V) ℝ =>
      f.compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ V :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin i => ContinuousLinearMap.inr ℝ ℝ V)).continuous
  exact hL.comp
      (hF.continuous_iteratedFDeriv (by exact_mod_cast le_top))

/-- Differentiation under the integral sign, abstract form -/
lemma fd_int {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂] (C : W₁ ≃ₗᵢ[ℝ] (V →L[ℝ] W₂))
    {f : ℝ → V → W₂} {g : ℝ → V → W₁} (hf : ∀ q, Continuous fun s => f s q)
    (hg : Continuous fun p : ℝ × V => g p.1 p.2) (hd : ∀ s q, HasFDerivAt (f s) (C (g s q)) q)
    (q₀ : V) : HasFDerivAt (fun q => ∫ s in Ioc (0 : ℝ) 1, f s q)
      (C (∫ s in Ioc (0 : ℝ) 1, g s q₀)) q₀ := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall q₀ 1)).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ closedBall q₀ 1) hg.continuousOn
  have hfi : ∀ q, IntegrableOn (fun s => f s q) (Ioc (0 : ℝ) 1) := fun q =>
    ((hf q).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hgc : ∀ q, Continuous fun s => g s q := fun q => hg.comp (continuous_id.prodMk continuous_const)
  have hgi : IntegrableOn (fun s => g s q₀) (Ioc (0 : ℝ) 1) :=
    ((hgc q₀).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h1 := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume.restrict (Ioc (0:ℝ) 1))
    (F := fun q s => f s q) (F' := fun q s => C (g s q))
    (x₀ := q₀) (s := ball q₀ 1) (bound := fun _ => B) (ball_mem_nhds q₀ one_pos)
    (Eventually.of_forall fun q => (hfi q).aestronglyMeasurable) (hfi q₀)
    (C.continuous.comp_aestronglyMeasurable hgi.aestronglyMeasurable) ?_
    (integrable_const _) (Eventually.of_forall fun s q _ => hd s q)
  · have h2 := C.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hgi
    rw [show C (∫ s in Ioc (0 : ℝ) 1, g s q₀) = ∫ s in Ioc (0 : ℝ) 1, C (g s q₀) from h2.symm]
    exact h1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs q hq
    rw [C.norm_map]
    exact hB (s, q) ⟨Ioc_subset_Icc_self hs, ball_subset_closedBall hq⟩

theorem paramInt {F : ℝ × V → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun q => ∫ s in Ioc (0 : ℝ) 1, F (s, q)) ∧
    ∀ (i : ℕ) (B : ℝ), (∀ s ∈ Icc (0 : ℝ) 1, ∀ q, ‖iteratedFDeriv ℝ i F (s, q)‖ ≤ B) →
      ∀ q, ‖iteratedFDeriv ℝ i (fun q => ∫ s in Ioc (0 : ℝ) 1, F (s, q)) q‖ ≤ B := by
  set g : V → ℝ := fun q => ∫ s in Ioc (0 : ℝ) 1, F (s, q) with hg
  set p : V → FormalMultilinearSeries ℝ V ℝ := fun q i =>
    ∫ s in Ioc (0 : ℝ) 1, iteratedFDeriv ℝ i (fun q => F (s, q)) q with hp
  have hint : ∀ i q, IntegrableOn (fun s => iteratedFDeriv ℝ i (fun q => F (s, q)) q)
      (Ioc (0 : ℝ) 1) := fun i q => by
    have hc : Continuous fun s : ℝ => iteratedFDeriv ℝ i (fun q => F (s, q)) q :=
      (slice_cont hF i).comp (continuous_id.prodMk continuous_const)
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hsm : ∀ s, ContDiff ℝ ∞ fun q => F (s, q) := fun s => hF.comp (contDiff_const.prodMk contDiff_id)
  have hder : ∀ i q, HasFDerivAt (fun q => p q i) (p q (i + 1)).curryLeft q := by
    intro i q₀
    refine fd_int (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => V) ℝ)
      (f := fun s q => iteratedFDeriv ℝ i (fun q => F (s, q)) q)
      (g := fun s q => iteratedFDeriv ℝ (i + 1) (fun q => F (s, q)) q)
      (fun q => (slice_cont hF i).comp (continuous_id.prodMk continuous_const))
      (slice_cont hF (i + 1)) (fun s q => ?_) q₀
    have h2 := ((hsm s).differentiable_iteratedFDeriv (m := i)
      (by exact_mod_cast WithTop.coe_lt_top i) q).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at h2
  have hT : HasFTaylorSeriesUpTo (∞ : WithTop ℕ∞) g p := by
    refine ⟨fun q => ?_, fun m _ q => hder m q, fun m _ => ?_⟩
    · show (p q 0).curry0 = g q
      have h3 := (continuousMultilinearCurryFin0 ℝ V ℝ).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
        (hint 0 q)
      refine h3.symm.trans ?_
      rfl
    · exact continuous_iff_continuousAt.2 fun q => (hder m q).continuousAt
  refine ⟨HasFTaylorSeriesUpTo.contDiff (n := ⊤) hT, fun i B hB q => ?_⟩
  rw [← hT.eq_iteratedFDeriv (by exact_mod_cast le_top) q]
  have h4 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0 : ℝ) 1)
    (f := fun s => iteratedFDeriv ℝ i (fun q => F (s, q)) q) (C := B) (by simp)
    fun s hs => (slice_norm hF i s q).trans (hB s (Ioc_subset_Icc_self hs) q)
  simpa using h4

/-! ## Interpolation -/

/-- A log-convex sequence -/
lemma logconv_mid {a : ℕ → ℝ} (h0 : ∀ m, 0 ≤ a m) (h : ∀ m, a (m + 1) ^ 2 ≤ a m * a (m + 2)) :
    ∀ m, a m ^ (m + 1) ≤ a 0 * a (m + 1) ^ m := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rcases (h0 (m + 1)).eq_or_lt with h1 | h1
    · rw [← h1, zero_pow (Nat.succ_ne_zero _)]
      exact mul_nonneg (h0 0) (pow_nonneg (h0 _) _)
    · have e1 : a (m + 1) ^ m * a (m + 1) ^ (m + 2) ≤ a (m + 1) ^ m * (a 0 * a (m + 2) ^ (m + 1)) := by
        calc a (m + 1) ^ m * a (m + 1) ^ (m + 2) = (a (m + 1) ^ 2) ^ (m + 1) := by ring
          _ ≤ (a m * a (m + 2)) ^ (m + 1) := pow_le_pow_left₀ (sq_nonneg _) (h m) _
          _ = a m ^ (m + 1) * a (m + 2) ^ (m + 1) := mul_pow _ _ _
          _ ≤ a 0 * a (m + 1) ^ m * a (m + 2) ^ (m + 1) :=
              mul_le_mul_of_nonneg_right ih (pow_nonneg (h0 _) _)
          _ = _ := by ring
      exact le_of_mul_le_mul_left e1 (pow_pos h1 m)

lemma logconv_gen {a : ℕ → ℝ} (h0 : ∀ m, 0 ≤ a m) (h : ∀ m, a (m + 1) ^ 2 ≤ a m * a (m + 2))
    (j d : ℕ) : a j ^ (j + d) ≤ a 0 ^ d * a (j + d) ^ j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rcases Nat.eq_zero_or_pos (j + d) with hz | hz
    · obtain ⟨rfl, rfl⟩ : j = 0 ∧ d = 0 := by omega
      simp
    · have hm := logconv_mid h0 h (j + d)
      have a0 := h0 0
      have aN := h0 (j + (d + 1))
      refine le_of_pow_le_pow_left₀ hz.ne' (mul_nonneg (pow_nonneg a0 _) (pow_nonneg aN _)) ?_
      calc (a j ^ (j + (d + 1))) ^ (j + d) = (a j ^ (j + d)) ^ (j + d + 1) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (a 0 ^ d * a (j + d) ^ j) ^ (j + d + 1) :=
            pow_le_pow_left₀ (pow_nonneg (h0 _) _) ih _
        _ = a 0 ^ (d * (j + d + 1)) * (a (j + d) ^ (j + d + 1)) ^ j := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; congr 2; ring
        _ ≤ a 0 ^ (d * (j + d + 1)) * (a 0 * a (j + d + 1) ^ (j + d)) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (h0 _) _) hm _) (pow_nonneg a0 _)
        _ = (a 0 ^ (d + 1) * a (j + (d + 1)) ^ j) ^ (j + d) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
            congr 2 <;> ring

/-- `d ≤ 2a/t + ct` for all `t > 0` implies `d² ≤ 8ac` -/
lemma quad_opt {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ t : ℝ, 0 < t → t * d ≤ 2 * a + c * t ^ 2) : d ^ 2 ≤ 8 * a * c := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  rcases hc.eq_or_lt with h1 | h1
  · exfalso
    have := h ((2 * a + 1) / d) (by positivity)
    rw [← h1, div_mul_cancel₀ _ h0.ne'] at this
    linarith
  · have := h (d / (2 * c)) (by positivity)
    have e1 : d / (2 * c) * d = d ^ 2 / (2 * c) := by ring
    have e2 : c * (d / (2 * c)) ^ 2 = d ^ 2 / (4 * c) := by field_simp; norm_num
    rw [e1, e2] at this
    have e3 : d ^ 2 / (2 * c) = 2 * (d ^ 2 / (4 * c)) := by field_simp; norm_num
    have e4 : d ^ 2 / (4 * c) ≤ 2 * a := by linarith
    rw [div_le_iff₀ (by positivity)] at e4
    linarith

variable {g : V → ℝ}

/-- One step: `a_{i+1}² ≤ 8 a_i a_{i+2}` -/
lemma landau_step (hg : ContDiff ℝ ∞ g) {i : ℕ} {a c : ℝ}
    (ha : ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ a) (hc : ∀ x, ‖iteratedFDeriv ℝ (i + 2) g x‖ ≤ c) (x : V) :
    ‖iteratedFDeriv ℝ (i + 1) g x‖ ^ 2 ≤ 8 * a * c := by
  have ha0 := (norm_nonneg _).trans (ha x)
  have hc0 := (norm_nonneg _).trans (hc x)
  have hd : ∀ m, Differentiable ℝ (iteratedFDeriv ℝ m g) := fun m =>
    hg.differentiable_iteratedFDeriv (m := m) (by exact_mod_cast WithTop.coe_lt_top m)
  refine quad_opt ha0 hc0 (norm_nonneg _) fun t ht => ?_
  rw [← norm_fderiv_iteratedFDeriv]
  set L := fderiv ℝ (iteratedFDeriv ℝ i g) x
  -- `‖DU(z) − DU(x)‖ ≤ c‖z − x‖`
  have hlip : ∀ z, ‖fderiv ℝ (iteratedFDeriv ℝ i g) z - L‖ ≤ c * ‖z - x‖ := fun z => by
    have e : ‖fderiv ℝ (iteratedFDeriv ℝ i g) z - L‖ =
        ‖iteratedFDeriv ℝ (i + 1) g z - iteratedFDeriv ℝ (i + 1) g x‖ := by
      rw [show L = fderiv ℝ (iteratedFDeriv ℝ i g) x from rfl, fderiv_iteratedFDeriv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => V) ℝ).norm_map
        (iteratedFDeriv ℝ (i + 1) g z - iteratedFDeriv ℝ (i + 1) g x)
    rw [e]
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun y _ => hd (i + 1) y)
      (fun y _ => ?_) (mem_univ x) (mem_univ z)
    rw [norm_fderiv_iteratedFDeriv]; exact hc y
  have key : ∀ v : V, ‖v‖ = 1 → ‖L v‖ ≤ (2 * a + c * t ^ 2) / t := fun v hv => by
    have hb : ∀ z ∈ closedBall x t, ‖fderiv ℝ (iteratedFDeriv ℝ i g) z - L‖ ≤ c * t := fun z hz =>
      (hlip z).trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hc0)
    have h1 := (convex_closedBall x t).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z _ => (hd i z).hasFDerivAt.hasFDerivWithinAt) hb (mem_closedBall_self ht.le)
      (show x + t • v ∈ closedBall x t by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
          Real.norm_eq_abs, abs_of_pos ht])
    rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht, map_smul] at h1
    rw [le_div_iff₀ ht]
    have h2 : ‖t • L v‖ = t * ‖L v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have h3 : ‖t • L v‖ ≤ ‖iteratedFDeriv ℝ i g (x + t • v)‖ + ‖iteratedFDeriv ℝ i g x‖ +
        ‖iteratedFDeriv ℝ i g (x + t • v) - iteratedFDeriv ℝ i g x - t • L v‖ := by
      have e : t • L v = (iteratedFDeriv ℝ i g (x + t • v) - iteratedFDeriv ℝ i g x) -
          (iteratedFDeriv ℝ i g (x + t • v) - iteratedFDeriv ℝ i g x - t • L v) := by abel
      calc _ = ‖(iteratedFDeriv ℝ i g (x + t • v) - iteratedFDeriv ℝ i g x) -
          (iteratedFDeriv ℝ i g (x + t • v) - iteratedFDeriv ℝ i g x - t • L v)‖ := by rw [← e]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have h4 := ha (x + t • v)
    have h5 := ha x
    nlinarith
  have hE : 0 ≤ (2 * a + c * t ^ 2) / t := by positivity
  have h6 : ‖L‖ ≤ (2 * a + c * t ^ 2) / t := by
    refine L.opNorm_le_bound hE fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have h7 := key (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)])
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (norm_pos_iff.2 hv)] at h7
      linarith
  rw [le_div_iff₀ ht] at h6
  linarith

/-- **Interpolation for sup norms** -/
theorem landau (j N : ℕ) (hjN : j ≤ N) (hN : 0 < N) : ∃ C : ℝ, 0 < C ∧ ∀ g : V → ℝ,
    ContDiff ℝ ∞ g → (∀ i, ∃ B, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ B) → ∀ S A : ℝ, 0 ≤ S → 0 ≤ A →
    (∀ x, |g x| ≤ S) → (∀ x, ‖iteratedFDeriv ℝ N g x‖ ≤ A) →
    ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C * S ^ (1 - (j : ℝ) / N) * A ^ ((j : ℝ) / N) := by
  refine ⟨((3 : ℝ) ^ (N ^ 2 * j)) ^ (1 / (N : ℝ)), by positivity, fun g hg hb S A hS hA h0 hN' x => ?_⟩
  set a : ℕ → ℝ := fun i => ⨆ x, ‖iteratedFDeriv ℝ i g x‖ with ha
  have hbdd : ∀ i, BddAbove (range fun x => ‖iteratedFDeriv ℝ i g x‖) := fun i => by
    obtain ⟨B, hB⟩ := hb i
    exact ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩
  have hle : ∀ i x, ‖iteratedFDeriv ℝ i g x‖ ≤ a i := fun i x => le_ciSup (hbdd i) x
  have ha0 : ∀ i, 0 ≤ a i := fun i => (norm_nonneg _).trans (hle i 0)
  have hstep : ∀ i, a (i + 1) ^ 2 ≤ 8 * a i * a (i + 2) := fun i => by
    have h1 : 0 ≤ 8 * a i * a (i + 2) := by have := ha0 i; have := ha0 (i + 2); positivity
    have h2 : a (i + 1) ≤ Real.sqrt (8 * a i * a (i + 2)) :=
      ciSup_le fun x => Real.le_sqrt_of_sq_le (landau_step hg (hle i) (hle (i + 2)) x)
    calc _ ≤ Real.sqrt (8 * a i * a (i + 2)) ^ 2 := pow_le_pow_left₀ (ha0 _) h2 2
      _ = _ := Real.sq_sqrt h1
  set b : ℕ → ℝ := fun i => a i * 3 ^ (i ^ 2) with hbdef
  have hb0 : ∀ i, 0 ≤ b i := fun i => mul_nonneg (ha0 i) (by positivity)
  have hbs : ∀ i, b (i + 1) ^ 2 ≤ b i * b (i + 2) := fun i => by
    have e1 : b (i + 1) ^ 2 = a (i + 1) ^ 2 * 3 ^ (2 * (i + 1) ^ 2) := by
      simp only [hbdef]; rw [mul_pow, ← pow_mul]; congr 2; ring
    have e2 : b i * b (i + 2) = 9 * (a i * a (i + 2)) * 3 ^ (2 * (i + 1) ^ 2) := by
      simp only [hbdef]
      have : (3 : ℝ) ^ (i ^ 2) * 3 ^ ((i + 2) ^ 2) = 9 * 3 ^ (2 * (i + 1) ^ 2) := by
        rw [← pow_add, show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_add]; congr 1; ring
      calc _ = a i * a (i + 2) * (3 ^ (i ^ 2) * 3 ^ ((i + 2) ^ 2)) := by ring
        _ = _ := by rw [this]; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ((hstep i).trans ?_) (by positivity)
    have := mul_nonneg (ha0 i) (ha0 (i + 2))
    linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjN
  have hc := logconv_gen hb0 hbs j d
  have hNr : (0 : ℝ) < ((j + d : ℕ) : ℝ) := by exact_mod_cast hN
  have a00 : a 0 ≤ S := ciSup_le fun x => by rw [norm_iteratedFDeriv_zero]; exact h0 x
  have aN : a (j + d) ≤ A := ciSup_le hN'
  have hmain : a j ^ (j + d) ≤ 3 ^ ((j + d) ^ 2 * j) * S ^ d * A ^ j := by
    have e1 : a j ^ (j + d) ≤ b j ^ (j + d) :=
      pow_le_pow_left₀ (ha0 j) (le_mul_of_one_le_right (ha0 j) (one_le_pow₀ (by norm_num))) _
    have e2 : b 0 = a 0 := by simp [hbdef]
    calc a j ^ (j + d) ≤ b 0 ^ d * b (j + d) ^ j := e1.trans hc
      _ = 3 ^ ((j + d) ^ 2 * j) * a 0 ^ d * a (j + d) ^ j := by
          rw [e2]; simp only [hbdef]; rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := by
          have := ha0 0; have := ha0 (j + d)
          gcongr
  refine (hle j x).trans ?_
  have hR : 0 ≤ (3 : ℝ) ^ ((j + d) ^ 2 * j) * S ^ d * A ^ j := by positivity
  have h3 : a j ≤ ((3 : ℝ) ^ ((j + d) ^ 2 * j) * S ^ d * A ^ j) ^ (1 / ((j + d : ℕ) : ℝ)) := by
    have h4 := Real.rpow_le_rpow (pow_nonneg (ha0 j) _) hmain (by positivity : 0 ≤ 1 / ((j + d : ℕ) : ℝ))
    rwa [← Real.rpow_natCast (a j), ← Real.rpow_mul (ha0 j), mul_one_div_cancel hNr.ne',
      Real.rpow_one] at h4
  refine h3.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast S, ← Real.rpow_natCast A, ← Real.rpow_mul hS, ← Real.rpow_mul hA]
  congr 2
  · congr 1
    push_cast at hNr ⊢
    field_simp; ring
  · ring

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.paramInt
#print axioms PaperVerify.IM3.landau
