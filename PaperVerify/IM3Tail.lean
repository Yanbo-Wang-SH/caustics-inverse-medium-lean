import PaperVerify.IM3WpBd
import PaperVerify.PDE.NonStatApp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The potential of an outgoing Gaussian wave packet is `O(k^{−N})` on `B̄₁`

Let `x_T = z* + L p`, `|z*| ≤ 1`, `|p| = 1`, `|x_T| ≥ 4`. For `x ∈ B̄₁`,
`|Φ_k * (η(·−x_T) ψ)|(x) ≤ C k^{−N}` (`tail_small`), where `η` is a cutoff supported in the unit ball.
The proof uses the nonstationary phase estimate `w20_bound` with the phase `Γ(y) = |y − z*| − L`:
`ψ = e^{ikΓ}·e^{ikκ}`, where `κ = ½yᵀMy + p·Y − Γ` vanishes to first order at `x_T` and `Im κ ≥ c|Y|²`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE PaperVerify.LinAlg

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## Derivatives of the exponential -/

lemma iter_cexp (i : ℕ) (z : ℂ) : ‖iteratedFDeriv ℝ i Complex.exp z‖ ≤ ‖Complex.exp z‖ := by
  induction i generalizing z with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ i ih =>
    let L : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.mul ℝ ℂ
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℂ
    have e : fderiv ℝ Complex.exp = fun z => L (Complex.exp z) := by
      funext z
      have h1 := ((Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ).fderiv
      rw [h1]
      ext <;> simp [L, mul_comm]
    rw [← norm_iteratedFDeriv_fderiv, e]
    refine (iter_clm L (Complex.contDiff_exp (𝕜 := ℝ)) i z).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hL).trans (ih z)

/-- Derivatives of `e^{ikκ}`, where `κ` vanishes to first order at the centre -/
lemma expk_bound (M : ℕ) {B c : ℝ} (hB : 1 ≤ B) (hc : 0 < c) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 1 ≤ k →
    ∀ κ : E3 → ℂ, ContDiff ℝ ∞ κ → ∀ (y : E3) (r : ℝ), 0 ≤ r → c * r ^ 2 ≤ (κ y).im →
      ‖iteratedFDeriv ℝ 1 κ y‖ ≤ B * r → (∀ i, 2 ≤ i → i ≤ M → ‖iteratedFDeriv ℝ i κ y‖ ≤ B) →
      ∀ i ≤ M, ‖iteratedFDeriv ℝ i (fun y => Complex.exp (Complex.I * k * κ y)) y‖ ≤
        C * Real.sqrt k ^ M := by
  refine ⟨M.factorial * B ^ M * Real.exp (M ^ 2 / (4 * c)), by positivity,
    fun k hk κ hκ y r hr him h1 h2 i hi => ?_⟩
  set s := Real.sqrt k with hs
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 hk
  have hss : s ^ 2 = k := Real.sq_sqrt (by linarith)
  set D := B * s * (1 + s * r) with hD
  have hsr : 0 ≤ s * r := by positivity
  have hBs : 1 ≤ B * s := one_le_mul_of_one_le_of_one_le hB hs1
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le hBs (by linarith)
  have hBD : B * s ≤ D := le_mul_of_one_le_right (by positivity) (by linarith)
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (Complex.I * k)
  have hL : ‖L‖ ≤ k := by
    refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hf : ContDiff ℝ ∞ fun y => L (κ y) := L.contDiff.comp hκ
  have hder : ∀ j, 1 ≤ j → j ≤ M → ‖iteratedFDeriv ℝ j (fun y => L (κ y)) y‖ ≤ D ^ j := by
    intro j hj1 hjM
    refine (iter_clm L hκ j y).trans ?_
    rcases Nat.lt_or_ge j 2 with h | h
    · obtain rfl : j = 1 := by omega
      rw [pow_one]
      calc ‖L‖ * ‖iteratedFDeriv ℝ 1 κ y‖ ≤ k * (B * r) :=
            mul_le_mul hL h1 (norm_nonneg _) (by linarith)
        _ = B * s * (s * r) := by rw [← hss]; ring
        _ ≤ D := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · calc ‖L‖ * ‖iteratedFDeriv ℝ j κ y‖ ≤ k * B := mul_le_mul hL (h2 j h hjM) (norm_nonneg _) (by linarith)
        _ ≤ (B * s) ^ 2 := by
            rw [mul_pow, hss, mul_comm, pow_two]
            exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith) hB) (by linarith)
        _ ≤ D ^ 2 := pow_le_pow_left₀ (by positivity) hBD 2
        _ ≤ D ^ j := pow_le_pow_right₀ hD1 h
  set E := Real.exp (-(k * (c * r ^ 2))) with hE
  have hexp : ∀ j ≤ i, ‖iteratedFDeriv ℝ j Complex.exp (L (κ y))‖ ≤ E := fun j _ => by
    refine (iter_cexp j _).trans ?_
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    show (Complex.I * k * κ y).re ≤ _
    have : (Complex.I * k * κ y).re = -(k * (κ y).im) := by
      rw [mul_comm Complex.I, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left him (by linarith : 0 ≤ k)
    linarith
  have h3 := norm_iteratedFDeriv_comp_le (Complex.contDiff_exp (𝕜 := ℝ) (n := ∞)) hf (n := i)
    (by exact_mod_cast le_top) y (C := E) (D := D) hexp (fun j a b => hder j a (b.trans hi))
  refine h3.trans ?_
  have hE0 : 0 < E := Real.exp_pos _
  have g1 : (i.factorial : ℝ) ≤ M.factorial := by exact_mod_cast Nat.factorial_le hi
  have g2 : D ^ i ≤ D ^ M := pow_le_pow_right₀ hD1 hi
  have g3 : (1 + s * r) ^ M * E ≤ Real.exp (M ^ 2 / (4 * c)) := by
    have a1 : (1 + s * r) ^ M ≤ Real.exp (M * (s * r)) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (s * r)]) M
    calc _ ≤ Real.exp (M * (s * r)) * E := mul_le_mul_of_nonneg_right a1 hE0.le
      _ = Real.exp (M * (s * r) - c * (s * r) ^ 2) := by
          rw [hE, ← Real.exp_add, ← hss]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg (2 * c * (s * r) - M)])
  calc (i.factorial : ℝ) * E * D ^ i ≤ M.factorial * E * D ^ M := by gcongr
    _ = M.factorial * B ^ M * s ^ M * ((1 + s * r) ^ M * E) := by rw [hD, mul_pow, mul_pow]; ring
    _ ≤ M.factorial * B ^ M * s ^ M * Real.exp (M ^ 2 / (4 * c)) := by gcongr
    _ = _ := by ring

/-! ## The phase -/

/-- A smoothed norm, equal to `|u|` for `|u| ≥ 1` -/
noncomputable def Nr (u : E3) : ℝ := Real.smoothTransition (2 * ‖u‖ ^ 2 - 1) * Real.sqrt (‖u‖ ^ 2)

lemma Nr_eq {u : E3} (hu : 1 ≤ ‖u‖) : Nr u = ‖u‖ := by
  rw [Nr, Real.smoothTransition.one_of_one_le (by nlinarith), one_mul, Real.sqrt_sq (norm_nonneg _)]

lemma Nr_smooth : ContDiff ℝ ∞ Nr := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (2 * t - 1) * Real.sqrt t := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : 0 < t
    · exact (Real.smoothTransition.contDiff.contDiffAt.comp t
        ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffAt).mul
        (Real.contDiffAt_sqrt ht.ne')
    · have : (fun t : ℝ => Real.smoothTransition (2 * t - 1) * Real.sqrt t) =ᶠ[𝓝 t] fun _ => 0 := by
        push Not at ht
        filter_upwards [Iio_mem_nhds (show t < 1 / 2 by linarith)] with s hs
        rw [mem_Iio] at hs
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  exact h1.comp (contDiff_norm_sq ℝ)

/-- Derivative bounds of a smooth function on a compact set -/
lemma cpt_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E3 → F} (hf : ContDiff ℝ ∞ f)
    (R : ℝ) (M : ℕ) : ∃ B, 0 ≤ B ∧ ∀ i ≤ M, ∀ y, ‖y‖ ≤ R → ‖iteratedFDeriv ℝ i f y‖ ≤ B := by
  have hb : ∀ i : ℕ, ∃ B, ∀ y ∈ closedBall (0 : E3) R, ‖iteratedFDeriv ℝ i f y‖ ≤ B := fun i =>
    (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
  choose B hB using hb
  refine ⟨∑ i ∈ Finset.range (M + 1), |B i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i hi y hy => ?_⟩
  refine (hB i y (by simpa using hy)).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

lemma iter_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E3 → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : ℕ) (y : E3) :
    ‖iteratedFDeriv ℝ i (fun y => f y + g y) y‖ ≤ ‖iteratedFDeriv ℝ i f y‖ + ‖iteratedFDeriv ℝ i g y‖ := by
  have := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := i) (x := y)
    (hf.contDiffAt.of_le (by exact_mod_cast le_top)) (hg.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [show (fun y => f y + g y) = f + g from rfl, this]
  exact norm_add_le _ _

lemma iter_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : ℕ) (y : E3) :
    iteratedFDeriv ℝ i (fun _ : E3 => (0 : F)) y = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · ext; simp
  · rw [iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]; rfl

lemma iter_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) {f : ι → E3 → F}
    (hf : ∀ j, ContDiff ℝ ∞ (f j)) (i : ℕ) (y : E3) :
    ‖iteratedFDeriv ℝ i (fun y => ∑ j ∈ s, f j y) y‖ ≤ ∑ j ∈ s, ‖iteratedFDeriv ℝ i (f j) y‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [iter_zero]; simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (iter_add (hf a) (ContDiff.sum fun j _ => hf j) i y).trans (add_le_add le_rfl ih)

/-- The monomials `y_a y_b` -/
noncomputable def mon (a b : Fin 3) (y : E3) : ℂ := ((y a : ℝ) : ℂ) * ((y b : ℝ) : ℂ)

lemma coord_smooth (a : Fin 3) : ContDiff ℝ ∞ fun y : E3 => ((y a : ℝ) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) a : E3 →L[ℝ] ℝ).contDiff

lemma mon_smooth (a b : Fin 3) : ContDiff ℝ ∞ (mon a b) := (coord_smooth a).mul (coord_smooth b)

lemma qf_smooth (M : Mt) : ContDiff ℝ ∞ (qf M) := by
  unfold qf
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    ((coord_smooth i).mul contDiff_const).mul (coord_smooth j)

/-- Derivative bounds of `qf M`, linear in `‖M‖` -/
lemma qf_bound (m : ℕ) : ∃ B, 0 ≤ B ∧ ∀ M : Mt, ∀ i ≤ m, ∀ y, ‖y‖ ≤ 1 →
    ‖iteratedFDeriv ℝ i (qf M) y‖ ≤ B * ‖M‖ := by
  choose B hB0 hB using fun ab : Fin 3 × Fin 3 => cpt_bound (mon_smooth ab.1 ab.2) 1 m
  refine ⟨∑ ab, B ab, Finset.sum_nonneg fun ab _ => hB0 ab, fun M i hi y hy => ?_⟩
  have e : qf M = fun y => ∑ ab : Fin 3 × Fin 3, M ab.1 ab.2 • mon ab.1 ab.2 y := by
    funext y
    rw [qf, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [mon, smul_eq_mul]; ring
  have hs : ∀ ab : Fin 3 × Fin 3, ContDiff ℝ ∞ fun y => M ab.1 ab.2 • mon ab.1 ab.2 y := fun ab =>
    (mon_smooth ab.1 ab.2).const_smul _
  rw [e, Finset.sum_mul]
  refine (iter_sum Finset.univ hs i y).trans (Finset.sum_le_sum fun ab _ => ?_)
  have e1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := M ab.1 ab.2) (x := y)
    ((mon_smooth ab.1 ab.2).contDiffAt.of_le (by exact_mod_cast le_top))
  rw [show (fun y => M ab.1 ab.2 • mon ab.1 ab.2 y) = M ab.1 ab.2 • mon ab.1 ab.2 from rfl, e1,
    norm_smul, mul_comm]
  exact mul_le_mul (hB ab i hi y hy) (Matrix.norm_apply_le_l2_opNorm M _ _) (norm_nonneg _) (hB0 ab)

lemma Nr_fderiv {u : E3} (hu : 1 < ‖u‖) : HasFDerivAt Nr (innerSL ℝ (‖u‖⁻¹ • u)) u := by
  have hu0 : 0 < ‖u‖ := by linarith
  have h1 : HasFDerivAt (fun u : E3 => Real.sqrt (‖u‖ ^ 2)) (innerSL ℝ (‖u‖⁻¹ • u)) u := by
    have h2 := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.sqrt (by positivity)
    refine h2.congr_fderiv ?_
    rw [Real.sqrt_sq hu0.le]
    ext v
    simp [inner_smul_left]
    field_simp
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).mem_nhds hu] with v hv
  rw [Nr_eq (le_of_lt hv), Real.sqrt_sq (norm_nonneg _)]

/-- The cutoff -/
noncomputable def eta : ContDiffBump (0 : E3) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

section Kappa

variable (zs p : E3) (L : ℝ) (M : Mt)

/-- `κ(y) = ½qf M (Y) + ⟪p,Y⟫ − (|y−z*| − L)`, `Y = y − x_T`, `x_T = z* + Lp` -/
noncomputable def kap (y : E3) : ℂ :=
  qf M (y - (zs + L • p)) / 2 + ((⟪p, y - (zs + L • p)⟫ - (Nr (y - zs) - L) : ℝ) : ℂ)

lemma kap_smooth : ContDiff ℝ ∞ (kap zs p L M) := by
  unfold kap
  refine (((qf_smooth M).comp (contDiff_id.sub contDiff_const)).div_const _).add
    (Complex.ofRealCLM.contDiff.comp ?_)
  exact (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).sub
    ((Nr_smooth.comp (contDiff_id.sub contDiff_const)).sub contDiff_const)

set_option maxHeartbeats 2000000 in
/-- The first derivative vanishes at `x_T` -/
lemma kap_grad0 (hp : ‖p‖ = 1) (hL : 2 < L) : fderiv ℝ (kap zs p L M) (zs + L • p) = 0 := by
  set xT := zs + L • p with hxT
  have hLn : ‖xT - zs‖ = L := by
    rw [hxT, add_sub_cancel_left, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have q1 : HasFDerivAt (fun y => qf M (y - xT)) (0 : E3 →L[ℝ] ℂ) xT := by
    rw [hasFDerivAt_iff_isLittleO]
    have hO : (fun y => qf M (y - xT) - qf M (xT - xT) - (0 : E3 →L[ℝ] ℂ) (y - xT)) =O[𝓝 xT]
        fun y => ‖y - xT‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound ‖M‖ (Eventually.of_forall fun y => ?_)
      have : qf M (xT - xT) = 0 := by rw [sub_self]; simp [qf]
      rw [this]
      simp only [sub_zero, ContinuousLinearMap.zero_apply, norm_pow, norm_norm]
      exact qf_norm M _
    refine hO.trans_isLittleO ?_
    have h1 : Tendsto (fun y => ‖y - xT‖) (𝓝 xT) (𝓝 0) := by
      have : Continuous fun y => ‖y - xT‖ := by fun_prop
      simpa using this.tendsto xT
    have h2 : (fun y => ‖y - xT‖ ^ 2) =o[𝓝 xT] fun y => ‖y - xT‖ := by
      simp_rw [pow_two]
      simpa using ((Asymptotics.isLittleO_one_iff ℝ).2 h1).mul_isBigO
        (Asymptotics.isBigO_refl (fun y => ‖y - xT‖) (𝓝 xT))
    exact h2.trans_isBigO (Asymptotics.isBigO_norm_left.2 (Asymptotics.isBigO_refl _ _))
  have q2 : HasFDerivAt (fun y => ⟪p, y - xT⟫) (innerSL ℝ p) xT := by
    have h1 := ((innerSL ℝ p).hasFDerivAt (x := xT)).sub_const ⟪p, xT⟫
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [inner_sub_right]
  have q3 : HasFDerivAt (fun y => Nr (y - zs) - L) (innerSL ℝ p) xT := by
    have h1 := (Nr_fderiv (u := xT - zs) (by rw [hLn]; linarith)).comp xT ((hasFDerivAt_id xT).sub_const zs)
    have h2 : ‖xT - zs‖⁻¹ • (xT - zs) = p := by
      rw [hLn, hxT, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    rw [h2] at h1
    exact h1.sub_const L
  have q4 : HasFDerivAt (fun y => ⟪p, y - xT⟫ - (Nr (y - zs) - L)) (0 : E3 →L[ℝ] ℝ) xT :=
    (q2.sub q3).congr_fderiv (sub_self _)
  have q5 : HasFDerivAt (fun y => ((⟪p, y - xT⟫ - (Nr (y - zs) - L) : ℝ) : ℂ)) (0 : E3 →L[ℝ] ℂ) xT :=
    (Complex.ofRealCLM.hasFDerivAt.comp xT q4).congr_fderiv (ContinuousLinearMap.comp_zero _)
  have q6 : HasFDerivAt (fun y => (2⁻¹ : ℂ) * qf M (y - xT)) (0 : E3 →L[ℝ] ℂ) xT :=
    (q1.const_mul (2⁻¹ : ℂ)).congr_fderiv (by ext v; simp)
  have q7 := (q6.add q5).congr_fderiv (add_zero _)
  have e : kap zs p L M = fun y => (2⁻¹ : ℂ) * qf M (y - xT) +
      ((⟪p, y - xT⟫ - (Nr (y - zs) - L) : ℝ) : ℂ) := by
    funext y; rw [kap, div_eq_inv_mul]
  rw [e]
  exact q7.fderiv

set_option maxHeartbeats 2000000 in
/-- Derivative bounds -/
lemma kap_bound (m : ℕ) {C0 R : ℝ} (hC0 : 0 ≤ C0) : ∃ B, 1 ≤ B ∧ ∀ (zs p : E3) (L : ℝ) (M : Mt),
    ‖zs‖ ≤ 1 → ‖p‖ = 1 → 2 < L → ‖zs + L • p‖ ≤ R → ‖M‖ ≤ C0 → ∀ y, ‖y - (zs + L • p)‖ < 1 →
      ‖iteratedFDeriv ℝ 1 (kap zs p L M) y‖ ≤ B * ‖y - (zs + L • p)‖ ∧
      ∀ i, 2 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i (kap zs p L M) y‖ ≤ B := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := qf_bound (max m 2)
  obtain ⟨B₂, hB₂0, hB₂⟩ := cpt_bound Nr_smooth (R + 2) (max m 2)
  refine ⟨B₁ * C0 + B₂ + 1, by have := mul_nonneg hB₁0 hC0; linarith, ?_⟩
  intro zs p L M hzs hp hL hR hM
  set xT := zs + L • p with hxT
  have hBn : 0 ≤ B₁ * C0 := mul_nonneg hB₁0 hC0
  -- `i ≥ 2`
  have key : ∀ y, ‖y - xT‖ < 1 → ∀ i, 2 ≤ i → i ≤ max m 2 →
      ‖iteratedFDeriv ℝ i (kap zs p L M) y‖ ≤ B₁ * C0 + B₂ + 1 := by
    intro y hy i hi2 him
    set f₁ : E3 → ℂ := fun y => (1 / 2 : ℂ) • qf M (y - xT) with hf₁
    let ι : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
    set f₂ : E3 → ℂ := fun y => ι (-(Nr (y - zs))) with hf₂
    let P : E3 →L[ℝ] ℂ := ι.comp (innerSL ℝ p)
    set c : ℂ := ((-⟪p, xT⟫ + L : ℝ) : ℂ)
    have e : kap zs p L M = fun y => (f₁ y + f₂ y) + (P y + c) := by
      funext y
      simp only [kap, hf₁, hf₂, P, ι, c, smul_eq_mul, inner_sub_right, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, Complex.ofRealCLM_apply, ← hxT]
      push_cast; ring
    have s₁ : ContDiff ℝ ∞ fun y => qf M (y - xT) := (qf_smooth M).comp (contDiff_id.sub contDiff_const)
    have s₁' : ContDiff ℝ ∞ f₁ := s₁.const_smul _
    have s₃ : ContDiff ℝ ∞ fun y => -Nr (y - zs) := (Nr_smooth.comp (contDiff_id.sub contDiff_const)).neg
    have s₂ : ContDiff ℝ ∞ f₂ := ι.contDiff.comp s₃
    have s₄ : ContDiff ℝ ∞ fun y => P y + c := P.contDiff.add contDiff_const
    have b₁ : ‖iteratedFDeriv ℝ i f₁ y‖ ≤ B₁ * C0 := by
      have e1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i) (a := (1 / 2 : ℂ)) (x := y)
        (s₁.contDiffAt.of_le (by exact_mod_cast le_top))
      rw [show f₁ = (1 / 2 : ℂ) • fun y => qf M (y - xT) from rfl, e1, norm_smul, iteratedFDeriv_comp_sub]
      have h1 := hB₁ M i him (y - xT) hy.le
      have h2 := mul_le_mul_of_nonneg_left hM hB₁0
      have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h3]
      have := norm_nonneg (iteratedFDeriv ℝ i (qf M) (y - xT))
      linarith
    have b₂ : ‖iteratedFDeriv ℝ i f₂ y‖ ≤ B₂ := by
      refine (iter_clm ι s₃ i y).trans ?_
      have h1 : ‖ι‖ ≤ 1 := (Complex.ofRealCLM_norm).le
      have h2 : ‖iteratedFDeriv ℝ i (fun y => -Nr (y - zs)) y‖ ≤ B₂ := by
        rw [show (fun y => -Nr (y - zs)) = -fun y => Nr (y - zs) from rfl, iteratedFDeriv_neg_apply,
          norm_neg, iteratedFDeriv_comp_sub]
        refine hB₂ i him _ ?_
        have h3 : y - zs = (y - xT) + (xT - zs) := by abel
        rw [h3]
        have h4 := norm_add_le (y - xT) (xT - zs)
        have h5 := norm_sub_le xT zs
        linarith
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2
    have b₃ : ‖iteratedFDeriv ℝ i (fun y => P y + c) y‖ ≤ 0 := by
      refine (iter_add P.contDiff contDiff_const i y).trans ?_
      rw [ODE.iteratedFDeriv_clm_eq_zero P y hi2,
        iteratedFDeriv_const_of_ne (by omega : i ≠ 0)]
      simp
    rw [e]
    refine (iter_add (s₁'.add s₂) s₄ i y).trans ?_
    have := iter_add s₁' s₂ i y
    linarith
  intro y hy
  refine ⟨?_, fun i h1 h2 => key y hy i h1 (h2.trans (le_max_left _ _))⟩
  -- first order
  have hs := kap_smooth zs p L M
  have hs1 : ContDiff ℝ 1 (fderiv ℝ (kap zs p L M)) := hs.fderiv_right (by simp)
  have h0 : fderiv ℝ (kap zs p L M) xT = 0 := kap_grad0 zs p L M hp hL
  rw [norm_iteratedFDeriv_one]
  have hmv := (convex_ball xT 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fderiv ℝ (kap zs p L M)) (C := B₁ * C0 + B₂ + 1)
    (fun z _ => hs1.differentiable (by norm_num) z) (fun z hz => by
      have := key z (by rwa [mem_ball, dist_eq_norm] at hz) 2 le_rfl (le_max_right _ _)
      rwa [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv])
    (mem_ball_self one_pos) (show y ∈ ball xT 1 by rwa [mem_ball, dist_eq_norm])
  rwa [h0, sub_zero] at hmv

end Kappa

/-! ## The main statement -/

set_option maxHeartbeats 2000000 in
/-- **The outgoing wave packet** -/
theorem tail_small (N : ℕ) {c0 C0 R : ℝ} (hc0 : 0 < c0) (hC0 : 0 ≤ C0) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ k : ℝ, 1 ≤ k → ∀ (zs p : E3) (L : ℝ) (M : Mt), ‖zs‖ ≤ 1 → ‖p‖ = 1 → 4 ≤ ‖zs + L • p‖ →
      0 ≤ L → ‖zs + L • p‖ ≤ R → ‖M‖ ≤ C0 → (∀ y, c0 * ‖y‖ ^ 2 ≤ (qf M y).im) → ∀ (A : ℂ) (S : ℝ) (x : E3),
      ‖x‖ ≤ 1 → ‖conv k (fun y => (eta (y - (zs + L • p)) : ℂ) * gp k A S (zs + L • p) p M y) x‖ ≤
        C * ‖A‖ * k⁻¹ ^ N := by
  set m := 2 * N with hm
  obtain ⟨B, hB1, hB⟩ := kap_bound m (C0 := C0) (R := R) hC0
  obtain ⟨C₁, hC₁0, hC₁⟩ := expk_bound m hB1 (by positivity : 0 < c0 / 2)
  have hηs : ContDiff ℝ ∞ (eta : E3 → ℝ) := eta.contDiff
  obtain ⟨B₃, hB₃0, hB₃⟩ := cs_bound hηs eta.hasCompactSupport m
  obtain ⟨Ce, -, hCe0, -, hCe, -⟩ := kern_bounds (E := E3) (δ := 2) (R := R + 3) (by norm_num) m
  obtain ⟨C, hC, H⟩ := w20_bound (E := E3) (r1 := 3) (r2 := R + 2) (c := 1) (by norm_num) one_pos m hCe0
  refine ⟨C * (2 ^ m * (B₃ * C₁)), by positivity, ?_⟩
  intro k hk zs p L M hzs hp h4 hL0 hR hM hIm A S x hx
  set xT := zs + L • p with hxT
  have hk0 : 0 < k := by linarith
  have hL3 : 2 < L := by
    have h1 := norm_add_le zs (L • p)
    rw [norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_nonneg hL0] at h1
    linarith
  set Γ : E3 → ℝ := fun y => Nr (y - zs) - L with hΓ
  set e : E3 → E3 := fun y => ‖y - zs‖⁻¹ • (y - zs) with he
  set b : E3 → ℂ := fun y => (A * Complex.exp (Complex.I * k * S)) *
    ((eta (y - xT) : ℝ) • Complex.exp (Complex.I * k * kap zs p L M y)) with hb
  have hsη : ContDiff ℝ ∞ fun y => eta (y - xT) := hηs.comp (contDiff_id.sub contDiff_const)
  have hsk : ContDiff ℝ ∞ fun y => Complex.exp (Complex.I * k * kap zs p L M y) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (kap_smooth zs p L M))
  have hsm : ContDiff ℝ ∞ fun y => eta (y - xT) • Complex.exp (Complex.I * k * kap zs p L M y) :=
    hsη.smul hsk
  have hbs : ContDiff ℝ ∞ b := contDiff_const.mul hsm
  have heq : (fun y => (eta (y - xT) : ℂ) * gp k A S xT p M y) =
      fun y => Complex.exp (Complex.I * k * Γ y) * b y := by
    funext y
    have h1 : (∑ i, (p i : ℂ) * (((y - xT) i : ℝ) : ℂ)) = ((⟪p, y - xT⟫ : ℝ) : ℂ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      push_cast
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : Complex.exp (Complex.I * k * ph S p M (y - xT)) = Complex.exp (Complex.I * k * Γ y) *
        (Complex.exp (Complex.I * k * S) * Complex.exp (Complex.I * k * kap zs p L M y)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [ph, h1, kap, hΓ, ← hxT]
      push_cast; ring
    rw [gp, h2]
    simp only [hb, Complex.real_smul]
    ring
  have hsupp : ∀ y, 1 / 4 < ‖y - xT‖ → b =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    have ho : IsOpen {y : E3 | 1 / 4 < ‖y - xT‖} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds hy] with w hw
    have : eta (w - xT) = 0 := eta.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hw)
    simp only [hb, this, zero_smul, mul_zero]
  have hts : tsupport b ⊆ closedBall xT (1 / 4) := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra hc
    rw [mem_closedBall, dist_eq_norm, not_le] at hc
    exact hy ((hsupp y hc).eq_of_nhds)
  have hsub : closedBall xT (1 / 4) ⊆ annulus (E := E3) 3 (R + 2) := fun y hy => by
    rw [mem_closedBall, dist_eq_norm] at hy
    have h1 := norm_sub_norm_le xT y
    rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le y xT
    exact ⟨by linarith, by linarith⟩
  -- bounds for the amplitude
  set Cb := 2 ^ m * (B₃ * (C₁ * Real.sqrt k ^ m)) * ‖A‖ with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  have hbd : ∀ i ≤ m, ∀ y, ‖iteratedFDeriv ℝ i b y‖ ≤ Cb := by
    intro i hi y
    rcases le_or_gt ‖y - xT‖ (1 / 4) with hy | hy
    · have e1 := iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := i)
        (a := A * Complex.exp (Complex.I * k * S)) (x := y)
        (hsm.contDiffAt.of_le (by exact_mod_cast le_top))
      have e2 : b = (A * Complex.exp (Complex.I * k * S)) •
        fun y => eta (y - xT) • Complex.exp (Complex.I * k * kap zs p L M y) := rfl
      have e3 : ‖A * Complex.exp (Complex.I * k * S)‖ = ‖A‖ := by
        rw [norm_mul, show Complex.I * k * S = ((k * S : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [e2, e1, norm_smul, e3, hCb, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      obtain ⟨k1, k2⟩ := hB zs p L M hzs hp hL3 hR hM y (by linarith)
      have him : c0 / 2 * ‖y - xT‖ ^ 2 ≤ (kap zs p L M y).im := by
        rw [kap, Complex.add_im, Complex.ofReal_im, add_zero, ← hxT]
        have h1 := hIm (y - xT)
        have h2 : (qf M (y - xT) / 2).im = (qf M (y - xT)).im / 2 := by simp
        rw [h2]; linarith
      refine iter_smul hsη hsk (fun j hj => ?_)
        (fun j hj => hC₁ k hk _ (kap_smooth zs p L M) y ‖y - xT‖ (norm_nonneg _) him k1 k2 j hj) hi
      rw [iteratedFDeriv_comp_sub (f := (eta : E3 → ℝ))]
      exact hB₃ j hj _
    · rw [((hsupp y hy).iteratedFDeriv ℝ i).eq_of_nhds,
        iter_zero]
      simpa using hCb0
  have hO := isOpen_annulus (E := E3) 3 (R + 2)
  have hge : ∀ y ∈ annulus (E := E3) 3 (R + 2), 2 < ‖y - zs‖ := fun y hy => by
    have := norm_sub_norm_le y zs
    have h3 : 3 < ‖y‖ := hy.1
    linarith
  have hΓd : ∀ y ∈ annulus (E := E3) 3 (R + 2), HasFDerivAt Γ (innerSL ℝ (e y)) y := fun y hy => by
    have h1 : HasFDerivAt Nr (innerSL ℝ (‖y - zs‖⁻¹ • (y - zs))) (y - zs) :=
      Nr_fderiv (by linarith [hge y hy])
    have h2 := h1.comp y ((hasFDerivAt_id y).sub_const zs)
    exact h2.sub_const L
  have hfin := H k hk0 Γ e b Cb hCb0
    (((Nr_smooth.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).of_le (by simp)).contDiffOn
    hΓd
    (hCe.comp_sub hO (isOpen_annulus _ _) zs fun y hy => ⟨hge y hy, by
      have := norm_sub_le y zs
      show ‖y - zs‖ < R + 3
      linarith [hy.2]⟩)
    (fun y hy => by
      have := hge y hy
      rw [he]; simp only
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)])
    (fun w hw y hy => by
      rw [mem_closedBall_zero_iff] at hw
      rw [sub_self, zero_mul, he]
      simp only
      rw [real_inner_smul_left]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      have h1 : ⟪y - zs, w - y⟫ = ⟪y, w⟫ - ‖y‖ ^ 2 - ⟪zs, w⟫ + ⟪zs, y⟫ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq]; ring
      have h2 := real_inner_le_norm y w
      have h3 := abs_real_inner_le_norm zs w
      have h4 := real_inner_le_norm zs y
      have h5 := (abs_le.1 h3).1
      have hy1 : 3 < ‖y‖ := hy.1
      have h6 : ‖y‖ * ‖w‖ ≤ ‖y‖ := mul_le_of_le_one_right (norm_nonneg _) hw
      have h7 : ‖zs‖ * ‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left (norm_nonneg _) hzs
      have h8 : ‖zs‖ * ‖w‖ ≤ 1 := mul_le_one₀ hzs (norm_nonneg _) hw
      rw [h1]; nlinarith)
    (hbs.of_le (by exact_mod_cast le_top))
    ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport b) hts) (hts.trans hsub)
    ⟨(hbs.of_le (by exact_mod_cast le_top)).contDiffOn, fun i hi y hy => by
      rw [iteratedFDerivWithin_of_isOpen i hO hy]; exact hbd i hi y⟩ x (by simpa using hx)
  rw [heq]
  refine hfin.trans (le_of_eq ?_)
  have hsk2 : Real.sqrt k ^ m = k ^ N := by rw [hm, pow_mul, Real.sq_sqrt hk0.le]
  have hkk : k ^ N * k⁻¹ ^ m = k⁻¹ ^ N := by
    rw [hm, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hk0.ne', one_pow, one_mul]
  rw [hCb, hsk2]
  calc _ = C * (2 ^ m * (B₃ * C₁)) * ‖A‖ * (k ^ N * k⁻¹ ^ m) := by ring
    _ = _ := by rw [hkk]

end PaperVerify.IM3

#print axioms PaperVerify.IM3.expk_bound
#print axioms PaperVerify.IM3.qf_bound
#print axioms PaperVerify.IM3.tail_small
