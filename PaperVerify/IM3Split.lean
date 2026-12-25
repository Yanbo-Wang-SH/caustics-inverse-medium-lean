import PaperVerify.IM3Pair

/-!
# A single layer potential is a Herglotz wave up to an exponentially small error (lem:far, Steps 2 and 3)

Let `φ = Σ_{l<N} Y_l` (`Y_l` a spherical harmonic of degree `l`, complex coefficients), `k ≥ 1` and
`|z| < r₀ < 1`. There is `Ψ` of the same type with `‖Ψ‖₂ ≤ C‖φ‖₂` and
`|∫Φ_k(η−z)φ dσ − ∫e^{−ikη·z}Ψ dσ| ≤ C e^{−ck}‖φ‖₂` (`split_minus`), where `C, c` depend only on `r₀`. The low
frequencies `l(l+1) ≤ s²k²` use `hankel_low`, the high frequencies `hankel_high`.
`split_plus`: the version with `e^{+ikη·z}` (by `η ↦ −η`).
`fs_dense`: functions `φ` of this type are dense in `L²(S²)`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open PaperVerify.PDE PaperVerify.IM8

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The `L²(S²)` norm -/
noncomputable def nn (f : S2 → ℂ) : ℝ := Real.sqrt (∫ η, ‖f η‖ ^ 2 ∂sigma2)

lemma nn_nonneg (f : S2 → ℂ) : 0 ≤ nn f := Real.sqrt_nonneg _

lemma nn_sq (f : S2 → ℂ) : nn f ^ 2 = ∫ η, ‖f η‖ ^ 2 ∂sigma2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

/-- `√σ(S²)` -/
noncomputable def σr : ℝ := Real.sqrt (sigma2.real univ)

lemma l1_le_nn {f : S2 → ℂ} (hf : MemLp f 2 sigma2) : ∫ η, ‖f η‖ ∂sigma2 ≤ σr * nn f := by
  have hi : Integrable (fun η => ‖f η‖ ^ 2) sigma2 :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have cs := norm_integral_sq_le (μ := sigma2) (F := fun η => ‖f η‖) (f := fun _ => (1 : ℝ))
    (g := fun η => ‖f η‖) (fun η => by simp) (by simpa using integrable_const (1 : ℝ)) hi
  have e : ∫ _η : S2, (1 : ℝ) ^ 2 ∂sigma2 = sigma2.real univ := by simp
  rw [e, ← nn_sq] at cs
  exact (le_abs_self _).trans (dist_le_of_sq measureReal_nonneg (nn_nonneg f) cs)

lemma cont_memLp {f : S2 → ℂ} (hf : Continuous f) : MemLp f 2 sigma2 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => hC x (mem_univ x))

/-! ## Orthogonality -/

lemma res_cont {l : ℕ} {p : E3 → ℝ} (hp : SH l p) : Continuous (res p) :=
  hp.1.1.continuous.comp cont_S2

lemma SH_orth {l m : ℕ} (hlm : l ≠ m) {p q : E3 → ℝ} (hp : SH l p) (hq : SH m q) :
    ∫ η, res p η * res q η ∂sigma2 = 0 := by
  have hF : ContDiff ℝ 1 fun y => p y • gradv q y + (-q y) • gradv p y :=
    ((hp.1.c2.of_le (by norm_num)).smul (gradv_contDiff hq.1.c2)).add
      ((hq.1.c2.of_le (by norm_num)).neg.smul (gradv_contDiff hp.1.c2))
  have hdiv := divergence_ballR (volume : Measure E3) hF one_pos
  have h0 : ∀ x, divg (fun y => p y • gradv q y + (-q y) • gradv p y) x = 0 := fun x => by
    rw [divg_green hq.1.c2 hp.1.c2, hp.2, hq.2]; ring
  simp_rw [h0] at hdiv
  rw [integral_zero, one_pow, one_mul] at hdiv
  have e : ∫ η : sphere (0 : E3) 1, ⟪(fun y => p y • gradv q y + (-q y) • gradv p y)
      ((1 : ℝ) • (η : E3)), η⟫_ℝ ∂(volume : Measure E3).toSphere =
      ((m : ℝ) - l) * ∫ η, res p η * res q η ∂sigma2 := by
    rw [← integral_const_mul]
    show ∫ η : S2, _ ∂sigma2 = _
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [one_smul, inner_add_left, real_inner_smul_left, gradv_inner]
    rw [hp.1.euler, hq.1.euler, res, res]; ring
  rw [e] at hdiv
  have : ((m : ℝ) - l) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hlm.symm)
  exact (mul_eq_zero.1 hdiv.symm).resolve_left this

/-- A component of degree `l` with complex coefficients -/
noncomputable def fc (p q : E3 → ℝ) (η : S2) : ℂ := (res p η : ℂ) + I * (res q η : ℂ)

lemma fc_cont {l : ℕ} {p q : E3 → ℝ} (hp : SH l p) (hq : SH l q) : Continuous (fc p q) :=
  (continuous_ofReal.comp (res_cont hp)).add
    (continuous_const.mul (continuous_ofReal.comp (res_cont hq)))

lemma fc_orth {l m : ℕ} (hlm : l ≠ m) {p q p' q' : E3 → ℝ} (hp : SH l p) (hq : SH l q)
    (hp' : SH m p') (hq' : SH m q') :
    ∫ η, fc p q η * (starRingEnd ℂ) (fc p' q' η) ∂sigma2 = 0 := by
  have c : ∀ {a b : E3 → ℝ} {i j : ℕ}, SH i a → SH j b →
      Continuous fun η => ((res a η * res b η : ℝ) : ℂ) := fun ha hb =>
    continuous_ofReal.comp ((res_cont ha).mul (res_cont hb))
  have z : ∀ {a b : E3 → ℝ}, SH l a → SH m b → ∫ η, ((res a η * res b η : ℝ) : ℂ) ∂sigma2 = 0 :=
    fun {a b} ha hb =>
      (integral_ofReal (𝕜 := ℂ) (f := fun η => res a η * res b η)).trans (by
        rw [SH_orth hlm ha hb]; simp)
  have e : ∀ η, fc p q η * (starRingEnd ℂ) (fc p' q' η) =
      (((res p η * res p' η : ℝ) : ℂ) + ((res q η * res q' η : ℝ) : ℂ)) +
      (I * ((res q η * res p' η : ℝ) : ℂ) - I * ((res p η * res q' η : ℝ) : ℂ)) := fun η => by
    simp only [fc, map_add, map_mul, conj_ofReal, conj_I]
    push_cast; ring_nf; rw [I_sq]; ring
  simp_rw [e]
  have i1 := integrable_S2 (c hp hp')
  have i2 := integrable_S2 (c hq hq')
  have i3 := (integrable_S2 (c hq hp')).const_mul I
  have i4 := (integrable_S2 (c hp hq')).const_mul I
  have j1 : Integrable (fun η => ((res p η * res p' η : ℝ) : ℂ) + ((res q η * res q' η : ℝ) : ℂ))
    sigma2 := i1.add i2
  have j2 : Integrable (fun η => I * ((res q η * res p' η : ℝ) : ℂ) -
    I * ((res p η * res q' η : ℝ) : ℂ)) sigma2 := i3.sub i4
  rw [integral_add j1 j2, integral_add i1 i2, integral_sub i3 i4, integral_const_mul,
    integral_const_mul, z hp hp', z hq hq', z hq hp', z hp hq']
  simp

/-- The Pythagorean theorem -/
lemma pythag {F : ℕ → S2 → ℂ} (hF : ∀ l, Continuous (F l))
    (ho : ∀ l m, l ≠ m → ∫ η, F l η * (starRingEnd ℂ) (F m η) ∂sigma2 = 0) (N : ℕ) :
    ∫ η, ‖∑ l ∈ Finset.range N, F l η‖ ^ 2 ∂sigma2 =
      ∑ l ∈ Finset.range N, ∫ η, ‖F l η‖ ^ 2 ∂sigma2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hS : Continuous fun η => ∑ l ∈ Finset.range N, F l η :=
      continuous_finsetSum _ fun l _ => hF l
    have hx : ∫ η, (∑ l ∈ Finset.range N, F l η) * (starRingEnd ℂ) (F N η) ∂sigma2 = 0 := by
      simp_rw [Finset.sum_mul]
      have hi : ∀ l ∈ Finset.range N,
          Integrable (fun η => F l η * (starRingEnd ℂ) (F N η)) sigma2 := fun l _ =>
        integrable_S2 ((hF l).mul (continuous_conj.comp (hF N)))
      rw [integral_finsetSum _ hi]
      exact Finset.sum_eq_zero fun l hl => ho l N (by have := Finset.mem_range.1 hl; omega)
    have hx' : ∫ η, ((∑ l ∈ Finset.range N, F l η) * (starRingEnd ℂ) (F N η)).re ∂sigma2 = 0 := by
      have hi : Integrable (fun η => (∑ l ∈ Finset.range N, F l η) * (starRingEnd ℂ) (F N η)) sigma2 :=
        integrable_S2 (hS.mul (continuous_conj.comp (hF N)))
      have h1 := reCLM.integral_comp_comm hi
      rw [hx] at h1
      exact h1
    have e : ∀ η, ‖∑ l ∈ Finset.range (N + 1), F l η‖ ^ 2 =
        (‖∑ l ∈ Finset.range N, F l η‖ ^ 2 + ‖F N η‖ ^ 2) +
          2 * ((∑ l ∈ Finset.range N, F l η) * (starRingEnd ℂ) (F N η)).re := fun η => by
      rw [Finset.sum_range_succ, ← normSq_eq_norm_sq, normSq_add, normSq_eq_norm_sq, normSq_eq_norm_sq]
    have i1 : Integrable (fun η => ‖∑ l ∈ Finset.range N, F l η‖ ^ 2) sigma2 :=
      integrable_S2 (hS.norm.pow 2)
    have i2 : Integrable (fun η => ‖F N η‖ ^ 2) sigma2 := integrable_S2 ((hF N).norm.pow 2)
    have i3 : Integrable (fun η => 2 * ((∑ l ∈ Finset.range N, F l η) *
        (starRingEnd ℂ) (F N η)).re) sigma2 :=
      integrable_S2 (continuous_const.mul (continuous_re.comp (hS.mul (continuous_conj.comp (hF N)))))
    have i12 : Integrable (fun η => ‖∑ l ∈ Finset.range N, F l η‖ ^ 2 + ‖F N η‖ ^ 2) sigma2 := i1.add i2
    simp_rw [e]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, hx', ih, Finset.sum_range_succ]
    ring

/-- The class of finite sums `Σ_{l<N} Y_l` -/
structure FS where
  N : ℕ
  p : ℕ → E3 → ℝ
  q : ℕ → E3 → ℝ
  hp : ∀ l, SH l (p l)
  hq : ∀ l, SH l (q l)

namespace FS

variable (φ : FS)

/-- The components -/
noncomputable def c (l : ℕ) : S2 → ℂ := fc (φ.p l) (φ.q l)

/-- The function -/
noncomputable def f (η : S2) : ℂ := ∑ l ∈ Finset.range φ.N, φ.c l η

lemma c_cont (l : ℕ) : Continuous (φ.c l) := fc_cont (φ.hp l) (φ.hq l)

lemma f_cont : Continuous φ.f := continuous_finsetSum _ fun l _ => φ.c_cont l

lemma nn_f : nn φ.f ^ 2 = ∑ l ∈ Finset.range φ.N, nn (φ.c l) ^ 2 := by
  rw [nn_sq]
  have := pythag (F := φ.c) φ.c_cont
    (fun l m h => fc_orth h (φ.hp l) (φ.hq l) (φ.hp m) (φ.hq m)) φ.N
  simp_rw [nn_sq]
  exact this

lemma nn_c_le {l : ℕ} (hl : l ∈ Finset.range φ.N) : nn (φ.c l) ≤ nn φ.f := by
  have h : nn (φ.c l) ^ 2 ≤ nn φ.f ^ 2 := by
    rw [nn_f]
    exact Finset.single_le_sum (f := fun l => nn (φ.c l) ^ 2) (fun _ _ => sq_nonneg _) hl
  exact (abs_le_of_sq_le_sq' h (nn_nonneg _)).2

end FS

/-! ## The translation formula for components -/

/-- `m_l`: `i^{l+1} k h_l(k) (4π)⁻¹` -/
noncomputable def ml (k : ℝ) (l : ℕ) : ℂ :=
  I ^ (l + 1) * ((k : ℂ) * hl l k) * (((4 * Real.pi)⁻¹ : ℝ) : ℂ)

lemma norm_ml_sq (k : ℝ) (l : ℕ) : ‖ml k l‖ ^ 2 ≤ Fh l k := by
  rw [ml, norm_mul, norm_mul, norm_pow, norm_I, one_pow, one_mul, mul_pow, norm_hl_sq, norm_real,
    Real.norm_eq_abs, sq_abs]
  have h1 : (4 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Real.pi_gt_three])
  have h2 : 0 ≤ (4 * Real.pi)⁻¹ := by positivity
  have h3 : 0 ≤ Fh l k := by rw [Fh]; positivity
  have h4 : ((4 * Real.pi)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ h2 h1
  nlinarith

lemma aI_fc {k : ℝ} (hk : 0 < k) {l : ℕ} {p q : E3 → ℝ} (hp : SH l p) (hq : SH l q) {z : E3} {R : ℝ}
    (hR : ‖z‖ < R) : aI k z (fc p q) R =
      I ^ (l + 1) * k * hl l (k * R) * ∫ η : S2, pwv k η z * fc p q η ∂sigma2 := by
  have hR0 : 0 < R := (norm_nonneg z).trans_lt hR
  have c1 := ((Phi_ext k z).cont hR0 hR).1
  have c2 : Continuous fun η : S2 => pwv k η z := by unfold pwv; fun_prop
  have cp : Continuous fun η => (res p η : ℂ) := continuous_ofReal.comp (res_cont hp)
  have cq : Continuous fun η => (res q η : ℂ) := continuous_ofReal.comp (res_cont hq)
  have h1 := layer_formula hk l hp hR
  have h2 := layer_formula hk l hq hR
  have e1 : aI k z (fc p q) R = aI k z (fun η => (res p η : ℂ)) R + I * aI k z (fun η => (res q η : ℂ)) R := by
    have I1 : Integrable (fun η : S2 => Phi k (R • (η : E3) - z) * (res p η : ℂ)) sigma2 :=
      integrable_S2 (c1.mul cp)
    have I2 : Integrable (fun η : S2 => I * (Phi k (R • (η : E3) - z) * (res q η : ℂ))) sigma2 :=
      (integrable_S2 (c1.mul cq)).const_mul I
    rw [aI, aI, aI, ← integral_const_mul, ← integral_add I1 I2]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show _ * fc p q η = _
    rw [fc]; ring
  have e2 : ∫ η : S2, pwv k η z * fc p q η ∂sigma2 = (∫ η : S2, pwv k η z * (res p η : ℂ) ∂sigma2) +
      I * ∫ η : S2, pwv k η z * (res q η : ℂ) ∂sigma2 := by
    have I1 : Integrable (fun η : S2 => pwv k η z * (res p η : ℂ)) sigma2 :=
      integrable_S2 (c2.mul cp)
    have I2 : Integrable (fun η : S2 => I * (pwv k η z * (res q η : ℂ))) sigma2 :=
      (integrable_S2 (c2.mul cq)).const_mul I
    rw [← integral_const_mul, ← integral_add I1 I2]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show _ * fc p q η = _
    rw [fc]; ring
  rw [e1, h1, h2, e2]; ring

/-- A low-frequency component is exactly a Herglotz wave -/
lemma low_comp {k : ℝ} (hk : 0 < k) {l : ℕ} {p q : E3 → ℝ} (hp : SH l p) (hq : SH l q) {z : E3}
    (hz : ‖z‖ < 1) : wI (KN k) (fc p q) z = wI (KM k) (fun η => ml k l * fc p q η) z := by
  have h := aI_fc hk hp hq hz
  have e : wI (KN k) (fc p q) z = aI k z (fc p q) 1 := by
    rw [wI, aI]; simp_rw [one_smul]; rfl
  rw [e, h, mul_one, wI, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  show I ^ (l + 1) * k * hl l k * (pwv k η z * fc p q η) = KM k η z * (ml k l * fc p q η)
  rw [pwv_eq, ml]; ring

/-- A high-frequency component is exponentially small -/
lemma high_comp {r₀ ρ : ℝ} (hr0 : 0 ≤ r₀) (h1 : r₀ < ρ) {k : ℝ} (hk : 0 < k)
    {l : ℕ} {Q : ℝ} (hQ : 0 ≤ Q) (hF : Fh l k ≤ Q * Fh l (k * ρ)) {p q : E3 → ℝ} (hp : SH l p)
    (hq : SH l q) (hρ1 : ρ < 1) {z : E3} (hz : ‖z‖ < r₀) :
    ‖wI (KN k) (fc p q) z‖ ≤ Real.sqrt Q * ((ρ - r₀)⁻¹ * σr * nn (fc p q)) := by
  have hρ : 0 < ρ := hr0.trans_lt h1
  have a1 := aI_fc hk hp hq (show ‖z‖ < 1 by linarith)
  have a2 := aI_fc hk hp hq (show ‖z‖ < ρ by linarith)
  set T := ∫ η : S2, pwv k η z * fc p q η ∂sigma2
  have e : wI (KN k) (fc p q) z = aI k z (fc p q) 1 := by
    rw [wI, aI]; simp_rw [one_smul]; rfl
  have hc := fc_cont hp hq
  -- a rough bound on the sphere of radius `ρ`
  have b1 : ‖aI k z (fc p q) ρ‖ ≤ (ρ - r₀)⁻¹ * σr * nn (fc p q) := by
    have b2 : ‖aI k z (fc p q) ρ‖ ≤ (ρ - r₀)⁻¹ * ∫ η, ‖fc p q η‖ ∂sigma2 := by
      rw [aI, ← integral_const_mul]
      refine norm_integral_le_of_norm_le ((integrable_S2 hc).norm.const_mul _)
        (Eventually.of_forall fun η => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h3 : ρ - r₀ ≤ ‖ρ • (η : E3) - z‖ := by
        have h4 : ‖ρ • (η : E3)‖ = ρ := by
          rw [norm_smul, norm_S2, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
        have := norm_sub_norm_le (ρ • (η : E3)) z
        linarith
      rw [norm_Phi]
      refine inv_anti₀ (by linarith) (h3.trans ?_)
      have := norm_nonneg (ρ • (η : E3) - z)
      nlinarith [Real.pi_gt_three]
    refine b2.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (l1_le_nn (cont_memLp hc)) (inv_nonneg.2 (by linarith))
  have n1 : ‖aI k z (fc p q) 1‖ ^ 2 = Fh l k * ‖T‖ ^ 2 := by
    rw [a1, mul_one, norm_mul, mul_pow, show I ^ (l + 1) * (k : ℂ) * hl l k =
      I ^ (l + 1) * ((k : ℂ) * hl l k) by ring, norm_mul, norm_pow, norm_I, one_pow, one_mul,
      norm_hl_sq]
  have n2 : ρ ^ 2 * ‖aI k z (fc p q) ρ‖ ^ 2 = Fh l (k * ρ) * ‖T‖ ^ 2 := by
    have h5 := norm_hl_sq l (k * ρ)
    rw [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h5
    rw [a2, norm_mul, norm_mul, norm_mul, norm_pow, norm_I, one_pow, one_mul, norm_real,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, ← h5]
    ring
  have n3 : ‖aI k z (fc p q) 1‖ ^ 2 ≤ Q * ‖aI k z (fc p q) ρ‖ ^ 2 := by
    rw [n1]
    calc Fh l k * ‖T‖ ^ 2 ≤ Q * Fh l (k * ρ) * ‖T‖ ^ 2 := mul_le_mul_of_nonneg_right hF (sq_nonneg _)
      _ = Q * (ρ ^ 2 * ‖aI k z (fc p q) ρ‖ ^ 2) := by rw [n2]; ring
      _ ≤ Q * (1 * ‖aI k z (fc p q) ρ‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hQ
          nlinarith
      _ = _ := by ring
  rw [e]
  exact (dist_le_of_sq hQ (norm_nonneg _) n3).trans
    (mul_le_mul_of_nonneg_left b1 (Real.sqrt_nonneg _))

/-! ## The decomposition -/

lemma SH_smul {l : ℕ} {p : E3 → ℝ} (hp : SH l p) (c : ℝ) : SH l (c • p) :=
  ⟨hp.1.smul c, fun x => by rw [laplacian_smul c hp.1.c2.contDiffAt, hp.2, smul_zero]⟩

lemma SH_add {l : ℕ} {p q : E3 → ℝ} (hp : SH l p) (hq : SH l q) : SH l (p + q) :=
  ⟨hp.1.add hq.1, fun x => by
    rw [hp.1.c2.contDiffAt.laplacian_add hq.1.c2.contDiffAt, hp.2, hq.2, add_zero]⟩

/-- Componentwise multiplication by a sequence of complex numbers -/
noncomputable def FS.mul (φ : FS) (a : ℕ → ℂ) : FS where
  N := φ.N
  p := fun l => (a l).re • φ.p l + (-(a l).im) • φ.q l
  q := fun l => (a l).im • φ.p l + (a l).re • φ.q l
  hp := fun l => SH_add (SH_smul (φ.hp l) _) (SH_smul (φ.hq l) _)
  hq := fun l => SH_add (SH_smul (φ.hp l) _) (SH_smul (φ.hq l) _)

lemma FS.mul_c (φ : FS) (a : ℕ → ℂ) (l : ℕ) (η : S2) : (φ.mul a).c l η = a l * φ.c l η := by
  simp only [FS.mul, FS.c, fc, res, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [← re_add_im (a l)]
  push_cast
  ring_nf; rw [I_sq]; ring

lemma wI_sum {K : E3 → E3 → ℂ} (hK : KH K) (φ : FS) {z : E3} (hz : ‖z‖ < 1) :
    wI K φ.f z = ∑ l ∈ Finset.range φ.N, wI K (φ.c l) z := by
  simp only [wI, FS.f, Finset.mul_sum]
  exact integral_finsetSum _ fun l _ => integrable_S2 ((hK.cont_eta hz).mul (φ.c_cont l))

/-- **The decomposition** (version with `e^{−ikη·z}`) -/
theorem split_minus {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr1 : r₀ < 1) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ k : ℝ, 1 ≤ k → ∀ φ : FS, ∃ Ψ : FS, nn Ψ.f ≤ C * nn φ.f ∧
      ∀ z, ‖z‖ < r₀ → ‖wI (KN k) φ.f z - wI (KM k) Ψ.f z‖ ≤ C * Real.exp (-(c * k)) * nn φ.f := by
  set ρ := (2 * r₀ + 1) / 3 with hρ
  set s := (r₀ + 2) / 3 with hs
  have a1 : r₀ < ρ := by rw [hρ]; linarith
  have a2 : ρ < s := by rw [hρ, hs]; linarith
  have a3 : s < 1 := by rw [hs]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨C, θ, hC, hθ0, hθ1, HH⟩ := hankel_high hρ0 a2 a3
  set t := θ ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hθ0 _
  have ht1 : t < 1 := Real.rpow_lt_one hθ0.le hθ1 (by norm_num)
  have ht4 : t ^ 4 = θ := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hθ0.le]; norm_num
  set c := -(s * Real.log t) with hc
  have hc0 : 0 < c := by
    have := Real.log_neg ht0 ht1
    rw [hc]; nlinarith
  set B := (ρ - r₀)⁻¹ * σr with hB
  have hσ : 0 ≤ σr := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := mul_nonneg (inv_nonneg.2 (by linarith)) hσ
  set L := (1 - s ^ 2)⁻¹ with hL
  have hL0 : 0 < L := inv_pos.2 (by nlinarith)
  set C₁ := Real.sqrt C * t⁻¹ * (1 - t)⁻¹ * B with hC₁
  have h1t : 0 < 1 - t := by linarith
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨Real.sqrt L + C₁ + 1, c, by positivity, hc0, fun k hk φ => ?_⟩
  classical
  have hk0 : 0 < k := by linarith
  set a : ℕ → ℂ := fun l => if (l : ℝ) * (l + 1) ≤ s ^ 2 * k ^ 2 then ml k l else 0 with ha
  refine ⟨φ.mul a, ?_, fun z hz => ?_⟩
  · -- the norm
    have h1 : nn (φ.mul a).f ^ 2 ≤ L * nn φ.f ^ 2 := by
      rw [FS.nn_f, FS.nn_f, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      have e : nn ((φ.mul a).c l) ^ 2 = ‖a l‖ ^ 2 * nn (φ.c l) ^ 2 := by
        rw [nn_sq, nn_sq, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun η => ?_)
        show ‖(φ.mul a).c l η‖ ^ 2 = _
        rw [FS.mul_c, norm_mul, mul_pow]
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simp only [ha]
      split_ifs with h
      · exact (norm_ml_sq k l).trans (hankel_low hs0 a3 l hk0 h)
      · rw [norm_zero]; nlinarith
    refine (dist_le_of_sq hL0.le (nn_nonneg _) h1).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (nn_nonneg _)
  · have hz1 : ‖z‖ < 1 := by linarith
    rw [wI_sum (KN_KH k) φ hz1, wI_sum (KM_KH k) (φ.mul a) hz1]
    show ‖(∑ l ∈ Finset.range φ.N, wI (KN k) (φ.c l) z) -
      ∑ l ∈ Finset.range φ.N, wI (KM k) ((φ.mul a).c l) z‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    have hE : Real.exp (-(c * k)) = t ^ (s * k) := by
      rw [Real.rpow_def_of_pos ht0, hc]; congr 1; ring
    have term : ∀ l ∈ Finset.range φ.N, ‖wI (KN k) (φ.c l) z - wI (KM k) ((φ.mul a).c l) z‖ ≤
        (Real.sqrt C * t⁻¹ * B * t ^ (s * k) * nn φ.f) * t ^ l := by
      intro l hl
      have hR0 : 0 ≤ (Real.sqrt C * t⁻¹ * B * t ^ (s * k) * nn φ.f) * t ^ l := by
        have := nn_nonneg φ.f
        have := Real.rpow_nonneg ht0.le (s * k)
        positivity
      have e : wI (KM k) ((φ.mul a).c l) z = wI (KM k) (fun η => a l * φ.c l η) z := by
        congr 1; funext η; exact φ.mul_c a l η
      rw [e]
      by_cases h : (l : ℝ) * (l + 1) ≤ s ^ 2 * k ^ 2
      · have ea : a l = ml k l := by simp only [ha]; rw [if_pos h]
        rw [ea, FS.c, low_comp hk0 (φ.hp l) (φ.hq l) hz1, sub_self, norm_zero]
        exact hR0
      · have ea : a l = 0 := by simp only [ha]; rw [if_neg h]
        have e0 : wI (KM k) (fun η => a l * φ.c l η) z = 0 := by rw [ea, wI]; simp
        rw [e0, sub_zero]
        push Not at h
        have h1 := high_comp hr0 a1 hk0 (by positivity : 0 ≤ C * θ ^ l) (HH l k hk0 h) (φ.hp l)
          (φ.hq l) (by linarith) hz
        have h2 : s * k ≤ l + 1 := by
          have h3 : (s * k) ^ 2 ≤ ((l : ℝ) + 1) ^ 2 := by
            have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
            nlinarith
          exact (abs_le_of_sq_le_sq' h3 (by positivity)).2
        have h4 : Real.sqrt (C * θ ^ l) = Real.sqrt C * (t ^ l * t ^ l) := by
          rw [Real.sqrt_mul hC.le]
          congr 1
          rw [← ht4, ← pow_mul, show t ^ (4 * l) = (t ^ l * t ^ l) * (t ^ l * t ^ l) by ring]
          exact Real.sqrt_mul_self (by positivity)
        have h5 : t ^ l ≤ t⁻¹ * t ^ (s * k) := by
          rw [← Real.rpow_natCast t l, ← Real.rpow_neg_one, ← Real.rpow_add ht0]
          exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1.le (by linarith)
        refine h1.trans ?_
        have h6 := φ.nn_c_le hl
        have h7 : nn (fc (φ.p l) (φ.q l)) ≤ nn φ.f := h6
        have h8 : 0 ≤ t ^ (s * k) := Real.rpow_nonneg ht0.le _
        rw [h4]
        calc Real.sqrt C * (t ^ l * t ^ l) * ((ρ - r₀)⁻¹ * σr * nn (fc (φ.p l) (φ.q l)))
            ≤ Real.sqrt C * ((t⁻¹ * t ^ (s * k)) * t ^ l) * (B * nn φ.f) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h5 (by positivity)) (Real.sqrt_nonneg _))
                (mul_le_mul_of_nonneg_left h7 hB0) (mul_nonneg hB0 (nn_nonneg _)) (by positivity)
          _ = _ := by ring
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum term).trans ?_)
    rw [← Finset.mul_sum]
    have hg : ∑ l ∈ Finset.range φ.N, t ^ l ≤ (1 - t)⁻¹ := by
      rw [← tsum_geometric_of_lt_one ht0.le ht1]
      exact (summable_geometric_of_lt_one ht0.le ht1).sum_le_tsum _ fun j _ => by positivity
    have hP : 0 ≤ Real.sqrt C * t⁻¹ * B * t ^ (s * k) * nn φ.f := by
      have := nn_nonneg φ.f
      have := Real.rpow_nonneg ht0.le (s * k)
      positivity
    refine (mul_le_mul_of_nonneg_left hg hP).trans ?_
    rw [hE]
    calc Real.sqrt C * t⁻¹ * B * t ^ (s * k) * nn φ.f * (1 - t)⁻¹ = C₁ * (t ^ (s * k) * nn φ.f) := by
          rw [hC₁]; ring
      _ ≤ (Real.sqrt L + C₁ + 1) * (t ^ (s * k) * nn φ.f) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (Real.rpow_nonneg ht0.le _) (nn_nonneg _))
          linarith [Real.sqrt_nonneg L]
      _ = _ := by ring

/-! ## `η ↦ −η` -/

/-- The class after reflection -/
noncomputable def FS.neg (φ : FS) : FS := φ.mul fun l => (-1) ^ l

lemma FS.neg_f (φ : FS) (η : S2) : φ.neg.f η = φ.f (sphRot (LinearIsometryEquiv.neg ℝ) η) := by
  show ∑ l ∈ Finset.range φ.N, (φ.mul fun l => (-1) ^ l).c l η = ∑ l ∈ Finset.range φ.N, _
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [FS.mul_c]
  have h : ∀ {p : E3 → ℝ}, SH l p → res p (sphRot (LinearIsometryEquiv.neg ℝ) η) = (-1) ^ l * res p η :=
    fun {p} hp => by
      have := hp.1.2 (-1) (η : E3)
      rw [neg_one_smul] at this
      exact this
  simp only [FS.c, fc]
  rw [h (φ.hp l), h (φ.hq l)]; push_cast; ring

lemma FS.neg_nn (φ : FS) : nn φ.neg.f = nn φ.f := by
  have h : nn φ.neg.f ^ 2 = nn φ.f ^ 2 := by
    rw [FS.nn_f, FS.nn_f]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [nn_sq, nn_sq]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show ‖(φ.mul fun l => (-1) ^ l).c l η‖ ^ 2 = _
    rw [FS.mul_c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have := nn_nonneg φ.neg.f
  have := nn_nonneg φ.f
  exact (pow_left_inj₀ ‹_› ‹_› two_ne_zero).1 h

lemma wI_neg (k : ℝ) (φ : FS) (z : E3) : wI (KE k) φ.neg.f z = wI (KM k) φ.f z := by
  have mp := sphRot_mp (LinearIsometryEquiv.neg ℝ)
  have h := mp.integral_comp (sphRot (LinearIsometryEquiv.neg ℝ)).measurableEmbedding
    (fun η : S2 => KM k η z * φ.f η)
  rw [wI, wI]
  refine Eq.trans ?_ h
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  show KE k η z * φ.neg.f η = KM k (sphRot (LinearIsometryEquiv.neg ℝ) η : S2) z * φ.f _
  rw [φ.neg_f]
  congr 1
  have e : ((sphRot (LinearIsometryEquiv.neg ℝ) η : S2) : E3) = -(η : E3) := rfl
  rw [KE, KM, e, inner_neg_left]
  congr 1; push_cast; ring

/-- **The decomposition** (version with `e^{+ikη·z}`) -/
theorem split_plus {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr1 : r₀ < 1) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ k : ℝ, 1 ≤ k → ∀ φ : FS, ∃ Ψ : FS, nn Ψ.f ≤ C * nn φ.f ∧
      ∀ z, ‖z‖ < r₀ → ‖wI (KN k) φ.f z - wI (KE k) Ψ.f z‖ ≤ C * Real.exp (-(c * k)) * nn φ.f := by
  obtain ⟨C, c, hC, hc, H⟩ := split_minus hr0 hr1
  refine ⟨C, c, hC, hc, fun k hk φ => ?_⟩
  obtain ⟨Ψ, h1, h2⟩ := H k hk φ
  exact ⟨Ψ.neg, by rw [Ψ.neg_nn]; exact h1, fun z hz => by rw [wI_neg]; exact h2 z hz⟩

/-! ## Density -/

lemma SH_zero (l : ℕ) : SH l 0 :=
  ⟨⟨contDiff_const, fun t x => by simp⟩, fun x => by
    show Δ (fun _ : E3 => (0 : ℝ)) x = 0
    rw [laplacian_const]; rfl⟩

lemma span_repr {g : S2 → ℝ} (hg : g ∈ SHspan) : ∃ (N : ℕ) (p : ℕ → E3 → ℝ), (∀ l, SH l (p l)) ∧
    ∀ M, N ≤ M → ∀ η, g η = ∑ l ∈ Finset.range M, res (p l) η := by
  classical
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, p, hp, rfl⟩ := hg
    refine ⟨m + 1, fun l => if l = m then p else 0, fun l => ?_, fun M hM η => ?_⟩
    · by_cases h : l = m
      · subst h; simpa using hp
      · simpa [h] using SH_zero l
    · rw [Finset.sum_eq_single m]
      · simp
      · intro l _ h; simp [h, res]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  | zero => exact ⟨0, fun _ => 0, SH_zero, fun M _ η => by simp [res]⟩
  | add a b _ _ h1 h2 =>
    obtain ⟨N, p, hp, H⟩ := h1
    obtain ⟨N', p', hp', H'⟩ := h2
    refine ⟨max N N', fun l => p l + p' l, fun l => SH_add (hp l) (hp' l), fun M hM η => ?_⟩
    rw [Pi.add_apply, H M ((le_max_left _ _).trans hM), H' M ((le_max_right _ _).trans hM),
      ← Finset.sum_add_distrib]
    rfl
  | smul c a _ h1 =>
    obtain ⟨N, p, hp, H⟩ := h1
    refine ⟨N, fun l => c • p l, fun l => SH_smul (hp l) c, fun M hM η => ?_⟩
    rw [Pi.smul_apply, H M hM, smul_eq_mul, Finset.mul_sum]
    rfl

lemma nn_le_of_bound {f : S2 → ℂ} (hf : Continuous f) {A : ℝ} (hA : 0 ≤ A) (h : ∀ η, ‖f η‖ ≤ A) :
    nn f ≤ A * σr := by
  have h1 : ∫ η, ‖f η‖ ^ 2 ∂sigma2 ≤ A ^ 2 * sigma2.real univ := by
    calc ∫ η, ‖f η‖ ^ 2 ∂sigma2 ≤ ∫ _η, A ^ 2 ∂sigma2 :=
          integral_mono (integrable_S2 (hf.norm.pow 2)) (integrable_const _)
            fun η => pow_le_pow_left₀ (norm_nonneg _) (h η) 2
      _ = _ := by simp [mul_comm]
  calc nn f ≤ Real.sqrt (A ^ 2 * sigma2.real univ) := Real.sqrt_le_sqrt h1
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA, σr]

lemma nn_add_le {f g : S2 → ℂ} (hf : MemLp f 2 sigma2) (hg : MemLp g 2 sigma2) :
    nn (fun η => f η + g η) ≤ nn f + nn g := by
  have e : ∀ {f : S2 → ℂ}, MemLp f 2 sigma2 → nn f = (eLpNorm f 2 sigma2).toReal := fun hf => by
    rw [nn, ← toReal_eLpNorm_sq hf, Real.sqrt_sq ENNReal.toReal_nonneg]
  have hfg : MemLp (fun η => f η + g η) 2 sigma2 := hf.add hg
  rw [e hf, e hg, e hfg, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

/-- **Density** -/
theorem fs_dense {f : S2 → ℂ} (hf : MemLp f 2 sigma2) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : FS, nn (fun η => f η - φ.f η) ≤ ε := by
  have hσ : 0 ≤ σr := Real.sqrt_nonneg _
  have hf' : MemLp f (ENNReal.ofReal 2) sigma2 := by simpa using hf
  haveI : sigma2.Regular := by unfold sigma2; infer_instance
  obtain ⟨g, -, hgε, hgc, -⟩ := hf'.exists_hasCompactSupport_integral_rpow_sub_le two_pos
    (by positivity : 0 < (ε / 2) ^ 2)
  set δ := ε / (4 * (σr + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨a, ha, hac, haδ⟩ := SH_dense (continuous_re.comp hgc) hδ0
  obtain ⟨b, hb, hbc, hbδ⟩ := SH_dense (continuous_im.comp hgc) hδ0
  obtain ⟨N, p, hp, H⟩ := span_repr ha
  obtain ⟨N', q, hq, H'⟩ := span_repr hb
  let φ : FS := ⟨max N N', p, q, hp, hq⟩
  have hφ : ∀ η, φ.f η = (a η : ℂ) + I * (b η : ℂ) := fun η => by
    rw [H (max N N') (le_max_left _ _), H' (max N N') (le_max_right _ _)]
    show ∑ l ∈ Finset.range (max N N'), ((res (p l) η : ℂ) + I * (res (q l) η : ℂ)) = _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; push_cast; rfl
  refine ⟨φ, ?_⟩
  have h1 : nn (fun η => f η - g η) ≤ ε / 2 := by
    have : ∫ η, ‖f η - g η‖ ^ 2 ∂sigma2 ≤ (ε / 2) ^ 2 := by simpa using hgε
    calc _ ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt this
      _ = _ := Real.sqrt_sq (by linarith)
  have h2 : nn (fun η => g η - φ.f η) ≤ (2 * δ) * σr := by
    refine nn_le_of_bound (hgc.sub φ.f_cont) (by positivity) fun η => ?_
    have e : g η - φ.f η = (((g η).re - a η : ℝ) : ℂ) + I * (((g η).im - b η : ℝ) : ℂ) := by
      rw [hφ]; conv_lhs => rw [← re_add_im (g η)]
      push_cast; ring
    show ‖g η - φ.f η‖ ≤ 2 * δ
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_sub_comm, abs_sub_comm (g η).im]
    have u1 : |a η - (g η).re| < δ := haδ η
    have u2 : |b η - (g η).im| < δ := hbδ η
    linarith
  have h3 : (2 * δ) * σr ≤ ε / 2 := by
    rw [hδ, div_eq_mul_inv]
    have : (4 * (σr + 1))⁻¹ * σr ≤ 1 / 4 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith
    nlinarith
  have hgL := cont_memLp hgc
  have h4 := nn_add_le (hf.sub hgL) (hgL.sub (cont_memLp φ.f_cont))
  have e : (fun η => f η - φ.f η) = fun η => (f - g) η + (g - φ.f) η := by
    funext η; simp
  rw [e]
  refine h4.trans ?_
  have h1' : nn (f - g) ≤ ε / 2 := h1
  have h2' : nn (g - φ.f) ≤ (2 * δ) * σr := h2
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.split_plus
#print axioms PaperVerify.IM3.fs_dense
