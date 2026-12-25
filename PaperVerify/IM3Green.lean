import PaperVerify.IM3Conv
import PaperVerify.PDE.Resolvent
import PaperVerify.IM8IntOp5
import PaperVerify.IM8Fredholm
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Existence, uniqueness and reciprocity of outgoing solutions

Conditions on the medium, `Med r₀ μ n`: `n ∈ C¹`, `n = 1` for `|x| ≥ r₀`, and (NT). Always `k ≥ 1`.
* `helm_conv_C1`: if `h ∈ C¹_c`, then `(Δ + k²)(Φ_k * h) = −h`;
* `outgoing_zero`: an outgoing solution of the homogeneous equation vanishes (by `PDE.resolvent_estimate`);
* `exists_outgoing`: for `F ∈ C¹_c` an outgoing solution exists and has the form `Φ_k * h`,
  `h = F + k²(n²−1)u` (Fredholm alternative on `L²(B_R)`; Rellich's lemma is not used, injectivity comes
  from (NT));
* `exists_scatGreen`, `scatGreen_unique`, `scatGreen_symm`: existence, uniqueness and reciprocity of the
  scattering Green function.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Complex Function Laplacian
open PaperVerify.PDE PaperVerify.IM8
open scoped ContDiff ENNReal

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- Assumptions on the medium (the part of (B) that is used, together with (NT)) -/
structure Med (r₀ μ : ℝ) (n : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ 1 n
  one : ∀ x, r₀ ≤ ‖x‖ → n x = 1
  nt : NT μ n

lemma CausticClass.mem.med {𝒩 : CausticClass} {n : E3 → ℝ} (h : 𝒩.mem n) :
    Med 𝒩.r₀ 𝒩.μ n := ⟨h.1.of_le (by exact_mod_cast le_top), h.2.2.1, h.2.2.2.2⟩

/-- The potential `V = k²(n²−1)` -/
noncomputable def pot (n : E3 → ℝ) (k : ℝ) (x : E3) : ℂ := ((k ^ 2 * (n x ^ 2 - 1) : ℝ) : ℂ)

lemma Med.pot_contDiff {r₀ μ : ℝ} {n : E3 → ℝ} (h : Med r₀ μ n) (k : ℝ) :
    ContDiff ℝ 1 (pot n k) :=
  ofRealCLM.contDiff.comp (contDiff_const.mul ((h.smooth.pow 2).sub contDiff_const))

lemma Med.pot_zero {r₀ μ : ℝ} {n : E3 → ℝ} (h : Med r₀ μ n) (k : ℝ) {x : E3} (hx : r₀ ≤ ‖x‖) :
    pot n k x = 0 := by simp [pot, h.one x hx]

lemma hcs_of_zero {f : E3 → ℂ} {ρ : ℝ} (hf : ∀ x, ρ ≤ ‖x‖ → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) ρ) fun x hx => hf x (by
    have : ρ < ‖x‖ := by simpa using hx
    exact this.le)

/-! ## Fubini -/

lemma locInt_Phi (k : ℝ) : LocInt (Phi (E := E3) k) := by
  intro R
  have h := (integrableOn_inv_norm_sub_ball (volume : Measure E3) finE3 0 R).const_mul
    (4 * Real.pi)⁻¹
  refine Integrable.mono' h (measurable_Phi k).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [norm_Phi, mul_inv]; simp

/-- The integrand in two variables -/
noncomputable def Hk (k : ℝ) (f g : E3 → ℂ) (x y : E3) : ℂ := Phi k (y - x) * f y * g x

lemma Hk_meas (k : ℝ) {f g : E3 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    AEStronglyMeasurable (fun q : E3 × E3 => Hk k f g q.1 q.2)
      ((volume : Measure E3).prod volume) := by
  have h0 : Measurable fun q : E3 × E3 => q.2 - q.1 := measurable_snd.sub measurable_fst
  have h1 : Measurable fun q : E3 × E3 => Phi k (q.2 - q.1) := (measurable_Phi k).comp h0
  have h2 : Measurable fun q : E3 × E3 => f q.2 := hf.measurable.comp measurable_snd
  have h3 : Measurable fun q : E3 × E3 => g q.1 := hg.measurable.comp measurable_fst
  exact ((h1.mul h2).mul h3).aestronglyMeasurable

lemma Hk_norm_int (k : ℝ) (f g : E3 → ℂ) (x : E3) :
    ∫ y, ‖Hk k f g x y‖ = (∫ w, ‖f (x + w)‖ • ‖Phi k w‖) * ‖g x‖ := by
  rw [← integral_add_left_eq_self (μ := (volume : Measure E3)) (fun y => ‖Hk k f g x y‖) x,
    ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  show ‖Hk k f g x (x + w)‖ = ‖f (x + w)‖ * ‖Phi k w‖ * ‖g x‖
  rw [Hk, add_sub_cancel_left, norm_mul, norm_mul]; ring

lemma Hk_integrable (k : ℝ) {f g : E3 → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    Integrable (fun q : E3 × E3 => Hk k f g q.1 q.2) ((volume : Measure E3).prod volume) := by
  have a1 : ∀ x, Integrable (fun y => Hk k f g x y) := fun x => by
    have := (integrable_conv_integrand' finE3 k hf hfs x).mul_const (g x)
    exact this
  refine (integrable_prod_iff (Hk_meas k hf hg)).2 ⟨Eventually.of_forall a1, ?_⟩
  have hc : Continuous fun x => ∫ w, ‖f (x + w)‖ • ‖Phi k w‖ :=
    continuous_shift (𝕜 := ℝ) (h := fun y => ‖f y‖) (locInt_Phi k).norm' hf.norm hfs.norm
  have h2 : Integrable fun x => (∫ w, ‖f (x + w)‖ • ‖Phi k w‖) * ‖g x‖ :=
    (hc.mul hg.norm).integrable_of_hasCompactSupport hgs.norm.mul_left
  exact h2.congr (Eventually.of_forall fun x => (Hk_norm_int k f g x).symm)

/-- `∫ (Φ_k*f) g = ∫ f (Φ_k*g)` -/
theorem conv_symm (k : ℝ) {f g : E3 → ℂ} (hf : Continuous f) (hfs : HasCompactSupport f)
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    ∫ x, conv k f x * g x = ∫ x, f x * conv k g x := by
  have hs := integral_integral_swap (f := Hk k f g) (Hk_integrable k hf hfs hg hgs)
  have e1 : ∀ x, conv k f x * g x = ∫ y, Hk k f g x y := fun x => by
    rw [conv, ← integral_mul_const]; rfl
  have e2 : ∀ y, f y * conv k g y = ∫ x, Hk k f g x y := fun y => by
    rw [conv, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show f y * (Phi k (x - y) * g x) = Phi k (y - x) * f y * g x
    rw [← Phi_neg k (x - y), neg_sub]; ring
  simp_rw [e1, e2]
  exact hs

/-! ## For `h ∈ C¹_c` the volume potential solves the Helmholtz equation -/

lemma laplacian_ofReal {g : E3 → ℝ} (hg : ContDiff ℝ 2 g) (x : E3) :
    Δ (fun y => (g y : ℂ)) x = ((Δ g x : ℝ) : ℂ) := laplacian_clm_comp ofRealCLM hg x

lemma laplacian_hcs {g : E3 → ℝ} (hgs : HasCompactSupport g) : HasCompactSupport (Δ g) :=
  HasCompactSupport.intro hgs.isCompact fun _ hy => laplacian_eq_zero_of_notMem_tsupport hy

lemma continuous_laplacian_c {u : E3 → ℂ} (hu : ContDiff ℝ 2 u) : Continuous (Δ u) := by
  have h1 : Continuous fun x => (Δ u x).re := by
    simp_rw [← laplacian_re hu]; exact laplacian_continuous (reCLM.contDiff.comp hu)
  have h2 : Continuous fun x => (Δ u x).im := by
    simp_rw [← laplacian_im hu]; exact laplacian_continuous (imCLM.contDiff.comp hu)
  have e : (Δ u) = fun x => ((Δ u x).re : ℂ) + ((Δ u x).im : ℂ) * I := by
    funext x; exact (re_add_im _).symm
  rw [e]
  exact (continuous_ofReal.comp h1).add ((continuous_ofReal.comp h2).mul continuous_const)

lemma green_c {g : E3 → ℝ} (hg : ContDiff ℝ 2 g) (hgs : HasCompactSupport g) {u : E3 → ℂ}
    (hu : ContDiff ℝ 2 u) : ∫ y, (g y : ℂ) * Δ u y = ∫ y, u y * ((Δ g y : ℝ) : ℂ) := by
  have hLg : Continuous (Δ g) := laplacian_continuous hg
  have hLs := laplacian_hcs hgs
  have hgc : HasCompactSupport fun y => (g y : ℂ) := hgs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have hLc : HasCompactSupport fun y => ((Δ g y : ℝ) : ℂ) :=
    hLs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have i1 : Integrable fun y => (g y : ℂ) * Δ u y :=
    ((continuous_ofReal.comp hg.continuous).mul (continuous_laplacian_c hu)).integrable_of_hasCompactSupport
      hgc.mul_right
  have i2 : Integrable fun y => u y * ((Δ g y : ℝ) : ℂ) :=
    (hu.continuous.mul (continuous_ofReal.comp hLg)).integrable_of_hasCompactSupport hLc.mul_left
  have hre : ContDiff ℝ 2 fun y => (u y).re := reCLM.contDiff.comp hu
  have him : ContDiff ℝ 2 fun y => (u y).im := imCLM.contDiff.comp hu
  have h0 : ∫ y, (u y * ((Δ g y : ℝ) : ℂ) - (g y : ℂ) * Δ u y) = 0 := by
    apply Complex.ext
    · have := reCLM.integral_comp_comm (i2.sub i1)
      have g1 := green_compact (volume : Measure E3) hg hgs hre
      simp only [reCLM_apply, Pi.sub_apply] at this
      rw [← this, zero_re, ← g1]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [laplacian_re hu]
    · have := imCLM.integral_comp_comm (i2.sub i1)
      have g1 := green_compact (volume : Measure E3) hg hgs him
      simp only [imCLM_apply, Pi.sub_apply] at this
      rw [← this, zero_im, ← g1]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp [laplacian_im hu]
  rw [integral_sub i2 i1] at h0
  exact (sub_eq_zero.1 h0).symm

/-- **`(Δ + k²)(Φ_k * h) = −h` for `h ∈ C¹_c`** -/
theorem helm_conv_C1 (k : ℝ) {h : E3 → ℂ} (hh : ContDiff ℝ 1 h) (hhs : HasCompactSupport h)
    (x : E3) : Δ (conv k h) x + (k : ℂ) ^ 2 * conv k h x = -h x := by
  have hu : ContDiff ℝ 2 (conv k h) := by
    simpa using contDiff_conv_succ k 1 (by simpa using hh) hhs
  set f : E3 → ℂ := fun x => Δ (conv k h) x + (k : ℂ) ^ 2 * conv k h x + h x with hf
  have hfc : Continuous f :=
    ((continuous_laplacian_c hu).add (continuous_const.mul hu.continuous)).add hh.continuous
  have key : ∀ g : E3 → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ x, g x • f x = 0 := by
    intro g hg hgs
    have hg2 : ContDiff ℝ 2 g := by exact_mod_cast contDiff_infty.1 hg 2
    have hgc : ContDiff ℝ 2 fun y => (g y : ℂ) := ofRealCLM.contDiff.comp hg2
    have hgcs : HasCompactSupport fun y => (g y : ℂ) :=
      hgs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    set G : E3 → ℂ := fun y => Δ (fun y => (g y : ℂ)) y + (k : ℂ) ^ 2 * (g y : ℂ) with hG
    have hGc : Continuous G := (continuous_laplacian_c hgc).add (continuous_const.mul hgc.continuous)
    have hLcs : HasCompactSupport fun y => ((Δ g y : ℝ) : ℂ) :=
      (laplacian_hcs hgs).comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    have hGs : HasCompactSupport G := by
      have e : G = fun y => ((Δ g y : ℝ) : ℂ) + (k : ℂ) ^ 2 * (g y : ℂ) := by
        funext y; simp only [hG]; rw [laplacian_ofReal hg2]
      rw [e]; exact hLcs.add hgcs.mul_left
    have hrep : ∀ y, conv k G y = -(g y : ℂ) := fun y => helm_rep finE3 k hgc hgcs y
    have hsymm := conv_symm k hh.continuous hhs hGc hGs
    have hgr := green_c hg2 hgs hu
    have i1 : Integrable fun y => (g y : ℂ) * Δ (conv k h) y :=
      (hgc.continuous.mul (continuous_laplacian_c hu)).integrable_of_hasCompactSupport hgcs.mul_right
    have i2 : Integrable fun y => (k : ℂ) ^ 2 * (conv k h y * (g y : ℂ)) :=
      (continuous_const.mul (hu.continuous.mul hgc.continuous)).integrable_of_hasCompactSupport
        (hgcs.mul_left.mul_left)
    have i3 : Integrable fun y => (g y : ℂ) * h y :=
      (hgc.continuous.mul hh.continuous).integrable_of_hasCompactSupport hgcs.mul_right
    have i4 : Integrable fun y => conv k h y * ((Δ g y : ℝ) : ℂ) :=
      (hu.continuous.mul (continuous_ofReal.comp (laplacian_continuous hg2))).integrable_of_hasCompactSupport
        hLcs.mul_left
    calc ∫ x, g x • f x = ∫ x, ((g x : ℂ) * Δ (conv k h) x + (k : ℂ) ^ 2 * (conv k h x * (g x : ℂ))
            + (g x : ℂ) * h x) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [hf, real_smul]; ring
      _ = (∫ x, conv k h x * ((Δ g x : ℝ) : ℂ)) + (∫ x, (k : ℂ) ^ 2 * (conv k h x * (g x : ℂ)))
            + ∫ x, (g x : ℂ) * h x := by
          have i12 : Integrable fun y => (g y : ℂ) * Δ (conv k h) y +
              (k : ℂ) ^ 2 * (conv k h y * (g y : ℂ)) := i1.add i2
          rw [integral_add i12 i3, integral_add i1 i2, hgr]
      _ = (∫ x, conv k h x * G x) + ∫ x, (g x : ℂ) * h x := by
          rw [← integral_add i4 i2]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [hG]; rw [laplacian_ofReal hg2]; ring
      _ = 0 := by
          rw [hsymm]; simp_rw [hrep]
          have i5 : Integrable fun y => h y * -(g y : ℂ) :=
            (i3.neg).congr (Eventually.of_forall fun x => by
              show -((g x : ℂ) * h x) = h x * -(g x : ℂ)
              ring)
          rw [← integral_add i5 i3]
          have e0 : ∀ x, h x * -(g x : ℂ) + (g x : ℂ) * h x = 0 := fun x => by ring
          simp_rw [e0, integral_zero]
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure E3))
    hfc.locallyIntegrable key
  have h0 : f = fun _ => 0 := (hfc.ae_eq_iff_eq (μ := volume) continuous_const).1 hae
  have := congrFun h0 x
  simp only [hf] at this
  exact eq_neg_of_add_eq_zero_left this

/-! ## Uniqueness -/

lemma Med.bdd {r₀ μ : ℝ} {n : E3 → ℝ} (h : Med r₀ μ n) : ∃ B, 0 < B ∧ ∀ x, n x ^ 2 ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) r₀).exists_bound_of_continuousOn
    (h.smooth.continuous.pow 2).continuousOn
  refine ⟨max C 1, by positivity, fun x => ?_⟩
  rcases le_total r₀ ‖x‖ with hx | hx
  · rw [h.one x hx]; simp
  · exact ((le_abs_self _).trans (hC x (by simpa using hx))).trans (le_max_left _ _)

/-- **An outgoing solution of the homogeneous equation vanishes** -/
theorem outgoing_zero {r₀ μ : ℝ} (hμ : 0 < μ) {n : E3 → ℝ} (h : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k)
    {u : E3 → ℂ} (hu : ContDiff ℝ 2 u)
    (heq : ∀ x, Δ u x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * u x = 0)
    (hout : Outgoing k (fun x => (u x).re) (fun x => (u x).im)) (x0 : E3) : u x0 = 0 := by
  obtain ⟨B, hB0, hB⟩ := h.bdd
  set R0 := max r₀ ‖x0‖ + 1 with hR0
  have hR0r : r₀ < R0 := by have := le_max_left r₀ ‖x0‖; linarith
  have hR0x : ‖x0‖ < R0 := by have := le_max_right r₀ ‖x0‖; linarith
  have hR0p : 0 < R0 := (norm_nonneg _).trans_lt hR0x
  obtain ⟨R, C, hR, -, H⟩ := resolvent_estimate finE3 (volume : Measure E3) hμ hB0 hR0p
  have ha : ContDiff ℝ 2 fun x => (u x).re := reCLM.contDiff.comp hu
  have hb : ContDiff ℝ 2 fun x => (u x).im := imCLM.contDiff.comp hu
  have H1 := H k hk (fun x => n x ^ 2) (fun x => (u x).re) (fun x => (u x).im) (fun _ => 0)
    (fun _ => 0) (h.smooth.pow 2) (fun x hx => by simp [h.one x (hR0r.trans hx).le]) hB
    (fun x => h.nt x) ha hb continuous_const continuous_const
    (fun x => by
      have := congrArg Complex.re (heq x)
      rw [laplacian_re hu]; simpa [-ofReal_mul, -ofReal_pow, re_ofReal_mul] using this)
    (fun x => by
      have := congrArg Complex.im (heq x)
      rw [laplacian_im hu]; simpa [-ofReal_mul, -ofReal_pow, im_ofReal_mul] using this)
    (fun _ _ => ⟨rfl, rfl⟩) hout
  have hc : Continuous fun x => (u x).re ^ 2 + (u x).im ^ 2 :=
    (ha.continuous.pow 2).add (hb.continuous.pow 2)
  have h1 : 0 ≤ ∫ x in ball (0 : E3) R, (gradSq (fun x => (u x).re) x + gradSq (fun x => (u x).im) x) :=
    setIntegral_nonneg measurableSet_ball fun x _ =>
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ ∫ x in ball (0 : E3) R, ((u x).re ^ 2 + (u x).im ^ 2) :=
    setIntegral_nonneg measurableSet_ball fun x _ => by positivity
  have h3 : ∫ x in ball (0 : E3) R, ((u x).re ^ 2 + (u x).im ^ 2) = 0 := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, integral_zero,
      mul_zero] at H1
    have : 1 * ∫ x in ball (0 : E3) R, ((u x).re ^ 2 + (u x).im ^ 2) ≤
        k ^ 2 * ∫ x in ball (0 : E3) R, ((u x).re ^ 2 + (u x).im ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) h2
    linarith
  have hint : IntegrableOn (fun x => (u x).re ^ 2 + (u x).im ^ 2) (ball (0 : E3) R) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h4 := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x => (by positivity : (0:ℝ) ≤ (u x).re ^ 2 + (u x).im ^ 2)) hint).1 h3
  have h5 := Measure.eqOn_open_of_ae_eq h4 isOpen_ball hc.continuousOn continuousOn_const
  have h6 : (u x0).re ^ 2 + (u x0).im ^ 2 = 0 := h5 (mem_ball_zero_iff.2 (hR0x.trans hR))
  apply Complex.ext
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (u x0).re, sq_nonneg (u x0).im])
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (u x0).re, sq_nonneg (u x0).im])

/-- Two outgoing solutions with the same source are equal -/
theorem outgoing_unique {r₀ μ : ℝ} (hμ : 0 < μ) {n : E3 → ℝ} (h : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k)
    {F u v : E3 → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hue : ∀ x, Δ u x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * u x = -F x)
    (hve : ∀ x, Δ v x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * v x = -F x)
    (huo : Outgoing k (fun x => (u x).re) (fun x => (u x).im))
    (hvo : Outgoing k (fun x => (v x).re) (fun x => (v x).im)) : u = v := by
  funext x
  have hd := fun {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) => hf.differentiable (by norm_num)
  have ho := huo.sub hvo (hd (reCLM.contDiff.comp hu)) (hd (imCLM.contDiff.comp hu))
    (hd (reCLM.contDiff.comp hv)) (hd (imCLM.contDiff.comp hv))
  have := outgoing_zero hμ h hk (hu.sub hv) (fun y => by
    have e : Δ (u - v) y = Δ u y - Δ v y := by
      have e0 : u - v = u + fun x => -v x := by funext z; simp [sub_eq_add_neg]
      have e1 : Δ (fun x => -v x) y = -Δ v y := by
        simpa using laplacian_clm_comp (-(ContinuousLinearMap.id ℝ ℂ)) hv y
      rw [e0, (hu.contDiffAt).laplacian_add (hv.neg.contDiffAt), e1]; ring
    show Δ (u - v) y + ((k ^ 2 * n y ^ 2 : ℝ) : ℂ) * (u y - v y) = 0
    rw [e]
    linear_combination hue y - hve y) (by simpa using ho) x
  exact sub_eq_zero.1 (by simpa using this)

/-! ## Existence -/

section Exist

variable {r₀ μ : ℝ} {n : E3 → ℝ} (h : Med r₀ μ n) (k R : ℝ)

/-- The kernel `V(x)Φ_k(z−x)` -/
noncomputable def kV (n : E3 → ℝ) (k : ℝ) (p : E3 × E3) : ℂ := pot n k p.1 * Phi k (p.2 - p.1)

include h in
lemma kV_meas : StronglyMeasurable (kV n k) :=
  (((h.pot_contDiff k).continuous.measurable.comp measurable_fst).mul
    ((measurable_Phi k).comp (measurable_snd.sub measurable_fst))).stronglyMeasurable

include h in
lemma pot_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖pot n k x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (h.pot_contDiff k).continuous.bounded_above_of_compact_support
    (hcs_of_zero fun x hx => h.pot_zero k hx)
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

lemma norm_PhiK_eq (x z : E3) : ‖PhiK k (x, z)‖ = ‖Phi k (z - x)‖ := by
  rw [norm_Phi, PhiK, norm_div, norm_exp_ofReal_mul_I, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), one_div, norm_sub_rev]

include h in
lemma kV_fin : ∫⁻ p, ‖kV n k p‖ₑ ^ (2 : ℝ)
    ∂((volume.restrict (ball (0 : E3) R)).prod (volume.restrict (ball (0 : E3) R))) ≠ (⊤ : ℝ≥0∞) := by
  obtain ⟨C, hC0, hC⟩ := pot_bdd h k
  have h1 := PhiK_L2_fin k (measurableSet_ball (x := (0 : E3)) (ε := R)) (le_refl _)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C ^ 2)) h1) ?_
  rw [← lintegral_const_mul _ ((PhiK_measurable k).measurable.enorm.pow_const _)]
  refine lintegral_mono fun p => ?_
  rw [enorm_rpow_two, enorm_rpow_two, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [kV, norm_mul, mul_pow, norm_PhiK_eq k p.1 p.2]
  gcongr
  exact hC _

/-- Bootstrap: if `v = F + V·Φ_k*v` in `L²(B_R)` (almost everywhere), then `v` has a representative in `C¹_c` -/
lemma bootstrap (hrR : r₀ ≤ R) {F : E3 → ℂ} (hF : ContDiff ℝ 1 F) (hF0 : ∀ x, R ≤ ‖x‖ → F x = 0)
    (h : Med r₀ μ n) {v : E3 → ℂ} (hv : MemLp v 2 (volume.restrict (ball (0 : E3) R)))
    (hve : ∀ᵐ x ∂(volume.restrict (ball (0 : E3) R)),
      v x = F x + pot n k x * conv k ((ball (0 : E3) R).indicator v) x) :
    ∃ g : E3 → ℂ, ContDiff ℝ 1 g ∧ (∀ x, R ≤ ‖x‖ → g x = 0) ∧
      (∀ x, g x = F x + pot n k x * conv k g x) ∧ v =ᵐ[volume.restrict (ball (0 : E3) R)] g := by
  set w := (ball (0 : E3) R).indicator v with hw
  have hwL : MemLp w 2 volume := (memLp_indicator_iff_restrict (measurableSet_ball (x := (0 : E3)) (ε := R)).nullMeasurableSet).2 hv
  have hw0 : ∀ y, R ≤ ‖y‖ → w y = 0 := fun y hy => indicator_of_notMem (by simpa using hy) _
  have hwc := continuous_conv_L2 k hwL hw0
  set g : E3 → ℂ := fun x => F x + pot n k x * conv k w x with hg
  have hg0 : ∀ x, R ≤ ‖x‖ → g x = 0 := fun x hx => by
    simp [hg, hF0 x hx, h.pot_zero k (hrR.trans hx)]
  have hgs : HasCompactSupport g := hcs_of_zero hg0
  have hgc : Continuous g := hF.continuous.add ((h.pot_contDiff k).continuous.mul hwc)
  have hae : w =ᵐ[volume] g := by
    have h1 := (ae_restrict_iff' measurableSet_ball).1 hve
    filter_upwards [h1] with x hx
    by_cases hxb : x ∈ ball (0 : E3) R
    · rw [hw, indicator_of_mem hxb]; exact hx hxb
    · have : R ≤ ‖x‖ := by simpa using hxb
      rw [hw0 x this, hg0 x this]
  have hconv : conv k w = conv k g := by
    funext x
    exact integral_congr_ae (hae.mono fun y hy => by simp only [hy])
  have hC1 : ContDiff ℝ 1 (conv k w) := hconv ▸ contDiff_one_conv k hgc hgs
  exact ⟨g, hF.add ((h.pot_contDiff k).mul hC1), hg0, fun x => by rw [← hconv], hve⟩

include h in
/-- If `g = F + V·Φ_k*g` and `g ∈ C¹_c`, then `u = Φ_k*g` is a `C²` outgoing solution with source `F` -/
lemma sol_of_fix {F g : E3 → ℂ} (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g)
    (hfix : ∀ x, g x = F x + pot n k x * conv k g x) :
    ContDiff ℝ 2 (conv k g) ∧
      (∀ x, Δ (conv k g) x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * conv k g x = -F x) ∧
      Outgoing k (fun x => (conv k g x).re) (fun x => (conv k g x).im) := by
  refine ⟨by simpa using contDiff_conv_succ k 1 (by simpa using hg) hgs, fun x => ?_,
    outgoing_conv finE3 k hg hgs⟩
  have h1 := helm_conv_C1 k hg hgs x
  have h2 := hfix x
  have e : ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) = (k : ℂ) ^ 2 + pot n k x := by
    simp only [pot]; push_cast; ring
  rw [e]
  linear_combination h1 - h2

/-- **Existence of the outgoing solution**: `u = Φ_k * g`, `g = F + V u` -/
theorem exists_outgoing (hμ : 0 < μ) (h : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k) {F : E3 → ℂ}
    (hF : ContDiff ℝ 1 F) {R : ℝ} (hrR : r₀ ≤ R) (hF0 : ∀ x, R ≤ ‖x‖ → F x = 0) :
    ∃ g : E3 → ℂ, ContDiff ℝ 1 g ∧ (∀ x, R ≤ ‖x‖ → g x = 0) ∧
      ∀ x, g x = F x + pot n k x * conv k g x := by
  haveI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  set ν : Measure E3 := volume.restrict (ball (0 : E3) R) with hν
  set T := Vop ν (kV_meas h k) (kV_fin h k R) with hT
  have hTc : IsCompactOperator T := Vop_compact_sep _ _ _
  have hTa : ∀ f : Lp ℂ 2 ν, (T f : E3 → ℂ) =ᵐ[ν]
      fun x => pot n k x * conv k ((ball (0 : E3) R).indicator f) x := fun f => by
    refine (Vop_apply_ae ν (kV_meas h k) (kV_fin h k R) f).trans (Eventually.of_forall fun x => ?_)
    simp only [Vfun, kV, conv]
    rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ ball (0 : E3) R
    · simp only [indicator_of_mem hz]; ring
    · simp only [indicator_of_notMem hz]; ring
  have hinj : ∀ v, T v = v → v = 0 := fun v hv => by
    have hve : ∀ᵐ x ∂ν, v x = (0 : E3 → ℂ) x +
        pot n k x * conv k ((ball (0 : E3) R).indicator v) x := by
      have := hTa v
      rw [hv] at this
      filter_upwards [this] with x hx
      rw [Pi.zero_apply, zero_add]; exact hx
    obtain ⟨g, hg, hg0, hfix, hvg⟩ := bootstrap k R hrR (F := 0) contDiff_const (fun _ _ => rfl) h
      (Lp.memLp v) hve
    obtain ⟨s1, s2, s3⟩ := sol_of_fix h k hg (hcs_of_zero hg0) hfix
    have hz := outgoing_zero hμ h hk s1 (fun x => by simpa using s2 x) s3
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hvg] with x hx
    rw [hx, hfix x, hz x]; simp
  obtain ⟨S, hS⟩ := isUnit_one_sub_of_injective hTc hinj
  have hFL : MemLp F 2 ν :=
    (hF.continuous.memLp_of_hasCompactSupport (hcs_of_zero hF0)).restrict _
  set v : Lp ℂ 2 ν := (S⁻¹ : (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)ˣ).1 (hFL.toLp F) with hv
  have hv1 : v - T v = hFL.toLp F := by
    have h1 : (S.1 * (S⁻¹).1) (hFL.toLp F) = hFL.toLp F := by rw [Units.mul_inv]; rfl
    rw [hS] at h1
    simpa [hv] using h1
  have hve : ∀ᵐ x ∂ν, v x = F x + pot n k x * conv k ((ball (0 : E3) R).indicator v) x := by
    have h2 : v = hFL.toLp F + T v := by rw [← hv1]; abel
    have h3 : (v : E3 → ℂ) =ᵐ[ν] ((hFL.toLp F + T v : Lp ℂ 2 ν) : E3 → ℂ) := by rw [← h2]
    filter_upwards [h3, Lp.coeFn_add (hFL.toLp F) (T v), hFL.coeFn_toLp, hTa v] with x a1 a2 a3 a4
    rw [a1, a2, Pi.add_apply, a3, a4]
  obtain ⟨g, hg, hg0, hfix, -⟩ := bootstrap k R hrR hF hF0 h (Lp.memLp v) hve
  exact ⟨g, hg, hg0, hfix⟩

end Exist

/-! ## The scattering Green function -/

section Green

variable {r₀ μ : ℝ} {n : E3 → ℝ}

lemma source_contDiff (h : Med r₀ μ n) (k : ℝ) {y : E3} (hy : r₀ < ‖y‖) :
    ContDiff ℝ 1 fun x => pot n k x * Phi k (x - y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hxy : x = y
  · subst hxy
    have : (fun z => pot n k z * Phi k (z - x)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      rw [h.pot_zero k (le_of_lt hz), zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · refine (h.pot_contDiff k).contDiffAt.mul ?_
    have h1 := (Phi_contDiffAt k (sub_ne_zero.2 hxy)).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    exact ContDiffAt.comp (g := Phi k) (f := fun x => x - y) x h1
      (contDiffAt_id.sub contDiffAt_const)

/-- The density `g_y = V(Φ_k(·−y) + G^s(·,y))` of the scattering Green function -/
theorem exists_density (hμ : 0 < μ) (h : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k) {y : E3}
    (hy : r₀ < ‖y‖) : ∃ g : E3 → ℂ, ContDiff ℝ 1 g ∧ (∀ x, r₀ ≤ ‖x‖ → g x = 0) ∧
      ∀ x, g x = pot n k x * Phi k (x - y) + pot n k x * conv k g x :=
  exists_outgoing hμ h hk (source_contDiff h k hy) le_rfl fun x hx => by
    rw [h.pot_zero k hx, zero_mul]

lemma source_eq (n : E3 → ℝ) (k : ℝ) (x y : E3) :
    -((k ^ 2 * (n x ^ 2 - 1) : ℝ) : ℂ) * Phi k (x - y) = -(pot n k x * Phi k (x - y)) := by
  simp only [pot]; ring

/-- **The scattering Green function exists** -/
theorem exists_scatGreen (hμ : 0 < μ) (h : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k) :
    ∃ Gs, IsScatGreen r₀ n k Gs := by
  classical
  choose g hg hg0 hfix using fun (y : {y : E3 // r₀ < ‖y‖}) => exists_density hμ h hk y.2
  refine ⟨fun x y => if hy : r₀ < ‖y‖ then conv k (g ⟨y, hy⟩) x else 0, fun y hy => ?_⟩
  simp only [hy, dif_pos]
  obtain ⟨s1, s2, s3⟩ := sol_of_fix h k (hg ⟨y, hy⟩) (hcs_of_zero (hg0 ⟨y, hy⟩)) (hfix ⟨y, hy⟩)
  exact ⟨s1, fun x => by rw [source_eq]; exact s2 x, s3⟩

/-- Every scattering Green function is a volume potential -/
theorem scatGreen_eq_conv (hμ : 0 < μ) (h : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k)
    {Gs : E3 → E3 → ℂ} (hG : IsScatGreen r₀ n k Gs) {y : E3} (hy : r₀ < ‖y‖) :
    ∃ g : E3 → ℂ, ContDiff ℝ 1 g ∧ (∀ x, r₀ ≤ ‖x‖ → g x = 0) ∧
      (∀ x, g x = pot n k x * (Phi k (x - y) + Gs x y)) ∧ ∀ x, Gs x y = conv k g x := by
  obtain ⟨g, hg, hg0, hfix⟩ := exists_density hμ h hk hy
  obtain ⟨s1, s2, s3⟩ := sol_of_fix h k hg (hcs_of_zero hg0) hfix
  obtain ⟨t1, t2, t3⟩ := hG y hy
  have e := outgoing_unique hμ h hk t1 s1 (fun x => by rw [← source_eq]; exact t2 x) s2 t3 s3
  have e' : ∀ x, Gs x y = conv k g x := fun x => congrFun e x
  exact ⟨g, hg, hg0, fun x => by rw [e', hfix x]; ring, e'⟩

/-- **The scattering Green function is unique** -/
theorem scatGreen_unique (hμ : 0 < μ) (h : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k)
    {G G' : E3 → E3 → ℂ} (hG : IsScatGreen r₀ n k G) (hG' : IsScatGreen r₀ n k G') (x : E3)
    {y : E3} (hy : r₀ < ‖y‖) : G x y = G' x y := by
  obtain ⟨t1, t2, t3⟩ := hG y hy
  obtain ⟨s1, s2, s3⟩ := hG' y hy
  exact congrFun (outgoing_unique hμ h hk t1 s1 (fun x => by rw [← source_eq]; exact t2 x)
    (fun x => by rw [← source_eq]; exact s2 x) t3 s3) x

/-- **Reciprocity**: `G^s(x,y) = G^s(y,x)` -/
theorem scatGreen_symm (hμ : 0 < μ) (h : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k)
    {Gs : E3 → E3 → ℂ} (hG : IsScatGreen r₀ n k Gs) {x y : E3} (hx : r₀ < ‖x‖) (hy : r₀ < ‖y‖) :
    Gs x y = Gs y x := by
  obtain ⟨g, hg, hg0, hg1, hg2⟩ := scatGreen_eq_conv hμ h hk hG hy
  obtain ⟨f, hf, hf0, hf1, hf2⟩ := scatGreen_eq_conv hμ h hk hG hx
  have hgs := hcs_of_zero hg0
  have hfs := hcs_of_zero hf0
  have hs := conv_symm k hf.continuous hfs hg.continuous hgs
  have cg := (contDiff_one_conv k hg.continuous hgs).continuous
  have cf := (contDiff_one_conv k hf.continuous hfs).continuous
  have i1 := integrable_conv_integrand' finE3 k hg.continuous hgs x
  have i2 : Integrable fun z => conv k f z * g z :=
    (cf.mul hg.continuous).integrable_of_hasCompactSupport hgs.mul_left
  have i3 := integrable_conv_integrand' finE3 k hf.continuous hfs y
  have i4 : Integrable fun z => f z * conv k g z :=
    (hf.continuous.mul cg).integrable_of_hasCompactSupport hfs.mul_right
  have a1 : (∫ z, Phi k (z - x) * g z) + ∫ z, conv k f z * g z =
      (∫ z, Phi k (z - y) * f z) + ∫ z, f z * conv k g z := by
    rw [← integral_add i1 i2, ← integral_add i3 i4]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show Phi k (z - x) * g z + conv k f z * g z = Phi k (z - y) * f z + f z * conv k g z
    rw [← hf2, ← hg2, hg1 z, hf1 z]; ring
  rw [hs] at a1
  rw [hg2 x, hf2 y]
  exact add_right_cancel a1

end Green

end PaperVerify.IM3

#print axioms PaperVerify.IM3.exists_scatGreen
#print axioms PaperVerify.IM3.scatGreen_unique
#print axioms PaperVerify.IM3.scatGreen_symm
#print axioms PaperVerify.IM3.helm_conv_C1
