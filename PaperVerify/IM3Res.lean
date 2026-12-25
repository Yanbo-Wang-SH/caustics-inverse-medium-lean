import PaperVerify.IM3Green
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# lem:res (Lemma 3.1, resolvent estimate) for `L²` sources

Let `F ∈ L²(ℝ³)` with support in `B̄₂`. `IsRes n k F u`: `u` is continuous and `u = Φ_k * (F + k²(n²−1)u)`
(Lippmann–Schwinger equation); this is `u = R(k)F`.

* `isRes_of_outgoing`: for `F ∈ C¹_c` a `C²` outgoing solution satisfies `IsRes` (agreement with the classical
  definition);
* `isRes_unique`: uniqueness;
* **`lem_res`**: existence and uniqueness, the weak gradient `Du` is in `L²(B₂)`, and
  `‖∇u‖_{L²(B₂)} + k‖u‖_{L²(B₂)} ≤ C_R‖F‖_{L²}`, where `C_R` depends only on `μ` and an upper bound of `n²`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Complex Function Laplacian
open PaperVerify.PDE
open scoped ContDiff ENNReal

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- `u = R(k)F` -/
def IsRes (n : E3 → ℝ) (k : ℝ) (F u : E3 → ℂ) : Prop :=
  Continuous u ∧ ∀ x, u x = conv k (fun y => F y + pot n k y * u y) x

/-- `Du` is the weak gradient of `u` on the open set `U`, and `Du ∈ L²(U)` -/
def IsWeakGrad (U : Set E3) (u : E3 → ℂ) (Du : E3 → E3 →L[ℝ] ℂ) : Prop :=
  MemLp Du 2 (volume.restrict U) ∧ ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ U → ∀ v : E3,
      ∫ x, u x * (fderiv ℝ φ x v : ℂ) = -∫ x in U, (φ x : ℂ) * Du x v

/-! ## `L²` tools -/

lemma toReal_eLpNorm_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {F : Type*}
    [NormedAddCommGroup F] {f : α → F} (hf : MemLp f 2 ν) :
    (eLpNorm f 2 ν).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) ∂ν := integral_nonneg fun x => by positivity
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

lemma cauchy_transfer {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {a : ℕ → X}
    {b : ℕ → Y} {K : ℝ} (hK : 0 ≤ K) (h : ∀ i j, dist (b i) (b j) ≤ K * dist (a i) (a j))
    (ha : CauchySeq a) : CauchySeq b := by
  rw [Metric.cauchySeq_iff] at ha ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε / (K + 1)) (by positivity)
  refine ⟨N, fun i hi j hj => (h i j).trans_lt ?_⟩
  have h1 := hN i hi j hj
  rw [lt_div_iff₀ (by positivity)] at h1
  nlinarith [dist_nonneg (x := a i) (y := a j)]

lemma memLp_pot_mul {r₀ μ : ℝ} {n : E3 → ℝ} (h : Med r₀ μ n) (k : ℝ) {u : E3 → ℂ}
    (hu : Continuous u) : MemLp (fun y => pot n k y * u y) 2 volume :=
  ((h.pot_contDiff k).continuous.mul hu).memLp_of_hasCompactSupport
    (hcs_of_zero (ρ := r₀) fun x hx => by
      show pot n k x * u x = 0
      rw [h.pot_zero k hx, zero_mul])

/-! ## Agreement with classical solutions, and uniqueness -/

section

variable {r₀ μ : ℝ} {n : E3 → ℝ}

theorem isRes_unique (hμ : 0 < μ) (h : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k) {F u v : E3 → ℂ} {ρ : ℝ}
    (hF : MemLp F 2) (hF0 : ∀ x, ρ ≤ ‖x‖ → F x = 0) (hu : IsRes n k F u) (hv : IsRes n k F v) :
    u = v := by
  set d : E3 → ℂ := fun x => u x - v x with hd
  have hdc : Continuous d := hu.1.sub hv.1
  set g : E3 → ℂ := fun x => pot n k x * d x with hg
  have hg0 : ∀ x, r₀ ≤ ‖x‖ → g x = 0 := fun x hx => by simp [hg, h.pot_zero k hx]
  have hgc : Continuous g := (h.pot_contDiff k).continuous.mul hdc
  have hz : ∀ (w : E3 → ℂ) x, max ρ r₀ ≤ ‖x‖ → F x + pot n k x * w x = 0 := fun w x hx => by
    rw [hF0 x ((le_max_left _ _).trans hx), h.pot_zero k ((le_max_right _ _).trans hx)]; simp
  have hdg : d = conv k g := by
    funext x
    have h1 := conv_sub_L2 k (hF.add (memLp_pot_mul h k hu.1)) (hF.add (memLp_pot_mul h k hv.1))
      (hz u) (hz v) x
    simp only [Pi.add_apply] at h1
    have h2 : (fun y => F y + pot n k y * u y - (F y + pot n k y * v y)) = g := by
      funext y; simp only [hg, hd]; ring
    have h3 : (fun y => (F + fun y => pot n k y * u y) y - (F + fun y => pot n k y * v y) y) = g := by
      funext y; simp only [hg, hd, Pi.add_apply]; ring
    show u x - v x = _
    rw [hu.2 x, hv.2 x, ← h3]
    exact h1.symm
  have hgs := hcs_of_zero hg0
  have hC1 : ContDiff ℝ 1 d := hdg ▸ contDiff_one_conv k hgc hgs
  have hg1 : ContDiff ℝ 1 g := (h.pot_contDiff k).mul hC1
  obtain ⟨s1, s2, s3⟩ := sol_of_fix h k (F := 0) hg1 hgs (fun x => by
    rw [← hdg, Pi.zero_apply, zero_add])
  funext x
  have := outgoing_zero hμ h hk s1 (fun x => by simpa using s2 x) s3 x
  rw [← hdg] at this
  exact sub_eq_zero.1 this

/-- For `F ∈ C¹_c` the solution given by a density satisfies `IsRes` -/
lemma isRes_of_fix {k : ℝ} {F g : E3 → ℂ} (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g)
    (hfix : ∀ x, g x = F x + pot n k x * conv k g x) : IsRes n k F (conv k g) := by
  refine ⟨(contDiff_one_conv k hg.continuous hgs).continuous, fun x => ?_⟩
  have : (fun y => F y + pot n k y * conv k g y) = g := funext fun y => (hfix y).symm
  rw [this]

theorem isRes_of_outgoing (hμ : 0 < μ) (h : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k) {F u : E3 → ℂ}
    {R : ℝ} (hF : ContDiff ℝ 1 F) (hF0 : ∀ x, R ≤ ‖x‖ → F x = 0) (hu : ContDiff ℝ 2 u)
    (heq : ∀ x, Δ u x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * u x = -F x)
    (hout : Outgoing k (fun x => (u x).re) (fun x => (u x).im)) : IsRes n k F u := by
  obtain ⟨g, hg, hg0, hfix⟩ := exists_outgoing hμ h hk hF (le_max_right R r₀)
    (fun x hx => hF0 x ((le_max_left _ _).trans hx))
  obtain ⟨s1, s2, s3⟩ := sol_of_fix h k hg (hcs_of_zero hg0) hfix
  rw [outgoing_unique hμ h hk hu s1 heq s2 hout s3]
  exact isRes_of_fix hg (hcs_of_zero hg0) hfix

end

/-! ## Estimates for classical solutions -/

lemma sq_re_im (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  rw [← Complex.sq_norm_sub_sq_re]; ring

/-- Energy estimate for classical solutions on `B₃`, with a constant depending only on `μ, N_max` -/
lemma classical_bound {μ Nmax : ℝ} (hμ : 0 < μ) (hN : 0 < Nmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r₀ : ℝ) (n : E3 → ℝ), r₀ < 1 → Med r₀ μ n → (∀ x, n x ^ 2 ≤ Nmax) →
      ∀ k : ℝ, 1 ≤ k → ∀ F u : E3 → ℂ, ContDiff ℝ 1 F → (∀ x, 3 ≤ ‖x‖ → F x = 0) →
      ContDiff ℝ 2 u → (∀ x, Δ u x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * u x = -F x) →
      Outgoing k (fun x => (u x).re) (fun x => (u x).im) →
      (∫ x in ball (0 : E3) 3, ‖fderiv ℝ u x‖ ^ 2) + k ^ 2 * ∫ x in ball (0 : E3) 3, ‖u x‖ ^ 2 ≤
        C * ∫ x, ‖F x‖ ^ 2 := by
  obtain ⟨R, C, hR, hC, H⟩ := resolvent_estimate finE3 (volume : Measure E3) hμ hN
    (by norm_num : (0:ℝ) < 3)
  refine ⟨C, hC, fun r₀ n hr h hNm k hk F u hF hF0 hu heq hout => ?_⟩
  have ha : ContDiff ℝ 2 fun x => (u x).re := reCLM.contDiff.comp hu
  have hb : ContDiff ℝ 2 fun x => (u x).im := imCLM.contDiff.comp hu
  have H1 := H k hk (fun x => n x ^ 2) (fun x => (u x).re) (fun x => (u x).im)
    (fun x => (F x).re) (fun x => (F x).im) (h.smooth.pow 2)
    (fun x hx => by simp [h.one x (by linarith)]) hNm (fun x => h.nt x) ha hb
    (continuous_re.comp hF.continuous) (continuous_im.comp hF.continuous)
    (fun x => by
      have := congrArg Complex.re (heq x)
      rw [laplacian_re hu]; simpa [-ofReal_mul, -ofReal_pow, re_ofReal_mul] using this)
    (fun x => by
      have := congrArg Complex.im (heq x)
      rw [laplacian_im hu]; simpa [-ofReal_mul, -ofReal_pow, im_ofReal_mul] using this)
    (fun x hx => by simp [hF0 x hx.le]) hout
  have io : ∀ {f : E3 → ℝ}, Continuous f → ∀ r : ℝ, IntegrableOn f (ball (0 : E3) r) := fun hf r =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hsub : ball (0 : E3) 3 ⊆ ball 0 R := ball_subset_ball hR.le
  have cg : Continuous fun x => gradSq (fun x => (u x).re) x + gradSq (fun x => (u x).im) x :=
    (contDiff_gradSq ha).continuous.add (contDiff_gradSq hb).continuous
  have cd : Continuous fun x => ‖fderiv ℝ u x‖ ^ 2 :=
    ((hu.continuous_fderiv (by norm_num)).norm).pow 2
  have g0 : ∀ x, 0 ≤ gradSq (fun x => (u x).re) x + gradSq (fun x => (u x).im) x := fun x =>
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have b1 : ∫ x in ball (0 : E3) 3, ‖fderiv ℝ u x‖ ^ 2 ≤
      ∫ x in ball (0 : E3) R, (gradSq (fun x => (u x).re) x + gradSq (fun x => (u x).im) x) :=
    (setIntegral_mono (io cd 3) (io cg 3) fun x =>
      norm_fderiv_sq_le (hu.differentiable (by norm_num) x)).trans
      (setIntegral_mono_set (io cg R) (Eventually.of_forall g0) (Eventually.of_forall hsub))
  have b2 : ∫ x in ball (0 : E3) 3, ‖u x‖ ^ 2 ≤
      ∫ x in ball (0 : E3) R, ((u x).re ^ 2 + (u x).im ^ 2) := by
    simp_rw [sq_re_im]
    exact setIntegral_mono_set (io (hu.continuous.norm.pow 2) R)
      (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall hsub)
  have hFs : HasCompactSupport F := hcs_of_zero hF0
  have b3 : ∫ x in ball (0 : E3) R, ((F x).re ^ 2 + (F x).im ^ 2) ≤ ∫ x, ‖F x‖ ^ 2 := by
    simp_rw [sq_re_im]
    exact setIntegral_le_integral
      ((memLp_two_iff_integrable_sq_norm hF.continuous.aestronglyMeasurable).1
        (hF.continuous.memLp_of_hasCompactSupport hFs)) (Eventually.of_forall fun x => sq_nonneg _)
  calc _ ≤ _ := add_le_add b1 (mul_le_mul_of_nonneg_left b2 (sq_nonneg k))
    _ ≤ _ := H1
    _ ≤ _ := mul_le_mul_of_nonneg_left b3 hC

/-! ## Approximation -/

lemma dist_toLp_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {F : Type*}
    [NormedAddCommGroup F] {f g : α → F} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂ν := by
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, toReal_eLpNorm_sq (hf.sub hg)]
  rfl

lemma memLp_ball {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F] {f : E3 → F}
    (hf : Continuous f) (r : ℝ) : MemLp f 2 (volume.restrict (ball (0 : E3) r)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) r).exists_bound_of_continuousOn hf.continuousOn
  haveI : IsFiniteMeasure ((volume : Measure E3).restrict (ball (0 : E3) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact hC x (ball_subset_closedBall hx)

lemma exists_approx {F : E3 → ℂ} (hF : MemLp F 2 volume) (hF0 : ∀ x, 2 < ‖x‖ → F x = 0) {ε : ℝ}
    (hε : 0 < ε) : ∃ G : E3 → ℂ, ContDiff ℝ 1 G ∧ (∀ x, 3 ≤ ‖x‖ → G x = 0) ∧
      ∫ x, ‖F x - G x‖ ^ 2 ≤ ε ^ 2 := by
  obtain ⟨g, hgs, hgc, hgε⟩ := hF.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hε
  let b : ContDiffBump (0 : E3) := ⟨2, 3, by norm_num, by norm_num⟩
  have hb1 : ∀ x : E3, ‖x‖ ≤ 2 → b x = 1 := fun x hx =>
    b.one_of_mem_closedBall (by simpa using hx)
  have hb0 : ∀ x : E3, 3 ≤ ‖x‖ → b x = 0 := fun x hx =>
    b.zero_of_le_dist (by simpa using hx)
  have hg1 : ContDiff ℝ 1 g := by exact_mod_cast contDiff_infty.1 hgc 1
  have hgL : MemLp g 2 volume := hg1.continuous.memLp_of_hasCompactSupport hgs
  refine ⟨fun x => (b x : ℂ) * g x, (ofRealCLM.contDiff.comp b.contDiff).mul hg1,
    fun x hx => by simp [hb0 x hx], ?_⟩
  have hi : Integrable fun x => ‖F x - g x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (hF.sub hgL).aestronglyMeasurable).1 (hF.sub hgL)
  have h1 : ∫ x, ‖F x - (b x : ℂ) * g x‖ ^ 2 ≤ ∫ x, ‖F x - g x‖ ^ 2 := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _) hi
      (Eventually.of_forall fun x => ?_)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rcases le_or_gt ‖x‖ 2 with hx | hx
    · rw [hb1 x hx]; simp
    · rw [hF0 x hx, zero_sub, zero_sub, norm_neg, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_nonneg b.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
  refine h1.trans ?_
  have h2 := toReal_eLpNorm_sq (hF.sub hgL)
  have h3 : (eLpNorm (F - g) 2 volume).toReal ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hgε
  calc ∫ x, ‖F x - g x‖ ^ 2 = (eLpNorm (F - g) 2 volume).toReal ^ 2 := h2.symm
    _ ≤ ε ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h3 2

/-- Estimate for the difference of two classical solutions -/
lemma diff_bound {r₀ μ Nmax C : ℝ} {n : E3 → ℝ} (hr : r₀ < 1) (h : Med r₀ μ n) {k : ℝ}
    (hk : 1 ≤ k) (hC : 0 ≤ C)
    (H : ∀ F u : E3 → ℂ, ContDiff ℝ 1 F → (∀ x, 3 ≤ ‖x‖ → F x = 0) →
      ContDiff ℝ 2 u → (∀ x, Δ u x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * u x = -F x) →
      Outgoing k (fun x => (u x).re) (fun x => (u x).im) →
      (∫ x in ball (0 : E3) 3, ‖fderiv ℝ u x‖ ^ 2) + k ^ 2 * ∫ x in ball (0 : E3) 3, ‖u x‖ ^ 2 ≤
        C * ∫ x, ‖F x‖ ^ 2) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ G₁ G₂ g₁ g₂ : E3 → ℂ, ContDiff ℝ 1 G₁ → ContDiff ℝ 1 G₂ →
      (∀ x, 3 ≤ ‖x‖ → G₁ x = 0) → (∀ x, 3 ≤ ‖x‖ → G₂ x = 0) →
      ContDiff ℝ 1 g₁ → ContDiff ℝ 1 g₂ →
      (∀ x, 3 ≤ ‖x‖ → g₁ x = 0) → (∀ x, 3 ≤ ‖x‖ → g₂ x = 0) →
      (∀ x, g₁ x = G₁ x + pot n k x * conv k g₁ x) →
      (∀ x, g₂ x = G₂ x + pot n k x * conv k g₂ x) →
      (∫ x in ball (0 : E3) 3, ‖fderiv ℝ (conv k g₁) x - fderiv ℝ (conv k g₂) x‖ ^ 2) +
          k ^ 2 * ∫ x in ball (0 : E3) 3, ‖conv k g₁ x - conv k g₂ x‖ ^ 2 ≤
        C * ∫ x, ‖G₁ x - G₂ x‖ ^ 2 ∧
      ∀ x, ‖conv k g₁ x - conv k g₂ x‖ ^ 2 ≤ S * ∫ x, ‖G₁ x - G₂ x‖ ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := pot_bdd h k
  refine ⟨Jc 3 * (2 + 2 * B ^ 2 * C), mul_nonneg (Jc_nonneg _) (by positivity), ?_⟩
  intro G₁ G₂ g₁ g₂ hG₁ hG₂ z₁ z₂ hg₁ hg₂ y₁ y₂ f₁ f₂
  have s₁ := hcs_of_zero y₁
  have s₂ := hcs_of_zero y₂
  have c₁ : ContDiff ℝ 1 (conv k g₁) := contDiff_one_conv k hg₁.continuous s₁
  have c₂ : ContDiff ℝ 1 (conv k g₂) := contDiff_one_conv k hg₂.continuous s₂
  set G : E3 → ℂ := fun x => G₁ x - G₂ x with hGd
  set g : E3 → ℂ := fun x => g₁ x - g₂ x with hgd
  have hG : ContDiff ℝ 1 G := hG₁.sub hG₂
  have hg : ContDiff ℝ 1 g := hg₁.sub hg₂
  have hG0 : ∀ x, 3 ≤ ‖x‖ → G x = 0 := fun x hx => by simp [hGd, z₁ x hx, z₂ x hx]
  have hg0 : ∀ x, 3 ≤ ‖x‖ → g x = 0 := fun x hx => by simp [hgd, y₁ x hx, y₂ x hx]
  have hgL : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport (hcs_of_zero hg0)
  have hGL : MemLp G 2 volume := hG.continuous.memLp_of_hasCompactSupport (hcs_of_zero hG0)
  have hconv : ∀ x, conv k g x = conv k g₁ x - conv k g₂ x := fun x =>
    conv_sub_L2 k (hg₁.continuous.memLp_of_hasCompactSupport s₁)
      (hg₂.continuous.memLp_of_hasCompactSupport s₂) y₁ y₂ x
  have hfix : ∀ x, g x = G x + pot n k x * conv k g x := fun x => by
    rw [hconv]; simp only [hgd, hGd]; rw [f₁ x, f₂ x]; ring
  obtain ⟨t1, t2, t3⟩ := sol_of_fix h k hg (hcs_of_zero hg0) hfix
  have hE := H G (conv k g) hG hG0 t1 t2 t3
  have hfd : ∀ x, fderiv ℝ (conv k g) x = fderiv ℝ (conv k g₁) x - fderiv ℝ (conv k g₂) x :=
    fun x => by
      rw [show conv k g = fun x => conv k g₁ x - conv k g₂ x from funext hconv]
      exact fderiv_fun_sub (c₁.differentiable (by norm_num) x) (c₂.differentiable (by norm_num) x)
  simp_rw [hfd] at hE
  have hE' := hE
  simp_rw [hconv] at hE'
  refine ⟨hE', fun x => ?_⟩
  rw [← hconv]
  have h1 := norm_conv_sq_le k hgL hg0 x
  have iG : Integrable fun x => ‖G x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hGL.aestronglyMeasurable).1 hGL
  have hcc : Continuous fun x => ‖conv k g x‖ ^ 2 := (t1.continuous.norm).pow 2
  have ic : IntegrableOn (fun x => ‖conv k g x‖ ^ 2) (ball (0 : E3) 3) :=
    (hcc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have h2 : ∫ x, ‖g x‖ ^ 2 ≤ 2 * (∫ x, ‖G x‖ ^ 2) +
      2 * B ^ 2 * ∫ x in ball (0 : E3) 3, ‖conv k g x‖ ^ 2 := by
    rw [← integral_indicator measurableSet_ball, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iG.const_mul 2) ((ic.integrable_indicator measurableSet_ball).const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
      ((iG.const_mul 2).add ((ic.integrable_indicator measurableSet_ball).const_mul _))
      (Eventually.of_forall fun y => ?_)
    show ‖g y‖ ^ 2 ≤ 2 * ‖G y‖ ^ 2 +
      2 * B ^ 2 * (ball (0 : E3) 3).indicator (fun x => ‖conv k g x‖ ^ 2) y
    by_cases hy : y ∈ ball (0 : E3) 3
    · rw [indicator_of_mem hy, hfix y]
      have a1 : ‖G y + pot n k y * conv k g y‖ ≤ ‖G y‖ + B * ‖conv k g y‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul]; gcongr; exact hB y)
      have a2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
      nlinarith [sq_nonneg (‖G y‖ - B * ‖conv k g y‖)]
    · rw [indicator_of_notMem hy, hg0 y (by simpa using hy)]
      simp
  have hP : 0 ≤ ∫ x in ball (0 : E3) 3, ‖fderiv ℝ (conv k g₁) x - fderiv ℝ (conv k g₂) x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have hQ : 0 ≤ ∫ x in ball (0 : E3) 3, ‖conv k g x‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have h3 : ∫ x in ball (0 : E3) 3, ‖conv k g x‖ ^ 2 ≤ C * ∫ x, ‖G x‖ ^ 2 := by
    have : 1 * ∫ x in ball (0 : E3) 3, ‖conv k g x‖ ^ 2 ≤
        k ^ 2 * ∫ x in ball (0 : E3) 3, ‖conv k g x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) hQ
    linarith
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h2.trans ?_) (Jc_nonneg _)
  have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * B ^ 2)
  linarith

/-! ## The main theorem -/

lemma dist_le_of_sq {a b K : ℝ} (hK : 0 ≤ K) (hb : 0 ≤ b) (h : a ^ 2 ≤ K * b ^ 2) :
    a ≤ Real.sqrt K * b := by
  have h1 : a ^ 2 ≤ (Real.sqrt K * b) ^ 2 := by rw [mul_pow, Real.sq_sqrt hK]; exact h
  exact (abs_le_of_sq_le_sq' h1 (by positivity)).2

set_option maxHeartbeats 1600000 in
/-- **lem:res, in squared form** -/
theorem lem_res_sq {μ Nmax : ℝ} (hμ : 0 < μ) (hN : 0 < Nmax) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r₀ : ℝ) (n : E3 → ℝ), r₀ < 1 → Med r₀ μ n → (∀ x, n x ^ 2 ≤ Nmax) →
      ∀ k : ℝ, 1 ≤ k → ∀ F : E3 → ℂ, MemLp F 2 volume → (∀ x, 2 < ‖x‖ → F x = 0) →
      ∃ (u : E3 → ℂ) (Du : E3 → E3 →L[ℝ] ℂ), IsRes n k F u ∧ (∀ v, IsRes n k F v → v = u) ∧
        IsWeakGrad (ball 0 2) u Du ∧
        (∫ x in ball (0 : E3) 2, ‖Du x‖ ^ 2) + k ^ 2 * ∫ x in ball (0 : E3) 2, ‖u x‖ ^ 2 ≤
          C * ∫ x, ‖F x‖ ^ 2 := by
  obtain ⟨C, hC, H⟩ := classical_bound hμ hN
  refine ⟨C, hC, fun r₀ n hr h hNm k hk F hF hF0 => ?_⟩
  obtain ⟨S, hS0, hS⟩ := diff_bound (Nmax := Nmax) hr h hk hC (H r₀ n hr h hNm k hk)
  have hF3 : ∀ x, 3 ≤ ‖x‖ → F x = 0 := fun x hx => hF0 x (by linarith)
  have hεp : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  choose G hG1 hG0 hGε using fun j : ℕ => exists_approx hF hF0 (hεp j)
  choose g hg1 hg0 hfix using fun j => exists_outgoing hμ h hk (hG1 j)
    (by linarith : r₀ ≤ 3) (hG0 j)
  have hgs : ∀ j, HasCompactSupport (g j) := fun j => hcs_of_zero (hg0 j)
  set u : ℕ → E3 → ℂ := fun j => conv k (g j) with hu
  have huc : ∀ j, ContDiff ℝ 1 (u j) := fun j => contDiff_one_conv k (hg1 j).continuous (hgs j)
  have hGL : ∀ j, MemLp (G j) 2 volume := fun j =>
    (hG1 j).continuous.memLp_of_hasCompactSupport (hcs_of_zero (hG0 j))
  set a : ℕ → Lp ℂ 2 (volume : Measure E3) := fun j => (hGL j).toLp (G j) with ha
  set a' : Lp ℂ 2 (volume : Measure E3) := hF.toLp F with ha'
  have hda : ∀ i j, dist (a i) (a j) ^ 2 = ∫ x, ‖G i x - G j x‖ ^ 2 := fun i j =>
    dist_toLp_sq (hGL i) (hGL j)
  have hal : Tendsto a atTop (𝓝 a') := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [dist_comm]
    have h1 : dist a' (a j) ^ 2 ≤ (1 / ((j : ℝ) + 1)) ^ 2 := by
      rw [dist_toLp_sq hF (hGL j)]; exact hGε j
    exact (abs_le_of_sq_le_sq' h1 (hεp j).le).2
  have hac : CauchySeq a := hal.cauchySeq
  have hD0 : Tendsto (fun j => dist a' (a j)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := a') (f := (atTop : Filter ℕ))).dist hal
    rwa [dist_self] at this
  -- uniform convergence
  have hsup : ∀ i j x, dist (u i x) (u j x) ≤ Real.sqrt S * dist (a i) (a j) := fun i j x => by
    refine dist_le_of_sq hS0 dist_nonneg ?_
    rw [hda, dist_eq_norm]
    exact (hS _ _ _ _ (hG1 i) (hG1 j) (hG0 i) (hG0 j) (hg1 i) (hg1 j) (hg0 i) (hg0 j)
      (hfix i) (hfix j)).2 x
  have hlim : ∀ x, ∃ z, Tendsto (fun j => u j x) atTop (𝓝 z) := fun x =>
    cauchySeq_tendsto_of_complete
      (cauchy_transfer (Real.sqrt_nonneg S) (fun i j => hsup i j x) hac)
  choose U hU using hlim
  have hUs : ∀ j x, dist (U x) (u j x) ≤ Real.sqrt S * dist a' (a j) := fun j x =>
    le_of_tendsto_of_tendsto' ((hU x).dist tendsto_const_nhds)
      ((hal.dist tendsto_const_nhds).const_mul _) (fun i => hsup i j x)
  have hKd : Tendsto (fun j => Real.sqrt S * dist a' (a j)) atTop (𝓝 0) := by
    simpa using hD0.const_mul (Real.sqrt S)
  have hUc : Continuous U := by
    refine continuous_of_uniform_approx_of_continuous fun V hV => ?_
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
    obtain ⟨j, hj⟩ := ((tendsto_order.1 hKd).2 ε hε).exists
    exact ⟨u j, (huc j).continuous, fun x => hεV ((hUs j x).trans_lt hj)⟩
  -- the integral equation
  obtain ⟨B, hB0, hB⟩ := pot_bdd h k
  have hVU := memLp_pot_mul h k hUc
  have hgL : MemLp (fun y => F y + pot n k y * U y) 2 volume := hF.add hVU
  have hgL0 : ∀ x, 3 ≤ ‖x‖ → F x + pot n k x * U x = 0 := fun x hx => by
    rw [hF3 x hx, h.pot_zero k (by linarith)]; simp
  set W := volume.real (ball (0 : E3) 3) with hW
  have hW0 : 0 ≤ W := measureReal_nonneg
  have hres : IsRes n k F U := by
    refine ⟨hUc, fun x => ?_⟩
    refine tendsto_nhds_unique (hU x) ?_
    rw [tendsto_iff_dist_tendsto_zero]
    set K := Jc 3 * (2 + 2 * B ^ 2 * S * W) with hK
    have hK0 : 0 ≤ K := mul_nonneg (Jc_nonneg _) (by positivity)
    have hz : Tendsto (fun j => Real.sqrt K * dist a' (a j)) atTop (𝓝 0) := by
      simpa using hD0.const_mul (Real.sqrt K)
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hz
    refine dist_le_of_sq hK0 dist_nonneg ?_
    have hgj : MemLp (g j) 2 volume := (hg1 j).continuous.memLp_of_hasCompactSupport (hgs j)
    rw [dist_comm, dist_eq_norm]
    have e1 := conv_sub_L2 k hgL hgj hgL0 (hg0 j) x
    rw [← e1]
    have e2 := norm_conv_sq_le k (hgL.sub hgj) (ρ := 3) (fun y hy => by
      show F y + pot n k y * U y - g j y = 0
      rw [hgL0 y hy, hg0 j y hy, sub_zero]) x
    refine e2.trans ?_
    rw [hK, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Jc_nonneg _)
    have iF : Integrable fun x => ‖F x - G j x‖ ^ 2 :=
      (memLp_two_iff_integrable_sq_norm (hF.sub (hGL j)).aestronglyMeasurable).1 (hF.sub (hGL j))
    have ii : Integrable fun y : E3 => (ball (0 : E3) 3).indicator
        (fun _ => 2 * B ^ 2 * (Real.sqrt S * dist a' (a j)) ^ 2) y :=
      (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
    have e3 : ∫ y, ‖F y + pot n k y * U y - g j y‖ ^ 2 ≤
        ∫ y, (2 * ‖F y - G j y‖ ^ 2 + (ball (0 : E3) 3).indicator
          (fun _ => 2 * B ^ 2 * (Real.sqrt S * dist a' (a j)) ^ 2) y) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
        ((iF.const_mul 2).add ii) (Eventually.of_forall fun y => ?_)
      show ‖F y + pot n k y * U y - g j y‖ ^ 2 ≤ 2 * ‖F y - G j y‖ ^ 2 +
        (ball (0 : E3) 3).indicator (fun _ => 2 * B ^ 2 * (Real.sqrt S * dist a' (a j)) ^ 2) y
      by_cases hy : y ∈ ball (0 : E3) 3
      · rw [indicator_of_mem hy, hfix j y]
        have b1 : F y + pot n k y * U y - (G j y + pot n k y * conv k (g j) y) =
            (F y - G j y) + pot n k y * (U y - u j y) := by simp only [hu]; ring
        have b2 : ‖U y - u j y‖ ≤ Real.sqrt S * dist a' (a j) := by
          rw [← dist_eq_norm]; exact hUs j y
        have b3 : ‖(F y - G j y) + pot n k y * (U y - u j y)‖ ≤
            ‖F y - G j y‖ + B * (Real.sqrt S * dist a' (a j)) :=
          (norm_add_le _ _).trans (by
            rw [norm_mul]
            exact add_le_add le_rfl (mul_le_mul (hB y) b2 (norm_nonneg _) hB0))
        rw [b1]
        have b4 := pow_le_pow_left₀ (norm_nonneg _) b3 2
        nlinarith [sq_nonneg (‖F y - G j y‖ - B * (Real.sqrt S * dist a' (a j)))]
      · have hy3 : 3 ≤ ‖y‖ := by simpa using hy
        rw [indicator_of_notMem hy, hgL0 y hy3, hg0 j y hy3]
        have := sq_nonneg ‖F y - G j y‖
        simp
    refine e3.trans (le_of_eq ?_)
    rw [integral_add (iF.const_mul 2) ii, integral_const_mul, integral_indicator measurableSet_ball,
      setIntegral_const, ← dist_toLp_sq hF (hGL j), mul_pow, Real.sq_sqrt hS0, smul_eq_mul, ← hW]
    ring
  -- the gradient
  set ν : Measure E3 := volume.restrict (ball (0 : E3) 2) with hν
  have hdc : ∀ j, Continuous (fderiv ℝ (u j)) := fun j => (huc j).continuous_fderiv (by norm_num)
  have hDL : ∀ j, MemLp (fderiv ℝ (u j)) 2 ν := fun j => memLp_ball (hdc j) 2
  have hUL : ∀ j, MemLp (u j) 2 ν := fun j => memLp_ball (huc j).continuous 2
  have hU2 : MemLp U 2 ν := memLp_ball hUc 2
  have io : ∀ {f : E3 → ℝ}, Continuous f → IntegrableOn f (ball (0 : E3) 3) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hsub : ball (0 : E3) 2 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have hm : ∀ {f : E3 → ℝ}, Continuous f → (∀ x, 0 ≤ f x) →
      ∫ x in ball (0 : E3) 2, f x ≤ ∫ x in ball (0 : E3) 3, f x := fun hf h0 =>
    setIntegral_mono_set (io hf) (Eventually.of_forall h0) (Eventually.of_forall hsub)
  set D : ℕ → Lp (E3 →L[ℝ] ℂ) 2 ν := fun j => (hDL j).toLp _ with hD
  have hDd : ∀ i j, dist (D i) (D j) ≤ Real.sqrt C * dist (a i) (a j) := fun i j => by
    refine dist_le_of_sq hC dist_nonneg ?_
    rw [hda, dist_toLp_sq (hDL i) (hDL j)]
    have h1 := (hS _ _ _ _ (hG1 i) (hG1 j) (hG0 i) (hG0 j) (hg1 i) (hg1 j) (hg0 i) (hg0 j)
      (hfix i) (hfix j)).1
    have h2 : 0 ≤ k ^ 2 * ∫ x in ball (0 : E3) 3, ‖conv k (g i) x - conv k (g j) x‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
    have h3 := hm (((hdc i).sub (hdc j)).norm.pow 2) (fun x => sq_nonneg _)
    refine h3.trans ?_
    show ∫ x in ball (0 : E3) 3, ‖fderiv ℝ (conv k (g i)) x - fderiv ℝ (conv k (g j)) x‖ ^ 2 ≤ _
    linarith
  obtain ⟨D', hD'⟩ := cauchySeq_tendsto_of_complete (cauchy_transfer (Real.sqrt_nonneg C) hDd hac)
  have hDL' : MemLp D' 2 ν := Lp.memLp D'
  refine ⟨U, D', hres, fun v hv => isRes_unique hμ h hk hF hF3 hv hres, ⟨hDL', ?_⟩, ?_⟩
  · -- the weak gradient
    intro φ hφ hφs hφU v
    have hφ1 : ContDiff ℝ 1 φ := by exact_mod_cast contDiff_infty.1 hφ 1
    have cφ' : Continuous fun x => fderiv ℝ φ x v :=
      (hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have sφ' : HasCompactSupport fun x => fderiv ℝ φ x v :=
      (hφs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] ℝ => L v) (by simp)
    have cφc : Continuous fun x => (fderiv ℝ φ x v : ℂ) := continuous_ofReal.comp cφ'
    have sφc : HasCompactSupport fun x => (fderiv ℝ φ x v : ℂ) :=
      sφ'.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    have cφ : Continuous fun x => (φ x : ℂ) := continuous_ofReal.comp hφ1.continuous
    have sφ : HasCompactSupport fun x => (φ x : ℂ) :=
      hφs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    have hφ0 : ∀ x, x ∉ ball (0 : E3) 2 → (φ x : ℂ) = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hφU h')]; simp
    have ibp : ∀ j, ∫ x, u j x * (fderiv ℝ φ x v : ℂ) =
        -∫ x in ball (0 : E3) 2, (φ x : ℂ) * fderiv ℝ (u j) x v := fun j => by
      have hφc1 : ∀ x, fderiv ℝ (fun x => (φ x : ℂ)) x v = (fderiv ℝ φ x v : ℂ) := fun x => by
        have := (ofRealCLM.hasFDerivAt.comp x (hφ1.differentiable (by norm_num) x).hasFDerivAt).fderiv
        rw [show (fun x => (φ x : ℂ)) = ofRealCLM ∘ φ from rfl, this]; rfl
      have cd : Continuous fun x => fderiv ℝ (u j) x v := (hdc j).clm_apply continuous_const
      have hB : Integrable (fun x => u j x * fderiv ℝ (fun x => (φ x : ℂ)) x v) volume := by
        simp_rw [hφc1]
        exact ((huc j).continuous.mul cφc).integrable_of_hasCompactSupport sφc.mul_left
      have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ)
        (μ := (volume : Measure E3)) (f := u j) (g := fun x => (φ x : ℂ)) (v := v)
        ((cd.mul cφ).integrable_of_hasCompactSupport sφ.mul_left)
        hB
        (((huc j).continuous.mul cφ).integrable_of_hasCompactSupport sφ.mul_left)
        (fun x _ => (huc j).differentiable (by norm_num) x)
        (fun x _ => (ofRealCLM.differentiable.comp (hφ1.differentiable (by norm_num))) x)
      simp_rw [hφc1] at h1
      rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [hφ0 x hx, zero_mul])]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    -- the limit of the left-hand side
    have L1 : Tendsto (fun j => ∫ x, u j x * (fderiv ℝ φ x v : ℂ)) atTop
        (𝓝 (∫ x, U x * (fderiv ℝ φ x v : ℂ))) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hz : Tendsto (fun j => Real.sqrt S * dist a' (a j) * ∫ x, ‖(fderiv ℝ φ x v : ℂ)‖)
          atTop (𝓝 0) := by simpa using hKd.mul_const (∫ x, ‖(fderiv ℝ φ x v : ℂ)‖)
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hz
      have i1 : Integrable fun x => U x * (fderiv ℝ φ x v : ℂ) :=
        (hUc.mul cφc).integrable_of_hasCompactSupport sφc.mul_left
      have i2 : Integrable fun x => u j x * (fderiv ℝ φ x v : ℂ) :=
        ((huc j).continuous.mul cφc).integrable_of_hasCompactSupport sφc.mul_left
      rw [dist_comm, dist_eq_norm, ← integral_sub i1 i2, ← integral_const_mul]
      refine norm_integral_le_of_norm_le
        ((cφc.norm.integrable_of_hasCompactSupport sφc.norm).const_mul _)
        (Eventually.of_forall fun x => ?_)
      rw [← sub_mul, norm_mul, ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (hUs j x) (norm_nonneg _)
    -- the limit of the right-hand side
    have L2 : Tendsto (fun j => ∫ x in ball (0 : E3) 2, (φ x : ℂ) * fderiv ℝ (u j) x v) atTop
        (𝓝 (∫ x in ball (0 : E3) 2, (φ x : ℂ) * D' x v)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      set M := (∫ x in ball (0 : E3) 2, |φ x| ^ 2) * ‖v‖ ^ 2 with hM
      have hM0 : 0 ≤ M := mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      have hz : Tendsto (fun j => Real.sqrt M * dist (D j) D') atTop (𝓝 0) := by
        simpa using (tendsto_iff_dist_tendsto_zero.1 hD').const_mul (Real.sqrt M)
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hz
      refine dist_le_of_sq hM0 dist_nonneg ?_
      have hφL : MemLp (fun x => (φ x : ℂ)) 2 ν := memLp_ball cφ 2
      have iint : ∀ {f : E3 → E3 →L[ℝ] ℂ}, MemLp f 2 ν →
          Integrable (fun x => (φ x : ℂ) * f x v) ν := fun {f} hf => by
        have h1 : MemLp (fun x => f x v) 2 ν :=
          (ContinuousLinearMap.apply ℝ ℂ v).comp_memLp' hf
        exact hφL.integrable_mul h1
      rw [dist_eq_norm, ← integral_sub (iint (hDL j)) (iint hDL')]
      have e : D' = hDL'.toLp D' := (Lp.toLp_coeFn D' hDL').symm
      have e1 : dist (D j) D' ^ 2 = ∫ x, ‖fderiv ℝ (u j) x - D' x‖ ^ 2 ∂ν := by
        conv_lhs => rw [e]
        exact dist_toLp_sq (hDL j) hDL'
      have iD : Integrable (fun x => ‖fderiv ℝ (u j) x - D' x‖ ^ 2) ν :=
        (memLp_two_iff_integrable_sq_norm ((hDL j).sub hDL').aestronglyMeasurable).1
          ((hDL j).sub hDL')
      have h2 := norm_integral_sq_le (μ := ν)
        (F := fun x => (φ x : ℂ) * fderiv ℝ (u j) x v - (φ x : ℂ) * D' x v)
        (f := fun x => |φ x|) (g := fun x => ‖fderiv ℝ (u j) x - D' x‖ * ‖v‖)
        (fun x => by
          rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, ← ContinuousLinearMap.sub_apply]
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _))
        ((memLp_two_iff_integrable_sq_norm hφL.aestronglyMeasurable).1 hφL |>.congr
          (Eventually.of_forall fun x => by simp))
        (by simp_rw [mul_pow]; exact iD.mul_const _)
      refine h2.trans (le_of_eq ?_)
      simp_rw [mul_pow]
      rw [integral_mul_const, e1, hM]; ring
    have := L2.neg
    simp_rw [← ibp] at this
    exact tendsto_nhds_unique L1 this
  · -- bounds
    have e1 : ∫ x in ball (0 : E3) 2, ‖D' x‖ ^ 2 = ‖D'‖ ^ 2 := by
      rw [Lp.norm_def]; exact (toReal_eLpNorm_sq hDL').symm
    have e2 : ∫ x in ball (0 : E3) 2, ‖U x‖ ^ 2 = ‖hU2.toLp U‖ ^ 2 := by
      rw [Lp.norm_toLp]; exact (toReal_eLpNorm_sq hU2).symm
    have e3 : ∫ x, ‖F x‖ ^ 2 = ‖a'‖ ^ 2 := by
      rw [ha', Lp.norm_toLp]; exact (toReal_eLpNorm_sq hF).symm
    have hUl : Tendsto (fun j => (hUL j).toLp (u j)) atTop (𝓝 (hU2.toLp U)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hz : Tendsto (fun j => Real.sqrt (S * W) * dist a' (a j)) atTop (𝓝 0) := by
        simpa using hD0.const_mul (Real.sqrt (S * W))
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hz
      refine dist_le_of_sq (mul_nonneg hS0 hW0) dist_nonneg ?_
      rw [dist_comm, dist_toLp_sq hU2 (hUL j)]
      have b := hm ((hUc.sub (huc j).continuous).norm.pow 2) (fun x => sq_nonneg _)
      refine b.trans ?_
      have b2 : ∫ x in ball (0 : E3) 3, ‖U x - u j x‖ ^ 2 ≤
          ∫ _x in ball (0 : E3) 3, (Real.sqrt S * dist a' (a j)) ^ 2 :=
        setIntegral_mono (io ((hUc.sub (huc j).continuous).norm.pow 2))
          (integrableOn_const measure_ball_lt_top.ne) fun x =>
            pow_le_pow_left₀ (norm_nonneg _) (by rw [← dist_eq_norm]; exact hUs j x) 2
      refine b2.trans (le_of_eq ?_)
      rw [setIntegral_const, mul_pow, Real.sq_sqrt hS0, smul_eq_mul, ← hW]; ring
    rw [e1, e2, e3]
    refine le_of_tendsto_of_tendsto' ((hD'.norm.pow 2).add ((hUl.norm.pow 2).const_mul (k ^ 2)))
      ((hal.norm.pow 2).const_mul C) fun j => ?_
    obtain ⟨t1, t2, t3⟩ := sol_of_fix h k (hg1 j) (hgs j) (hfix j)
    have hE := H r₀ n hr h hNm k hk (G j) (u j) (hG1 j) (hG0 j) t1 t2 t3
    have n1 : ‖D j‖ ^ 2 = ∫ x in ball (0 : E3) 2, ‖fderiv ℝ (u j) x‖ ^ 2 := by
      rw [hD, Lp.norm_toLp]; exact toReal_eLpNorm_sq (hDL j)
    have n2 : ‖(hUL j).toLp (u j)‖ ^ 2 = ∫ x in ball (0 : E3) 2, ‖u j x‖ ^ 2 := by
      rw [Lp.norm_toLp]; exact toReal_eLpNorm_sq (hUL j)
    have n3 : ‖a j‖ ^ 2 = ∫ x, ‖G j x‖ ^ 2 := by
      rw [ha, Lp.norm_toLp]; exact toReal_eLpNorm_sq (hGL j)
    rw [n1, n2, n3]
    refine le_trans (add_le_add (hm ((hdc j).norm.pow 2) fun x => sq_nonneg _)
      (mul_le_mul_of_nonneg_left (hm ((huc j).continuous.norm.pow 2) fun x => sq_nonneg _)
        (sq_nonneg k))) hE

/-- **lem:res**: `‖∇R(k)F‖_{L²(B₂)} + k‖R(k)F‖_{L²(B₂)} ≤ C_R ‖F‖_{L²}`, where `C_R` depends only on `μ` and the
upper bound `N_max` (`= M²`) of `n²`. -/
theorem lem_res {μ Nmax : ℝ} (hμ : 0 < μ) (hN : 0 < Nmax) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ (r₀ : ℝ) (n : E3 → ℝ), r₀ < 1 → Med r₀ μ n → (∀ x, n x ^ 2 ≤ Nmax) →
      ∀ k : ℝ, 1 ≤ k → ∀ F : E3 → ℂ, MemLp F 2 volume → (∀ x, 2 < ‖x‖ → F x = 0) →
      ∃ (u : E3 → ℂ) (Du : E3 → E3 →L[ℝ] ℂ), IsRes n k F u ∧ (∀ v, IsRes n k F v → v = u) ∧
        IsWeakGrad (ball 0 2) u Du ∧
        Real.sqrt (∫ x in ball (0 : E3) 2, ‖Du x‖ ^ 2) +
            k * Real.sqrt (∫ x in ball (0 : E3) 2, ‖u x‖ ^ 2) ≤
          CR * Real.sqrt (∫ x, ‖F x‖ ^ 2) := by
  obtain ⟨C, hC, H⟩ := lem_res_sq hμ hN
  refine ⟨2 * Real.sqrt C, by positivity, fun r₀ n hr h hNm k hk F hF hF0 => ?_⟩
  obtain ⟨u, Du, h1, h2, h3, h4⟩ := H r₀ n hr h hNm k hk F hF hF0
  refine ⟨u, Du, h1, h2, h3, ?_⟩
  have p1 : 0 ≤ ∫ x in ball (0 : E3) 2, ‖Du x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have p2 : 0 ≤ ∫ x in ball (0 : E3) 2, ‖u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have q1 : Real.sqrt (∫ x in ball (0 : E3) 2, ‖Du x‖ ^ 2) ≤
      Real.sqrt C * Real.sqrt (∫ x, ‖F x‖ ^ 2) := by
    rw [← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg k) p2])
  have q2 : k * Real.sqrt (∫ x in ball (0 : E3) 2, ‖u x‖ ^ 2) ≤
      Real.sqrt C * Real.sqrt (∫ x, ‖F x‖ ^ 2) := by
    rw [← Real.sqrt_mul hC]
    calc k * Real.sqrt (∫ x in ball (0 : E3) 2, ‖u x‖ ^ 2) =
          Real.sqrt (k ^ 2 * ∫ x in ball (0 : E3) 2, ‖u x‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq (by linarith)]
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.lem_res
#print axioms PaperVerify.IM3.isRes_of_outgoing
