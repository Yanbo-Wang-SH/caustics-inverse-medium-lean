import PaperVerify.IM3Ray
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Compactness of the class `𝒩^∞` and continuity of `X_n` in the medium (Section 4.1)

* `class_compact`: every sequence in `𝒩^∞` has a subsequence converging uniformly in every `C^l` to an
  element of `𝒩^∞`;
* `lip_compact`: a uniformly bounded, uniformly Lipschitz sequence of functions vanishing outside
  `B_{r₀}` has a uniformly convergent subsequence;
* `Xr_tendsto`: if `n_j → n` in `C¹` and `h_j → h` uniformly, then `X_{n_j}h_j(a,b) → X_n h(a,b)`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## Arzelà–Ascoli -/

noncomputable abbrev K1 := closedBall (0 : E3) 1

instance : CompactSpace K1 := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)

/-- The set of uniformly bounded, uniformly Lipschitz functions on `K1` -/
def lipSet (G : Type*) [NormedAddCommGroup G] (A L : ℝ) : Set (K1 →ᵇ G) :=
  {f | (∀ x, ‖f x‖ ≤ A) ∧ ∀ x y, dist (f x) (f y) ≤ L * dist x y}

lemma lipSet_compact (G : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (A L : ℝ) : IsCompact (lipSet G A L) := by
  haveI : ProperSpace G := FiniteDimensional.proper ℝ G
  refine BoundedContinuousFunction.arzela_ascoli₂ (closedBall (0 : G) A) (isCompact_closedBall _ _) _
    ?_ (fun f x hf => by simpa using hf.1 x) ?_
  · have hev : ∀ x : K1, Continuous fun f : K1 →ᵇ G => f x := fun x =>
      (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
        rw [NNReal.coe_one, one_mul]
        exact BoundedContinuousFunction.dist_coe_le_dist x).continuous
    have e : lipSet G A L = (⋂ x, {f | ‖f x‖ ≤ A}) ∩ ⋂ x, ⋂ y, {f | dist (f x) (f y) ≤ L * dist x y} := by
      ext f; simp [lipSet]
    rw [e]
    exact (isClosed_iInter fun x => isClosed_le (hev x).norm continuous_const).inter
      (isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le ((hev x).dist (hev y)) continuous_const)
  · refine Metric.equicontinuous_of_continuity_modulus (fun t => L * t) ?_ _ fun x y f => f.2.2 x y
    have hc : Continuous fun t : ℝ => L * t := by fun_prop
    simpa using hc.tendsto 0

/-- Simultaneous subsequences in countably many spaces -/
lemma diag_subseq {G : ℕ → Type*} [∀ l, NormedAddCommGroup (G l)] [∀ l, NormedSpace ℝ (G l)]
    [∀ l, FiniteDimensional ℝ (G l)] (A L : ℕ → ℝ) (u : ℕ → ∀ l, K1 →ᵇ G l)
    (hu : ∀ j l, u j l ∈ lipSet (G l) (A l) (L l)) :
    ∃ (g : ∀ l, K1 →ᵇ G l) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ l, Tendsto (fun j => u (φ j) l) atTop (𝓝 (g l)) := by
  have hc : IsCompact (univ.pi fun l => lipSet (G l) (A l) (L l)) :=
    isCompact_univ_pi fun l => lipSet_compact (G l) (A l) (L l)
  obtain ⟨g, -, φ, hφ, hg⟩ := hc.tendsto_subseq (x := u) fun j l _ => hu j l
  exact ⟨g, φ, hφ, fun l => (tendsto_pi_nhds.1 hg) l⟩

/-! ## Limits of `iteratedFDeriv` -/

abbrev ML (l : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin l => E3) ℝ

instance (l : ℕ) : FiniteDimensional ℝ (ML l) :=
  Module.Finite.of_injective
    (ContinuousMultilinearMap.toMultilinearMapLinear :
      ML l →ₗ[ℝ] MultilinearMap (RingHom.id ℝ) (fun _ : Fin l => E3) ℝ)
    ContinuousMultilinearMap.toMultilinearMap_injective

/-- If all derivatives of a sequence of `C^∞` functions converge uniformly, the limit is smooth and the
limits of the derivatives are the derivatives of the limit -/
lemma smooth_limit {f : ℕ → E3 → ℝ} (hf : ∀ j, ContDiff ℝ ∞ (f j)) {G : ∀ l, E3 → ML l}
    (hG : ∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (f j)) (G l) atTop) :
    ∃ g : E3 → ℝ, ContDiff ℝ ∞ g ∧ ∀ l, iteratedFDeriv ℝ l g = G l := by
  set g : E3 → ℝ := fun x => (G 0 x).curry0 with hg
  have hd : ∀ l x, HasFDerivAt (G l) ((G (l + 1) x).curryLeft) x := fun l => by
    refine hasFDerivAt_of_tendstoUniformly (l := atTop)
      (f := fun j => iteratedFDeriv ℝ l (f j))
      (f' := fun j x => (iteratedFDeriv ℝ (l + 1) (f j) x).curryLeft) ?_ ?_
      fun x => (hG l).tendsto_at x
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.1 (hG (l + 1)) ε hε] with j hj x
      refine lt_of_le_of_lt (le_of_eq ?_) (hj x)
      rw [dist_eq_norm, dist_eq_norm]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (l + 1) => E3) ℝ).norm_map
        (G (l + 1) x - iteratedFDeriv ℝ (l + 1) (f j) x)
    · intro j x
      have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ l (f j)) x :=
        ((hf j).differentiable_iteratedFDeriv (m := l) (by exact_mod_cast WithTop.coe_lt_top l)) x
      have h2 := h1.hasFDerivAt
      rwa [fderiv_iteratedFDeriv] at h2
  have hT : HasFTaylorSeriesUpTo (∞ : WithTop ℕ∞) g fun x l => G l x := by
    refine ⟨fun x => rfl, fun m _ x => hd m x, fun m _ => ?_⟩
    exact continuous_iff_continuousAt.2 fun x => (hd m x).continuousAt
  refine ⟨g, HasFTaylorSeriesUpTo.contDiff (n := ⊤) hT, fun l => ?_⟩
  funext x
  exact (hT.eq_iteratedFDeriv (by exact_mod_cast le_top) x).symm

/-- Uniform convergence: uniform on `K1`, and independent of `j` outside `K1` -/
lemma unif_of_ball {G : Type*} [NormedAddCommGroup G] {F : ℕ → E3 → G} {c : E3 → G}
    (hout : ∀ j x, 1 < ‖x‖ → F j x = c x) {u : ℕ → K1 →ᵇ G} (hu : ∀ j (x : K1), u j x = F j x)
    {g : K1 →ᵇ G} (hg : Tendsto u atTop (𝓝 g)) :
    ∃ H : E3 → G, (∀ x : K1, H x = g x) ∧ (∀ x, 1 < ‖x‖ → H x = c x) ∧
      TendstoUniformly F H atTop := by
  classical
  refine ⟨fun x => if hx : x ∈ closedBall (0 : E3) 1 then g ⟨x, hx⟩ else c x, fun x => ?_,
    fun x hx => ?_, ?_⟩
  · simp [x.2]
  · have : x ∉ closedBall (0 : E3) 1 := by simpa using hx
    simp only [dif_neg this]
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hg ε hε] with j hj x
    by_cases hx : x ∈ closedBall (0 : E3) 1
    · simp only [dif_pos hx]
      rw [← hu j ⟨x, hx⟩, dist_comm]
      exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hj
    · simp only [dif_neg hx]
      rw [hout j x (by simpa using hx), dist_self]; exact hε

/-- **Compactness of `𝒩^∞`** -/
theorem class_compact (𝒩 : CausticClass) {n : ℕ → E3 → ℝ} (hn : ∀ j, 𝒩.mem (n j)) :
    ∃ (m : E3 → ℝ) (φ : ℕ → ℕ), 𝒩.mem m ∧ StrictMono φ ∧
      ∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (n (φ j))) (iteratedFDeriv ℝ l m) atTop := by
  have hcd : ∀ j l, Continuous (iteratedFDeriv ℝ l (n j)) := fun j l =>
    (hn j).1.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hlip : ∀ j l x y, dist (iteratedFDeriv ℝ l (n j) x) (iteratedFDeriv ℝ l (n j) y) ≤
      𝒩.M (l + 1) * dist x y := fun j l x y => by
    rw [dist_eq_norm, dist_eq_norm]
    refine convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ =>
      ((hn j).1.differentiable_iteratedFDeriv (m := l) (by exact_mod_cast WithTop.coe_lt_top l)) z)
      (fun z _ => ?_) (mem_univ y) (mem_univ x)
    rw [norm_fderiv_iteratedFDeriv]
    exact (hn j).2.2.2.1 (l + 1) (l + 1) le_rfl z
  let u : ℕ → ∀ l, K1 →ᵇ ML l := fun j l =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x : K1 => iteratedFDeriv ℝ l (n j) x,
      (hcd j l).comp continuous_subtype_val⟩
  obtain ⟨g, φ, hφ, hg⟩ := diag_subseq (G := ML) 𝒩.M (fun l => 𝒩.M (l + 1)) u fun j l =>
    ⟨fun x => (hn j).2.2.2.1 l l le_rfl x, fun x y => hlip j l x y⟩
  have hout : ∀ l j x, 1 < ‖x‖ → iteratedFDeriv ℝ l (n (φ j)) x =
      iteratedFDeriv ℝ l (fun _ : E3 => (1 : ℝ)) x := fun l j x hx => by
    refine Filter.EventuallyEq.eq_of_nhds (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) ?_ l)
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).mem_nhds hx] with y hy
    exact (hn (φ j)).2.2.1 y (𝒩.r₀_lt.le.trans (le_of_lt hy))
  choose H h1 h2 h3 using fun l => unif_of_ball (hout l) (u := fun j => u (φ j) l)
    (fun j x => rfl) (hg l)
  obtain ⟨m, hm, hmG⟩ := smooth_limit (fun j => (hn (φ j)).1) h3
  have hU : ∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (n (φ j))) (iteratedFDeriv ℝ l m)
      atTop := fun l => by rw [hmG l]; exact h3 l
  have h0 : ∀ x, Tendsto (fun j => n (φ j) x) atTop (𝓝 (m x)) := fun x => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E3) ℝ 0).continuous.tendsto _).comp
      ((hU 0).tendsto_at x)
    simpa [Function.comp_def, iteratedFDeriv_zero_apply] using this
  have hD : ∀ x v, Tendsto (fun j => fderiv ℝ (n (φ j)) x v) atTop (𝓝 (fderiv ℝ m x v)) :=
    fun x v => by
    have := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E3) ℝ fun _ => v).continuous.tendsto
      _).comp ((hU 1).tendsto_at x)
    simpa [Function.comp_def, iteratedFDeriv_one_apply] using this
  refine ⟨m, φ, ⟨hm, fun x => ge_of_tendsto' (h0 x) fun j => (hn (φ j)).2.1 x, fun x hx => ?_,
    fun j i hi x => ?_, fun x => ?_⟩, hφ, hU⟩
  · refine tendsto_nhds_unique (h0 x) ?_
    simp only [(hn _).2.2.1 x hx]; exact tendsto_const_nhds
  · exact le_of_tendsto' ((hU i).tendsto_at x).norm fun j' => (hn (φ j')).2.2.2.1 j i hi x
  · have e : ∀ {f : E3 → ℝ}, ContDiff ℝ ∞ f → fderiv ℝ (fun y => f y ^ 2) x x =
        2 * f x * fderiv ℝ f x x := fun {f} hf => by
      have hd : Differentiable ℝ f := hf.differentiable (by simp)
      rw [fderiv_sq hd, real_inner_comm, inner_gradient]
    have h4 : Tendsto (fun j => 2 * n (φ j) x ^ 2 + fderiv ℝ (fun y => n (φ j) y ^ 2) x x) atTop
        (𝓝 (2 * m x ^ 2 + fderiv ℝ (fun y => m y ^ 2) x x)) := by
      rw [e hm]
      simp_rw [e (hn _).1]
      exact (((h0 x).pow 2).const_mul 2).add (((h0 x).const_mul 2).mul (hD x x))
    exact ge_of_tendsto' h4 fun j => (hn (φ j)).2.2.2.2 x

/-- Uniformly bounded, uniformly Lipschitz sequences of functions vanishing outside `B_{r₀}` -/
theorem lip_compact {r₀ : ℝ} (hr : r₀ < 1) {A L : ℝ} {v : ℕ → E3 → ℝ}
    (hA : ∀ j x, |v j x| ≤ A) (hL : ∀ j x y, |v j x - v j y| ≤ L * ‖x - y‖)
    (hc : ∀ j, Continuous (v j)) (h0 : ∀ j x, r₀ ≤ ‖x‖ → v j x = 0) :
    ∃ (w : E3 → ℝ) (φ : ℕ → ℕ), Continuous w ∧ (∀ x, r₀ ≤ ‖x‖ → w x = 0) ∧ StrictMono φ ∧
      TendstoUniformly (fun j => v (φ j)) w atTop := by
  let u : ℕ → K1 →ᵇ ℝ := fun j =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x : K1 => v j x, (hc j).comp continuous_subtype_val⟩
  obtain ⟨g, -, φ, hφ, hg⟩ := (lipSet_compact ℝ A L).tendsto_subseq (x := u) fun j =>
    ⟨fun x => hA j x, fun x y => by rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]; exact hL j x y⟩
  obtain ⟨w, h1, h2, h3⟩ := unif_of_ball (F := fun j => v (φ j)) (c := fun _ => 0)
    (fun j x hx => h0 _ x (hr.le.trans hx.le)) (u := fun j => u (φ j)) (fun j x => rfl) hg
  refine ⟨w, φ, h3.continuous (Frequently.of_forall fun j => hc _), fun x hx => ?_, hφ, h3⟩
  refine tendsto_nhds_unique (h3.tendsto_at x) ?_
  simp only [h0 _ x hx]; exact tendsto_const_nhds

/-! ## Continuity of `X_n` in the medium -/

section

variable {r₀ μ M : ℝ}

/-- Trajectories are close when the two fields are close (forward in time) -/
lemma traj_close {n : E3 → ℝ} (hn : Nic r₀ μ M n) (S : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : E3 → ℝ) (ε : ℝ), 0 ≤ ε → (∀ x, ‖GF m x - GF n x‖ ≤ ε) →
      ∀ z w, IsTraj n z → IsTraj m w → z 0 = w 0 → ∀ σ, |σ| ≤ S → dist (z σ) (w σ) ≤ C * ε := by
  obtain ⟨K, hK⟩ := fld_lip hn
  refine ⟨Real.exp ((K + 1) * S), Real.exp_pos _, fun m ε hε hm z w hz hw h0 σ hσ => ?_⟩
  have hV : ∀ q, dist (fld m q) (fld n q) ≤ ε := fun q => by
    rw [fld, fld, Prod.dist_eq, dist_self, dist_eq_norm]
    exact max_le hε (hm _)
  have key : ∀ {z w}, IsTraj n z → IsTraj m w → z 0 = w 0 → ∀ σ, 0 ≤ σ → σ ≤ S →
      dist (z σ) (w σ) ≤ Real.exp ((K + 1) * S) * ε := by
    intro z w hz hw h0 σ h1 h2
    have := ODE.flow_param_close hK hV (T := S) hz.cont.continuousOn
      (fun s _ => (hz s).hasDerivWithinAt) hw.cont.continuousOn (fun s _ => (hw s).hasDerivWithinAt)
      σ ⟨h1, h2⟩
    rw [h0, dist_self, zero_add] at this
    linarith
  rcases le_total 0 σ with h | h
  · exact key hz hw h0 σ h (by rwa [abs_of_nonneg h] at hσ)
  · have := key hz.rev hw.rev (by simp [h0]) (-σ) (by linarith) (by rwa [abs_of_nonpos h] at hσ)
    simpa [Prod.dist_eq, dist_neg_neg] using this

/-- **`X_n h` is continuous in `(n, h)`** (pointwise) -/
theorem Xr_tendsto (hμ : 0 < μ) (hr : r₀ < 1) {n : ℕ → E3 → ℝ} {m : E3 → ℝ}
    (hn : ∀ j, Nic r₀ μ M (n j)) (hm : Nic r₀ μ M m)
    (hF : TendstoUniformly (fun j => GF (n j)) (GF m) atTop) {v : ℕ → E3 → ℝ} {w : E3 → ℝ}
    (hv : TendstoUniformly v w atTop) (hvc : ∀ j, Continuous (v j)) (hwc : Continuous w)
    (hv0 : ∀ j x, r₀ ≤ ‖x‖ → v j x = 0) (hw0 : ∀ x, r₀ ≤ ‖x‖ → w x = 0) {A : ℝ}
    (hA : ∀ j x, |v j x| ≤ A) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Tendsto (fun j => Xr (n j) (v j) a b) atTop (𝓝 (Xr m w a b)) := by
  set S := 4 / μ with hS
  have hS0 : 0 < S := by positivity
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 0)
  have hM : 0 < M := (hm.pos 0).trans_le (hm.le 0)
  rw [Xr_eq_interval hm hμ hr hw0 ha hb (S := S) le_rfl]
  simp_rw [fun j => Xr_eq_interval (hn j) hμ hr (hv0 j) ha hb (S := S) le_rfl]
  obtain ⟨C, hC, hcl⟩ := traj_close hm S
  have hz : ∀ σ, |σ| ≤ S → Tendsto (fun j => traj (n j) (a, b) σ) atTop (𝓝 (traj m (a, b) σ)) := by
    intro σ hσ
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 hF (ε / (2 * C)) (by positivity)] with j hj
    rw [dist_comm]
    refine (hcl (n j) (ε / (2 * C)) (by positivity) (fun x => ?_) _ _ (traj_spec hm (a, b)).1
      (traj_spec (hn j) (a, b)).1 (by rw [(traj_spec hm _).2, (traj_spec (hn j) _).2]) σ hσ).trans_lt ?_
    · rw [← dist_eq_norm, dist_comm]; exact (hj x).le
    · have : C * (ε / (2 * C)) = ε / 2 := by field_simp
      rw [this]; linarith
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => A * M) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun j => ?_
    have hc := (traj_spec (hn j) (a, b)).1.cont
    exact (((hvc j).comp hc.fst).mul hc.snd.norm).aestronglyMeasurable
  · refine Eventually.of_forall fun j => Eventually.of_forall fun σ => ?_
    rw [norm_mul, norm_norm, Real.norm_eq_abs, traj_energy (hn j) hr ha hb]
    exact mul_le_mul (hA _ _) ((hn j).le _) ((hn j).pos _).le hA0
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
    have h1 := hz σ (abs_le.2 ⟨hσ.1.le, hσ.2⟩)
    have h2 := (continuous_fst.tendsto _).comp h1
    have h3 := ((continuous_snd.tendsto _).comp h1).norm
    refine Tendsto.mul ?_ h3
    have h4 := hv.tendsto_comp hwc.continuousAt h2
    exact h4

/-- If `n_j → m` in `C¹` uniformly, then `n_j∇n_j → m∇m` uniformly -/
lemma GF_tendsto {𝒩 : CausticClass} {n : ℕ → E3 → ℝ} {m : E3 → ℝ} (hn : ∀ j, 𝒩.mem (n j))
    (hm : 𝒩.mem m)
    (h : ∀ l, TendstoUniformly (fun j => iteratedFDeriv ℝ l (n j)) (iteratedFDeriv ℝ l m) atTop) :
    TendstoUniformly (fun j => GF (n j)) (GF m) atTop := by
  have hM : ∀ l, 0 ≤ 𝒩.M l := fun l => (norm_nonneg _).trans (hm.2.2.2.1 l 0 (Nat.zero_le _) 0)
  have g1 : ∀ {f : E3 → ℝ} x, ‖∇ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := fun {f} x => by
    rw [norm_iteratedFDeriv_one, gradient, LinearIsometryEquiv.norm_map]
  have d1 : ∀ j, Differentiable ℝ (n j) := fun j => (hn j).nic.diff
  have dm : Differentiable ℝ m := hm.nic.diff
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set η := ε / (2 * (𝒩.M 0 + 𝒩.M 1 + 1)) with hη
  have hη0 : 0 < η := by have := hM 0; have := hM 1; positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 (h 0) η hη0,
    Metric.tendstoUniformly_iff.1 (h 1) η hη0] with j h0 h1 x
  have e0 : |m x - n j x| ≤ η := by
    have h2 := (h0 x).le
    rw [dist_eq_norm] at h2
    have h3 := (iteratedFDeriv ℝ 0 m x - iteratedFDeriv ℝ 0 (n j) x).le_opNorm 0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h3
    simpa using h3.trans h2
  have e1 : ‖∇ m x - ∇ (n j) x‖ ≤ η := by
    have h2 := (h1 x).le
    rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (hm.1.of_le (by exact_mod_cast le_top)).contDiffAt
      ((hn j).1.of_le (by exact_mod_cast le_top)).contDiffAt, ← g1] at h2
    have h3 : ∇ (m - n j) x = ∇ m x - ∇ (n j) x := by
      rw [gradient, gradient, gradient, fderiv_sub (dm x) (d1 j x), map_sub]
    rwa [h3] at h2
  rw [dist_eq_norm]
  have e2 : GF m x - GF (n j) x = m x • (∇ m x - ∇ (n j) x) + (m x - n j x) • ∇ (n j) x := by
    rw [GF, GF, smul_sub, sub_smul]; abel
  have b0 : |m x| ≤ 𝒩.M 0 := by
    have := hm.2.2.2.1 0 0 le_rfl x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have b1 : ‖∇ (n j) x‖ ≤ 𝒩.M 1 := by rw [g1]; exact (hn j).2.2.2.1 1 1 le_rfl x
  rw [e2]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have t1 := mul_le_mul b0 e1 (norm_nonneg _) (hM 0)
  have t2 := mul_le_mul e0 b1 (norm_nonneg _) hη0.le
  have t3 : (𝒩.M 0 + 𝒩.M 1 + 1) * η = ε / 2 := by
    have := hM 0; have := hM 1
    rw [hη]; field_simp
  nlinarith

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.class_compact
#print axioms PaperVerify.IM3.lip_compact
#print axioms PaperVerify.IM3.Xr_tendsto
#print axioms PaperVerify.IM3.GF_tendsto
