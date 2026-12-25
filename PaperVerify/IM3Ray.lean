import PaperVerify.IM3Nt
import PaperVerify.ODE.Global
import PaperVerify.ODE.Param
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Group.Integral

/-!
# The ray flow and the X-ray transform `X_n`

Rays are parametrized by `σ` with `dt = n² dσ` (`t` is the travel time): `x' = p`, `p' = n∇n`. Along a ray
`|p| = n`, so the Euclidean arc length is `ds = |x'| dσ = |p| dσ`. This vector field is globally Lipschitz, and
the flow is defined for all `σ ∈ ℝ`.

* `traj n (a,b)`: the trajectory with initial values `x(0) = a, p(0) = b` (existence by `global_sol`, uniqueness
  by `traj_eq`);
* along trajectories starting from `|a| = |b| = 1`, `|p| = n(x)` (`traj_energy`);
* `escape`: for `|a| = |b| = 1`, `|σ| ≥ 4/μ` implies `|x(σ)| ≥ 1` (by (NT));
* `Xr n h a b = ∫ h ds` along the whole ray through `a` in the direction `b`; since `h` vanishes outside `B_{r₀}`,
  it equals the integral over the part inside `Ω`;
* `Pset r₀`: the set `𝒫` of the paper; `wm η ζ = ζ − √(1−|ζ|²) η`;
* `Xr_eq_P`: the integral along any ray is either zero or equal to the integral along a ray in `𝒫`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## Global solutions -/

section Global

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma sol_two_sided {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V) (z0 : E) {T : ℝ} (hT : 0 ≤ T) :
    ∃ z : ℝ → E, z 0 = z0 ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt z (V (z t)) t := by
  obtain ⟨u, uc, hu⟩ := ODE.exists_solution (f := fun _ => V) (hV.continuous.comp continuous_snd)
    (fun _ => hV) hT z0
  have hV' : LipschitzWith K fun z => -V z := hV.neg
  obtain ⟨w, wc, hw⟩ := ODE.exists_solution (f := fun _ z => -V z)
    (hV'.continuous.comp continuous_snd) (fun _ => hV') hT z0
  have u0 : u 0 = z0 := by simpa using hu 0 ⟨le_rfl, hT⟩
  have w0 : w 0 = z0 := by simpa using hw 0 ⟨le_rfl, hT⟩
  set z : ℝ → E := fun t => if 0 ≤ t then u t else w (-t) with hz
  have zc : Continuous z := by
    refine Continuous.if_le uc (wc.comp continuous_neg) continuous_const continuous_id ?_
    intro t ht
    have : t = 0 := ht.symm
    subst this
    rw [neg_zero, u0, w0]
  have eq : ∀ t ∈ Icc (-T) T, z t = z0 + ∫ s in (0:ℝ)..t, V (z s) := by
    intro t ht
    rcases le_or_gt 0 t with h | h
    · have e : ∫ s in (0:ℝ)..t, V (z s) = ∫ s in (0:ℝ)..t, V (u s) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le h] at hs
        simp only [hz, if_pos hs.1]
      rw [e, ← hu t ⟨h, ht.2⟩]
      simp only [hz, if_pos h]
    · have e : ∫ s in (0:ℝ)..t, V (z s) = ∫ s in (0:ℝ)..t, V (w (-s)) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_ge h.le] at hs
        rcases hs.2.eq_or_lt with h0 | h0
        · subst h0; simp only [hz, le_refl, if_true, neg_zero, u0, w0]
        · simp only [hz, if_neg (not_le.2 h0)]
      have e2 := hw (-t) ⟨by linarith, by linarith [ht.1]⟩
      have e3 : ∫ s in (0:ℝ)..t, V (w (-s)) = ∫ s in (0:ℝ)..(-t), -V (w s) := by
        rw [intervalIntegral.integral_comp_neg (fun s => V (w s)), neg_zero,
          intervalIntegral.integral_neg, intervalIntegral.integral_symm]
      rw [e, e3, ← e2]
      simp only [hz, if_neg (not_le.2 h)]
  refine ⟨z, by simp only [hz, le_refl, if_true, u0], fun t ht => ?_⟩
  have hc : Continuous fun s => V (z s) := hV.continuous.comp zc
  have hI := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine (hI.const_add z0).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact eq s ⟨hs.1.le, hs.2.le⟩

/-- Global solutions for a Lipschitz vector field -/
theorem global_sol {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V) (z0 : E) :
    ∃ z : ℝ → E, (∀ t, HasDerivAt z (V (z t)) t) ∧ z 0 = z0 := by
  choose z h0 hd using fun m : ℕ => sol_two_sided hV z0 (Nat.cast_nonneg (α := ℝ) m)
  have key : ∀ (m m' : ℕ) (t : ℝ), |t| < m → |t| < m' → z m t = z m' t := by
    intro m m' t h1 h2
    have h3 : |t| < min (m : ℝ) m' := lt_min h1 h2
    have hp : 0 < min (m : ℝ) m' := (abs_nonneg t).trans_lt h3
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => univ) (K := K)
      (a := -min (m : ℝ) m') (b := min (m : ℝ) m') (t₀ := 0) (fun _ _ => hV.lipschitzOnWith)
      ⟨by linarith, hp⟩ (fun s hs => ⟨hd m s ⟨?_, ?_⟩, trivial⟩)
      (fun s hs => ⟨hd m' s ⟨?_, ?_⟩, trivial⟩) (by rw [h0, h0]) (abs_lt.1 h3)
    · linarith [hs.1, min_le_left (m : ℝ) m']
    · linarith [hs.2, min_le_left (m : ℝ) m']
    · linarith [hs.1, min_le_right (m : ℝ) m']
    · linarith [hs.2, min_le_right (m : ℝ) m']
  have hlt : ∀ t : ℝ, |t| < ((⌊|t|⌋₊ + 1 : ℕ) : ℝ) := fun t => by
    push_cast; exact Nat.lt_floor_add_one _
  refine ⟨fun t => z (⌊|t|⌋₊ + 1) t, fun t => ?_, h0 _⟩
  set m := ⌊|t|⌋₊ + 1 with hm
  have ht := hlt t
  refine (hd m t (abs_lt.1 ht)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
  exact key _ _ s (hlt s) hs

end Global

/-! ## The medium and the vector field -/

/-- The conditions on the medium used for the rays -/
structure Nic (r₀ μ M : ℝ) (n : E3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ n
  pos : ∀ x, 0 < n x
  one : ∀ x, r₀ ≤ ‖x‖ → n x = 1
  le : ∀ x, n x ≤ M
  nt : NT μ n

lemma CausticClass.mem.nic {𝒩 : CausticClass} {n : E3 → ℝ} (h : 𝒩.mem n) :
    Nic 𝒩.r₀ 𝒩.μ (𝒩.M 0) n := ⟨h.1, fun x => 𝒩.nm_pos.trans_le (h.2.1 x), h.2.2.1, fun x => by
  have := h.2.2.2.1 0 0 le_rfl x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this, h.2.2.2.2⟩

/-- `n∇n = ½∇(n²)` -/
noncomputable def GF (n : E3 → ℝ) (x : E3) : E3 := n x • ∇ n x

/-- The vector field `(p, n∇n(x))` -/
noncomputable def fld (n : E3 → ℝ) (z : E3 × E3) : E3 × E3 := (z.2, GF n z.1)

/-- Trajectories -/
def IsTraj (n : E3 → ℝ) (z : ℝ → E3 × E3) : Prop := ∀ σ, HasDerivAt z (fld n (z σ)) σ

open Classical in
/-- The trajectory with initial value `z0 = (x(0), p(0))` -/
noncomputable def traj (n : E3 → ℝ) (z0 : E3 × E3) : ℝ → E3 × E3 :=
  if h : ∃ z, IsTraj n z ∧ z 0 = z0 then h.choose else fun _ => z0

/-- `X_n h`: the integral along the whole ray with respect to Euclidean arc length `ds = |p| dσ` -/
noncomputable def Xr (n h : E3 → ℝ) (a b : E3) : ℝ :=
  ∫ σ, h (traj n (a, b) σ).1 * ‖(traj n (a, b) σ).2‖

/-- The set `𝒫` of the paper: `|η₀| = 1`, `ζ₀ ⊥ η₀`, `|ζ₀| ≤ r₀' = (1+r₀)/2` -/
def Pset (r₀ : ℝ) : Set (E3 × E3) := {β | ‖β.1‖ = 1 ∧ ⟪β.1, β.2⟫ = 0 ∧ ‖β.2‖ ≤ (1 + r₀) / 2}

/-- The incoming direction `ω₋ = ζ₀ − √(1−|ζ₀|²) η₀` -/
noncomputable def wm (β : E3 × E3) : E3 := β.2 - Real.sqrt (1 - ‖β.2‖ ^ 2) • β.1

lemma wm_norm {β : E3 × E3} (h1 : ‖β.1‖ = 1) (h2 : ⟪β.1, β.2⟫ = 0) (h3 : ‖β.2‖ ≤ 1) :
    ‖wm β‖ = 1 := by
  have h4 : 0 ≤ 1 - ‖β.2‖ ^ 2 := by nlinarith [norm_nonneg β.2]
  have h5 : ‖wm β‖ ^ 2 = 1 := by
    rw [wm, norm_sub_sq_real, inner_smul_right, real_inner_comm, h2, norm_smul, h1, mul_one,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt h4]
    ring
  nlinarith [norm_nonneg (wm β)]

section

variable {r₀ μ M : ℝ} {n : E3 → ℝ}

lemma Nic.diff (hn : Nic r₀ μ M n) : Differentiable ℝ n := hn.smooth.differentiable (by simp)

lemma Nic.cont (hn : Nic r₀ μ M n) : Continuous n := hn.smooth.continuous

lemma GF_smooth (hn : Nic r₀ μ M n) : ContDiff ℝ ∞ (GF n) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ n) := hn.smooth.fderiv_right (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ ∞ (∇ n) :=
    (toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.comp h1
  exact hn.smooth.smul h2

lemma GF_zero (hn : Nic r₀ μ M n) {x : E3} (hx : r₀ < ‖x‖) : GF n x = 0 := by
  have h : n =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hn.one y (le_of_lt hy)
  have h1 : ∇ n x = 0 := by
    rw [gradient, h.fderiv_eq]; simp
  rw [GF, h1, smul_zero]

lemma GF_hcs (hn : Nic r₀ μ M n) : HasCompactSupport (GF n) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E3) r₀) fun x hx => GF_zero hn (by simpa using hx)

lemma fld_lip (hn : Nic r₀ μ M n) : ∃ K : ℝ≥0, LipschitzWith K (fld n) := by
  obtain ⟨K, hK⟩ := (GF_smooth hn).lipschitzWith_of_hasCompactSupport (GF_hcs hn) (by simp)
  exact ⟨_, LipschitzWith.prod_snd.prodMk (hK.comp LipschitzWith.prod_fst)⟩

lemma traj_spec (hn : Nic r₀ μ M n) (z0 : E3 × E3) : IsTraj n (traj n z0) ∧ traj n z0 0 = z0 := by
  obtain ⟨K, hK⟩ := fld_lip hn
  have h : ∃ z, IsTraj n z ∧ z 0 = z0 := global_sol hK z0
  rw [traj, dif_pos h]
  exact h.choose_spec

lemma traj_unique (hn : Nic r₀ μ M n) {z w : ℝ → E3 × E3} (hz : IsTraj n z) (hw : IsTraj n w)
    {s : ℝ} (h : z s = w s) : z = w := by
  obtain ⟨K, hK⟩ := fld_lip hn
  exact ODE_solution_unique_univ (v := fun _ => fld n) (s := fun _ => univ) (t₀ := s)
    (fun _ => hK.lipschitzOnWith) (fun t => ⟨hz t, trivial⟩) (fun t => ⟨hw t, trivial⟩) h

lemma traj_eq (hn : Nic r₀ μ M n) {z : ℝ → E3 × E3} (hz : IsTraj n z) : traj n (z 0) = z :=
  traj_unique hn (traj_spec hn _).1 hz (s := 0) (traj_spec hn _).2

lemma IsTraj.cont {z : ℝ → E3 × E3} (hz : IsTraj n z) : Continuous z :=
  continuous_iff_continuousAt.2 fun σ => (hz σ).continuousAt

lemma IsTraj.d1 {z : ℝ → E3 × E3} (hz : IsTraj n z) (σ : ℝ) :
    HasDerivAt (fun σ => (z σ).1) (z σ).2 σ :=
  (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt σ (hz σ)

lemma IsTraj.d2 {z : ℝ → E3 × E3} (hz : IsTraj n z) (σ : ℝ) :
    HasDerivAt (fun σ => (z σ).2) (GF n (z σ).1) σ :=
  (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivAt σ (hz σ)

/-- Translation -/
lemma IsTraj.shift {z : ℝ → E3 × E3} (hz : IsTraj n z) (s : ℝ) : IsTraj n fun σ => z (σ + s) :=
  fun σ => (hz (σ + s)).comp_add_const σ s

/-- Time reversal -/
lemma IsTraj.rev {z : ℝ → E3 × E3} (hz : IsTraj n z) : IsTraj n fun σ => ((z (-σ)).1, -(z (-σ)).2) := by
  intro σ
  have h1 := (hz.d1 (-σ)).scomp σ (hasDerivAt_neg σ)
  have h2 := ((hz.d2 (-σ)).scomp σ (hasDerivAt_neg σ)).neg
  have h3 := h1.prodMk h2
  refine h3.congr_deriv ?_
  simp [fld]

lemma inner_gradient (x v : E3) : ⟪∇ n x, v⟫ = fderiv ℝ n x v := by
  rw [gradient, toDual_symm_apply]

/-- Conservation of `|p|² − n²` -/
lemma IsTraj.energy (hn : Nic r₀ μ M n) {z : ℝ → E3 × E3} (hz : IsTraj n z) {s : ℝ}
    (h0 : ‖(z s).2‖ = n (z s).1) (σ : ℝ) : ‖(z σ).2‖ = n (z σ).1 := by
  have hd : ∀ σ, HasDerivAt (fun σ => ‖(z σ).2‖ ^ 2 - n (z σ).1 ^ 2) 0 σ := fun σ => by
    have h1 := (hz.d2 σ).norm_sq
    have h2 := ((hn.diff (z σ).1).hasFDerivAt.comp_hasDerivAt σ (hz.d1 σ)).pow 2
    refine (h1.sub h2).congr_deriv ?_
    rw [GF, inner_smul_right, real_inner_comm, inner_gradient]
    simp only [Function.comp]
    push_cast; ring
  have hc : ‖(z σ).2‖ ^ 2 - n (z σ).1 ^ 2 = ‖(z s).2‖ ^ 2 - n (z s).1 ^ 2 :=
    is_const_of_deriv_eq_zero (fun σ => (hd σ).differentiableAt) (fun σ => (hd σ).deriv) σ s
  rw [h0, sub_self] at hc
  have h1 := norm_nonneg (z σ).2
  have h2 := hn.pos (z σ).1
  nlinarith

/-- Growth of `x·p` -/
lemma IsTraj.dxp (hn : Nic r₀ μ M n) {z : ℝ → E3 × E3} (hz : IsTraj n z)
    (he : ∀ σ, ‖(z σ).2‖ = n (z σ).1) (σ : ℝ) :
    ∃ c, μ / 2 ≤ c ∧ HasDerivAt (fun σ => ⟪(z σ).1, (z σ).2⟫) c σ := by
  refine ⟨_, ?_, (hz.d1 σ).inner ℝ (hz.d2 σ)⟩
  have h1 := hn.nt (z σ).1
  rw [fderiv_sq hn.diff] at h1
  rw [GF, inner_smul_right, real_inner_self_eq_norm_sq, he]
  linarith

lemma IsTraj.dsq {z : ℝ → E3 × E3} (hz : IsTraj n z) (σ : ℝ) :
    HasDerivAt (fun σ => ‖(z σ).1‖ ^ 2) (2 * ⟪(z σ).1, (z σ).2⟫) σ := (hz.d1 σ).norm_sq

/-- `|x(σ)|² ≥ |x(0)|² + 2σ x(0)·p(0) + μσ²/2` for `σ ≥ 0` -/
lemma IsTraj.conv (hn : Nic r₀ μ M n) {z : ℝ → E3 × E3} (hz : IsTraj n z)
    (he : ∀ σ, ‖(z σ).2‖ = n (z σ).1) {σ : ℝ} (hσ : 0 ≤ σ) :
    ⟪(z 0).1, (z 0).2⟫ + μ / 2 * σ ≤ ⟪(z σ).1, (z σ).2⟫ ∧
    ‖(z 0).1‖ ^ 2 + 2 * σ * ⟪(z 0).1, (z 0).2⟫ + μ * σ ^ 2 / 2 ≤ ‖(z σ).1‖ ^ 2 := by
  choose c hc hd using fun σ => hz.dxp hn he σ
  have m1 : ∀ s, 0 ≤ s → ⟪(z 0).1, (z 0).2⟫ + μ / 2 * s ≤ ⟪(z s).1, (z s).2⟫ := by
    have hm : Monotone fun s => ⟪(z s).1, (z s).2⟫ - μ / 2 * s := by
      have hd' : ∀ s, HasDerivAt (fun s => ⟪(z s).1, (z s).2⟫ - μ / 2 * s) (c s - μ / 2 * 1) s :=
        fun s => (hd s).sub ((hasDerivAt_id s).const_mul (μ / 2))
      refine monotone_of_deriv_nonneg (fun s => (hd' s).differentiableAt) fun s => ?_
      rw [(hd' s).deriv]
      linarith [hc s]
    intro s hs
    have := hm hs
    simp only [mul_zero, sub_zero] at this
    linarith
  refine ⟨m1 σ hσ, ?_⟩
  set q := ⟪(z 0).1, (z 0).2⟫
  have hd2 : ∀ s, HasDerivAt (fun s => ‖(z s).1‖ ^ 2 - (2 * q * s + μ / 2 * s ^ 2))
      (2 * ⟪(z s).1, (z s).2⟫ - (2 * q * 1 + μ / 2 * (2 * s))) s := fun s => by
    refine (hz.dsq s).sub (((hasDerivAt_id s).const_mul (2 * q)).add ?_)
    have := (hasDerivAt_pow 2 s).const_mul (μ / 2)
    simpa using this
  have hm : MonotoneOn (fun s => ‖(z s).1‖ ^ 2 - (2 * q * s + μ / 2 * s ^ 2)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hd2 s).continuousAt.continuousWithinAt)
      (fun s _ => (hd2 s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd2 s).deriv]
    rw [interior_Ici] at hs
    linarith [m1 s (le_of_lt hs)]
  have := hm (mem_Ici.2 le_rfl) (mem_Ici.2 hσ) hσ
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_zero]
    at this
  nlinarith

/-- The energy condition for trajectories starting on the unit sphere -/
lemma traj_energy (hn : Nic r₀ μ M n) (hr : r₀ < 1) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (σ : ℝ) : ‖(traj n (a, b) σ).2‖ = n (traj n (a, b) σ).1 := by
  obtain ⟨h1, h2⟩ := traj_spec hn (a, b)
  refine h1.energy hn (s := 0) ?_ σ
  rw [h2, hb, hn.one a (by rw [ha]; exact hr.le)]

/-- **Escape from the unit ball** -/
lemma escape (hn : Nic r₀ μ M n) (hμ : 0 < μ) (hr : r₀ < 1) {a b : E3} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) {σ : ℝ} (hσ : 4 / μ ≤ |σ|) : 1 ≤ ‖(traj n (a, b) σ).1‖ := by
  obtain ⟨h1, h2⟩ := traj_spec hn (a, b)
  have he := traj_energy hn hr ha hb
  have hq : |⟪a, b⟫| ≤ 1 := by
    have := abs_real_inner_le_norm a b
    rwa [ha, hb, one_mul] at this
  have key : ∀ {z : ℝ → E3 × E3}, IsTraj n z → (∀ σ, ‖(z σ).2‖ = n (z σ).1) → ‖(z 0).1‖ = 1 →
      |⟪(z 0).1, (z 0).2⟫| ≤ 1 → ∀ s, 4 / μ ≤ s → 1 ≤ ‖(z s).1‖ := by
    intro z hz he h0 hq s hs
    have hs0 : 0 < s := (by positivity : (0:ℝ) < 4 / μ).trans_le hs
    have h3 := (hz.conv hn he hs0.le).2
    rw [h0] at h3
    have h4 : 4 ≤ s * μ := by rwa [div_le_iff₀ hμ] at hs
    have h5 := (abs_le.1 hq).1
    have h6 : 1 ≤ ‖(z s).1‖ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (z s).1]
  rcases abs_cases σ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hσ
    exact key h1 he (by rw [h2]; exact ha) (by rw [h2]; exact hq) σ hσ
  · rw [h] at hσ
    have := key h1.rev (fun σ => by simpa using he (-σ)) (by simp [h2, ha])
      (by simpa [h2] using hq) (-σ) hσ
    simpa using this

/-! ## Basic properties of `X_n` -/

/-- The integrand -/
lemma Xr_int_zero (hn : Nic r₀ μ M n) (hμ : 0 < μ) (hr : r₀ < 1) {h : E3 → ℝ}
    (h0 : ∀ x, r₀ ≤ ‖x‖ → h x = 0) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {σ : ℝ}
    (hσ : 4 / μ ≤ |σ|) : h (traj n (a, b) σ).1 * ‖(traj n (a, b) σ).2‖ = 0 := by
  rw [h0 _ (hr.le.trans (escape hn hμ hr ha hb hσ)), zero_mul]

lemma Xr_hcs (hn : Nic r₀ μ M n) (hμ : 0 < μ) (hr : r₀ < 1) {h : E3 → ℝ}
    (h0 : ∀ x, r₀ ≤ ‖x‖ → h x = 0) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    HasCompactSupport fun σ => h (traj n (a, b) σ).1 * ‖(traj n (a, b) σ).2‖ :=
  HasCompactSupport.intro (isCompact_Icc (a := -(4 / μ)) (b := 4 / μ)) fun σ hσ =>
    Xr_int_zero hn hμ hr h0 ha hb (by
      by_contra hc
      push Not at hc
      exact hσ ⟨(abs_lt.1 hc).1.le, (abs_lt.1 hc).2.le⟩)

lemma Xr_integrable (hn : Nic r₀ μ M n) (hμ : 0 < μ) (hr : r₀ < 1) {h : E3 → ℝ} (hc : Continuous h)
    (h0 : ∀ x, r₀ ≤ ‖x‖ → h x = 0) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Integrable fun σ => h (traj n (a, b) σ).1 * ‖(traj n (a, b) σ).2‖ := by
  have hz := (traj_spec hn (a, b)).1.cont
  exact ((hc.comp hz.fst).mul hz.snd.norm).integrable_of_hasCompactSupport (Xr_hcs hn hμ hr h0 ha hb)

/-- Integration only over `[−S, S]`, with `S ≥ 4/μ` -/
lemma Xr_eq_interval (hn : Nic r₀ μ M n) (hμ : 0 < μ) (hr : r₀ < 1) {h : E3 → ℝ}
    (h0 : ∀ x, r₀ ≤ ‖x‖ → h x = 0) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {S : ℝ}
    (hS : 4 / μ ≤ S) :
    Xr n h a b = ∫ σ in Ioc (-S) S, h (traj n (a, b) σ).1 * ‖(traj n (a, b) σ).2‖ := by
  rw [Xr, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro σ hσ
  refine Xr_int_zero hn hμ hr h0 ha hb ?_
  by_contra hc
  push Not at hc
  have := abs_lt.1 (hc.trans_le hS)
  exact hσ ⟨this.1, this.2.le⟩

lemma Xr_add (hn : Nic r₀ μ M n) (hμ : 0 < μ) (hr : r₀ < 1) {h h' : E3 → ℝ} (hc : Continuous h)
    (h0 : ∀ x, r₀ ≤ ‖x‖ → h x = 0) (hc' : Continuous h') (h0' : ∀ x, r₀ ≤ ‖x‖ → h' x = 0)
    {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Xr n (fun x => h x + h' x) a b = Xr n h a b + Xr n h' a b := by
  rw [Xr, Xr, Xr, ← integral_add (Xr_integrable hn hμ hr hc h0 ha hb)
    (Xr_integrable hn hμ hr hc' h0' ha hb)]
  simp_rw [add_mul]

lemma Xr_smul (h : E3 → ℝ) (c : ℝ) (a b : E3) :
    Xr n (fun x => c * h x) a b = c * Xr n h a b := by
  rw [Xr, Xr, ← integral_const_mul]; simp_rw [mul_assoc]

lemma Xr_le (hn : Nic r₀ μ M n) (hμ : 0 < μ) (hr : r₀ < 1) {h : E3 → ℝ}
    (h0 : ∀ x, r₀ ≤ ‖x‖ → h x = 0) {A : ℝ} (hA : ∀ x, |h x| ≤ A) {a b : E3} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) : |Xr n h a b| ≤ 8 / μ * M * A := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have hM : 0 < M := (hn.pos 0).trans_le (hn.le 0)
  have hS : 0 < 4 / μ := by positivity
  rw [Xr_eq_interval hn hμ hr h0 ha hb le_rfl]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (-(4 / μ)) (4 / μ))
    (f := fun σ => h (traj n (a, b) σ).1 * ‖(traj n (a, b) σ).2‖) (C := A * M)
    (by simp) (fun σ _ => by
      rw [norm_mul, norm_norm, Real.norm_eq_abs, traj_energy hn hr ha hb]
      exact mul_le_mul (hA _) (hn.le _) (hn.pos _).le hA0)
  rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le (by linarith)] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- Moving the starting point along the ray does not change the integral -/
lemma Xr_shift (hn : Nic r₀ μ M n) (h : E3 → ℝ) (a b : E3) (s : ℝ) :
    Xr n h (traj n (a, b) s).1 (traj n (a, b) s).2 = Xr n h a b := by
  have h1 := (traj_spec hn (a, b)).1.shift s
  have h2 := traj_eq hn h1
  simp only [zero_add] at h2
  rw [Xr, Xr, show ((traj n (a, b) s).1, (traj n (a, b) s).2) = traj n (a, b) s from rfl, h2]
  exact integral_add_right_eq_self (fun σ => h (traj n (a, b) σ).1 * ‖(traj n (a, b) σ).2‖) s

/-- A straight line that does not enter `B_{r₀}` is a trajectory -/
lemma line_traj (hn : Nic r₀ μ M n) {a b : E3} (h : ∀ σ : ℝ, r₀ < ‖a + σ • b‖) :
    IsTraj n fun σ => (a + σ • b, b) := by
  intro σ
  have h1 : HasDerivAt (fun σ : ℝ => a + σ • b) b σ := by
    simpa using ((hasDerivAt_id σ).smul_const b).const_add a
  refine (h1.prodMk (hasDerivAt_const σ b)).congr_deriv ?_
  simp only [fld]
  rw [GF_zero hn (h σ)]

/-- **The integral along any ray is either zero or equal to the integral along a ray in `𝒫`** -/
theorem Xr_eq_P (hn : Nic r₀ μ M n) (hμ : 0 < μ) (hr0 : 0 ≤ r₀) (hr : r₀ < 1) {h : E3 → ℝ}
    (h0 : ∀ x, r₀ ≤ ‖x‖ → h x = 0) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Xr n h a b = 0 ∨ ∃ β ∈ Pset r₀, Xr n h a b = Xr n h β.1 (wm β) := by
  set z := traj n (a, b) with hz
  obtain ⟨hT, hz0⟩ := traj_spec hn (a, b)
  rw [← hz] at hT hz0
  have he : ∀ σ, ‖(z σ).2‖ = n (z σ).1 := traj_energy hn hr ha hb
  by_cases hm : ∃ s, ‖(z s).1‖ < r₀
  swap
  · left
    push Not at hm
    rw [Xr, ← hz]
    simp [h0 _ (hm _)]
  right
  obtain ⟨s, hs⟩ := hm
  -- the last time before `s` on the unit sphere
  have hc1 : Continuous fun σ => ‖(z σ).1‖ := hT.cont.fst.norm
  have hS0 : 0 < 4 / μ := by positivity
  have hsS : -(4 / μ) ≤ s := by
    by_contra hc
    push Not at hc
    have := escape hn hμ hr ha hb (σ := s) (by rw [abs_of_neg (by linarith)]; linarith)
    rw [← hz] at this
    linarith
  set A := {σ ∈ Icc (-(4 / μ)) s | 1 ≤ ‖(z σ).1‖} with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_le continuous_const hc1)
  have hAn : A.Nonempty := ⟨-(4 / μ), ⟨le_rfl, hsS⟩,
    escape hn hμ hr ha hb (by rw [abs_neg, abs_of_pos hS0])⟩
  obtain ⟨τ, hτ, hmax⟩ := hAc.exists_isMaxOn hAn continuousOn_id
  have hτs : τ < s := hτ.1.2.lt_of_ne fun h => by
    have := hτ.2; rw [h] at this; linarith
  have hlt : ∀ σ ∈ Ioc τ s, ‖(z σ).1‖ < 1 := fun σ hσ => by
    by_contra hc
    push Not at hc
    have h9 : σ ≤ τ := hmax (show σ ∈ A from ⟨⟨hτ.1.1.trans hσ.1.le, hσ.2⟩, hc⟩)
    exact absurd hσ.1 (not_lt.2 h9)
  have hτ1 : ‖(z τ).1‖ = 1 := by
    refine le_antisymm ?_ hτ.2
    have hcl : τ ∈ closure (Ioc τ s) := by
      rw [closure_Ioc hτs.ne]; exact left_mem_Icc.2 hτs.le
    exact closure_minimal (fun σ hσ => (hlt σ hσ).le) (isClosed_le hc1 continuous_const) hcl
  have hp1 : ‖(z τ).2‖ = 1 := by rw [he, hn.one _ (by rw [hτ1]; exact hr.le)]
  set a' := (z τ).1 with ha'
  set b' := (z τ).2 with hb'
  -- pointing inward
  have hin : ⟪a', b'⟫ < 0 := by
    by_contra hc
    push Not at hc
    have h1 := (hT.shift τ).conv hn (fun σ => he _) (σ := s - τ) (by linarith) |>.2
    simp only [zero_add, sub_add_cancel] at h1
    rw [← ha', ← hb', hτ1] at h1
    have h2 : 0 ≤ (s - τ) * ⟪a', b'⟫ := mul_nonneg (by linarith) hc
    have h3 : 0 ≤ μ * (s - τ) ^ 2 := by positivity
    have h4 := norm_nonneg (z s).1
    nlinarith
  set ζ := b' - ⟪a', b'⟫ • a' with hζ
  have hζa : ⟪a', ζ⟫ = 0 := by
    rw [hζ, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hτ1]; ring
  have hζn : ‖ζ‖ ^ 2 = 1 - ⟪a', b'⟫ ^ 2 := by
    rw [hζ, norm_sub_sq_real, inner_smul_right, norm_smul, hτ1, hp1, real_inner_comm,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hsq : Real.sqrt (1 - ‖ζ‖ ^ 2) = -⟪a', b'⟫ := by
    rw [hζn, sub_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_neg hin]
  have hwm : wm (a', ζ) = b' := by
    show ζ - Real.sqrt (1 - ‖ζ‖ ^ 2) • a' = b'
    rw [hsq, hζ, neg_smul]; abel
  have hζr : ‖ζ‖ ≤ r₀ := by
    by_contra hc
    push Not at hc
    have hline : ∀ σ : ℝ, r₀ < ‖a' + σ • b'‖ := fun σ => by
      have e1 : ⟪ζ, a' + σ • b'⟫ = ‖ζ‖ ^ 2 * σ := by
        rw [inner_add_right, inner_smul_right, real_inner_comm, hζa]
        have : ⟪ζ, b'⟫ = ‖ζ‖ ^ 2 := by
          have h5 : b' = ζ + ⟪a', b'⟫ • a' := by rw [hζ]; abel
          conv_lhs => rw [h5]
          rw [inner_add_right, inner_smul_right, real_inner_comm a' ζ, hζa,
            real_inner_self_eq_norm_sq]; ring
        rw [this]; ring
      -- the distance to the line is `|ζ|`
      have e2 : ‖a' + σ • b'‖ ^ 2 = 1 + 2 * σ * ⟪a', b'⟫ + σ ^ 2 := by
        rw [norm_add_sq_real, inner_smul_right, norm_smul, hτ1, hp1, Real.norm_eq_abs, mul_one, sq_abs]
        ring
      have e3 : ‖ζ‖ ^ 2 ≤ ‖a' + σ • b'‖ ^ 2 := by
        rw [e2, hζn]; nlinarith [sq_nonneg (σ + ⟪a', b'⟫)]
      exact hc.trans_le (abs_le_of_sq_le_sq' e3 (norm_nonneg _)).2
    have h6 := traj_unique hn (line_traj hn hline) (hT.shift τ) (s := 0) (by simp [ha', hb'])
    have h7 := congrFun h6 (s - τ)
    simp only [sub_add_cancel] at h7
    have h8 := hline (s - τ)
    rw [show a' + (s - τ) • b' = (z s).1 from by rw [← h7]] at h8
    linarith
  refine ⟨(a', ζ), ⟨hτ1, hζa, hζr.trans (by linarith)⟩, ?_⟩
  rw [hwm]
  exact (Xr_shift hn h a b τ).symm

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.Xr_eq_P
#print axioms PaperVerify.IM3.Xr_le
