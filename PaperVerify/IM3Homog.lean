import PaperVerify.IM3Defs
import PaperVerify.IM8SphHarm
import PaperVerify.PDE.Laplace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Completeness of spherical harmonics (used for lem:far)

`SH l`: functions `p : ℝ³ → ℝ` that are smooth, homogeneous of degree `l` (`p(tx) = t^l p(x)` for all real `t`)
and harmonic.
* `homog_mem_Q`: every smooth homogeneous function of degree `m` is a finite sum of functions `|x|^{2i} h`
  with `h ∈ SH (m−2i)` (by induction on `m`: `Δ` is surjective on such sums);
* **`SH_dense`**: the restrictions of `SH l` (all `l`) to `S²` span a dense subspace of `C(S²)`
  (Stone–Weierstrass).
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian
open PaperVerify.PDE
open scoped ContDiff

namespace PaperVerify.IM3

/-- Smooth and homogeneous of degree `m` -/
def Hom (m : ℕ) (p : E3 → ℝ) : Prop := ContDiff ℝ ∞ p ∧ ∀ (t : ℝ) x, p (t • x) = t ^ m * p x

/-- Solid spherical harmonics -/
def SH (l : ℕ) (p : E3 → ℝ) : Prop := Hom l p ∧ ∀ x, Δ p x = 0

lemma Hom.c2 {m : ℕ} {p : E3 → ℝ} (h : Hom m p) : ContDiff ℝ 2 p := by
  exact_mod_cast contDiff_infty.1 h.1 2

/-- Euler's identity -/
lemma Hom.euler {m : ℕ} {p : E3 → ℝ} (h : Hom m p) (x : E3) : fderiv ℝ p x x = m * p x := by
  have h1 : HasDerivAt (fun t : ℝ => p (t • x)) (fderiv ℝ p x x) 1 := by
    have h2 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have h3 : HasFDerivAt p (fderiv ℝ p x) ((1 : ℝ) • x) := by
      rw [one_smul]; exact (h.c2.differentiable (by norm_num) x).hasFDerivAt
    exact h3.comp_hasDerivAt 1 h2
  have h4 : HasDerivAt (fun t : ℝ => p (t • x)) (m * p x) 1 := by
    simp_rw [h.2]
    simpa using (hasDerivAt_pow m (1 : ℝ)).mul_const (p x)
  exact h1.unique h4

lemma laplacian_smul_arg {p : E3 → ℝ} (hp : ContDiff ℝ 2 p) (t : ℝ) (x : E3) :
    Δ (fun y => p (t • y)) x = t ^ 2 * Δ p (t • x) := by
  have h1 : ∀ y, fderiv ℝ (fun y => p (t • y)) y = t • fderiv ℝ p (t • y) := fun y => by
    have := fderiv_comp_smul (𝕜 := ℝ) (f := p) (c := t) (x := y)
    simpa using this
  rw [laplacian_eq_sum, laplacian_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : fderiv ℝ (fun y => p (t • y)) = fun y => t • fderiv ℝ p (t • y) := funext h1
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ p (t • y)) x :=
    (((hp.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) (t • x)).comp x
      (differentiableAt_id.const_smul t)
  rw [h2, fderiv_fun_const_smul hd]
  have h3 := fderiv_comp_smul (𝕜 := ℝ) (f := fderiv ℝ p) (c := t) (x := x)
  rw [show (fun y => fderiv ℝ p (t • y)) = fun y => fderiv ℝ p (t • y) from rfl] at h3
  rw [h3]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma laplacian_smooth {p : E3 → ℝ} (hp : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (Δ p) := by
  have e : Δ p = fun x => ∑ i, fderiv ℝ (fderiv ℝ p) x (bas E3 i) (bas E3 i) :=
    funext fun x => laplacian_eq_sum p x
  rw [e]
  have h1 : ContDiff ℝ ∞ (fderiv ℝ p) := hp.fderiv_right (by exact_mod_cast le_top)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ p)) := h1.fderiv_right (by exact_mod_cast le_top)
  exact ContDiff.sum fun i _ => (h2.clm_apply contDiff_const).clm_apply contDiff_const

lemma Hom.lap {m : ℕ} {p : E3 → ℝ} (h : Hom (m + 2) p) : Hom m (Δ p) := by
  refine ⟨laplacian_smooth h.1, fun t x => ?_⟩
  have key : ∀ s : ℝ, s ≠ 0 → Δ p (s • x) = s ^ m * Δ p x := fun s hs => by
    have h1 := laplacian_smul_arg h.c2 s x
    have h2 : (fun y => p (s • y)) = fun y => s ^ (m + 2) • p y := funext fun y => h.2 s y
    rw [h2] at h1
    have h3 : Δ (fun y => s ^ (m + 2) • p y) x = s ^ (m + 2) • Δ p x :=
      laplacian_smul (s ^ (m + 2)) h.c2.contDiffAt
    rw [h3, smul_eq_mul, pow_add] at h1
    have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    exact mul_left_cancel₀ hs2 (by rw [← h1]; ring)
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    -- continuity
    have c1 : Continuous fun s : ℝ => Δ p (s • x) :=
      (laplacian_smooth h.1).continuous.comp (by fun_prop)
    have c2 : Continuous fun s : ℝ => s ^ m * Δ p x := by fun_prop
    have h1 : (fun s : ℝ => Δ p (s • x)) =ᶠ[𝓝[≠] 0] fun s => s ^ m * Δ p x := by
      filter_upwards [self_mem_nhdsWithin] with s hs using key s hs
    exact tendsto_nhds_unique ((c1.tendsto 0).mono_left nhdsWithin_le_nhds)
      (((c2.tendsto 0).mono_left nhdsWithin_le_nhds).congr' h1.symm)
  · exact key t ht

lemma Hom.lap_low {m : ℕ} (hm : m < 2) {p : E3 → ℝ} (h : Hom m p) (x : E3) : Δ p x = 0 := by
  have c1 : Continuous fun s : ℝ => s ^ (2 - m) * Δ p (s • x) :=
    (by fun_prop : Continuous fun s : ℝ => s ^ (2 - m)).mul
      ((laplacian_smooth h.1).continuous.comp (by fun_prop))
  have h1 : (fun s : ℝ => s ^ (2 - m) * Δ p (s • x)) =ᶠ[𝓝[≠] 0] fun _ => Δ p x := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 0 := hs
    have h1 := laplacian_smul_arg h.c2 s x
    have h2 : (fun y => p (s • y)) = fun y => s ^ m • p y := funext fun y => h.2 s y
    rw [h2] at h1
    have h3 : Δ (fun y => s ^ m • p y) x = s ^ m • Δ p x :=
      laplacian_smul (s ^ m) h.c2.contDiffAt
    rw [h3, smul_eq_mul] at h1
    have e : s ^ 2 = s ^ m * s ^ (2 - m) := by rw [← pow_add]; congr 1; omega
    rw [e, mul_assoc] at h1
    exact (mul_left_cancel₀ (pow_ne_zero m hs') h1).symm
  have h2 := tendsto_nhds_unique ((c1.tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' h1.symm)
  rw [← h2, zero_pow (by omega), zero_mul]

/-! ## Multiplication by `|x|²` -/

lemma hom_nsq : Hom 2 (fun x : E3 => ‖x‖ ^ 2) :=
  ⟨contDiff_id.norm_sq ℝ, fun t x => by
    show ‖t • x‖ ^ 2 = t ^ 2 * ‖x‖ ^ 2
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]⟩

lemma Hom.mul {m m' : ℕ} {p q : E3 → ℝ} (h : Hom m p) (h' : Hom m' q) :
    Hom (m + m') (fun x => p x * q x) :=
  ⟨h.1.mul h'.1, fun t x => by
    show p (t • x) * q (t • x) = t ^ (m + m') * (p x * q x)
    rw [h.2, h'.2, pow_add]; ring⟩

lemma laplacian_nsq (x : E3) : Δ (fun x : E3 => ‖x‖ ^ 2) x = 6 := by
  have h1 : fderiv ℝ (fun x : E3 => ‖x‖ ^ 2) = fun x => (2 : ℝ) • innerSL ℝ x := by
    funext y
    have := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.fderiv
    rw [this]; ext v; simp
  have h2 : ∀ y, fderiv ℝ (fun x : E3 => (2 : ℝ) • innerSL ℝ x) y = (2 : ℝ) • innerSL ℝ := fun y =>
    ((2 : ℝ) • (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ)).hasFDerivAt.fderiv
  rw [laplacian_eq_sum]
  simp_rw [h1, h2]
  have h3 : ∀ i, ((2 : ℝ) • (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ)) (bas E3 i) (bas E3 i) = 2 := fun i => by
    have : ‖bas E3 i‖ = 1 := (bas E3).orthonormal.1 i
    simp [this]
  simp_rw [h3]
  simp [PaperVerify.IM8.E3]
  norm_num

/-- `Δ(|x|² q) = |x|² Δq + (4m+6) q` for `q` homogeneous of degree `m` -/
lemma Hom.lap_nsq_mul {m : ℕ} {q : E3 → ℝ} (h : Hom m q) (x : E3) :
    Δ (fun x => ‖x‖ ^ 2 * q x) x = ‖x‖ ^ 2 * Δ q x + (4 * m + 6) * q x := by
  rw [laplacian_mul (Eventually.of_forall fun y => hom_nsq.c2.contDiffAt)
    (Eventually.of_forall fun y => h.c2.contDiffAt), laplacian_nsq]
  have h1 : ∀ v, fderiv ℝ (fun x : E3 => ‖x‖ ^ 2) x v = 2 * ⟪x, v⟫_ℝ := fun v => by
    rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv]; simp
  have h2 : ∑ i, ⟪x, bas E3 i⟫_ℝ * fderiv ℝ q x (bas E3 i) = m * q x := by
    rw [← h.euler x]
    conv_rhs => rw [← (bas E3).sum_repr x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply, real_inner_comm]
    simp [(bas E3).sum_repr]
  simp_rw [h1]
  have h3 : ∑ i, 2 * ⟪x, bas E3 i⟫_ℝ * fderiv ℝ q x (bas E3 i) = 2 * (m * q x) := by
    rw [← h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3]; ring

/-- `|x|^{2i} h` -/
noncomputable def pw (i : ℕ) (h : E3 → ℝ) : E3 → ℝ := fun x => (‖x‖ ^ 2) ^ i * h x

lemma pw_zero (h : E3 → ℝ) : pw 0 h = h := by funext x; simp [pw]

lemma pw_hom {l : ℕ} {h : E3 → ℝ} (hh : SH l h) : ∀ i, Hom (l + 2 * i) (pw i h)
  | 0 => by rw [pw_zero]; exact hh.1
  | i + 1 => by
    have := hom_nsq.mul (pw_hom hh i)
    rw [show l + 2 * (i + 1) = 2 + (l + 2 * i) by ring]
    have e : pw (i + 1) h = fun x => ‖x‖ ^ 2 * pw i h x := by
      funext x; simp only [pw, pow_succ]; ring
    rw [e]; exact this

/-- `Δ(|x|^{2(i+1)} h) = c |x|^{2i} h` with `c > 0` -/
lemma pw_lap {l : ℕ} {h : E3 → ℝ} (hh : SH l h) (i : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, Δ (pw (i + 1) h) x = c * pw i h x := by
  have e : ∀ i, pw (i + 1) h = fun x => ‖x‖ ^ 2 * pw i h x := fun i => by
    funext x; simp only [pw, pow_succ]; ring
  induction i with
  | zero =>
    refine ⟨4 * l + 6, by positivity, fun x => ?_⟩
    rw [e 0, (pw_hom hh 0).lap_nsq_mul]
    have : pw 0 h = h := by funext y; simp [pw]
    rw [this, hh.2]; push_cast; ring
  | succ i ih =>
    obtain ⟨c, hc, H⟩ := ih
    refine ⟨c + (4 * ((l + 2 * (i + 1) : ℕ) : ℝ) + 6), by positivity, fun x => ?_⟩
    rw [e (i + 1), (pw_hom hh (i + 1)).lap_nsq_mul, H, e i]; ring

/-- The span of the functions `|x|^{2i} h` (`h ∈ SH j`, `j + 2i = m`) -/
def Q (m : ℕ) : Submodule ℝ (E3 → ℝ) :=
  Submodule.span ℝ {g | ∃ (i j : ℕ) (h : E3 → ℝ), SH j h ∧ j + 2 * i = m ∧ g = pw i h}

lemma Hom.add {m : ℕ} {p q : E3 → ℝ} (h : Hom m p) (h' : Hom m q) : Hom m (p + q) :=
  ⟨h.1.add h'.1, fun t x => by simp only [Pi.add_apply]; rw [h.2, h'.2]; ring⟩

lemma Hom.smul {m : ℕ} {p : E3 → ℝ} (h : Hom m p) (c : ℝ) : Hom m (c • p) :=
  ⟨contDiff_const.smul h.1, fun t x => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2]; ring⟩

lemma Q_hom {m : ℕ} {g : E3 → ℝ} (hg : g ∈ Q m) : Hom m g := by
  induction hg using Submodule.span_induction with
  | mem g hg => obtain ⟨i, j, h, hh, e, rfl⟩ := hg; exact e ▸ pw_hom hh i
  | zero => exact ⟨contDiff_const, fun t x => by simp⟩
  | add p q _ _ h1 h2 => exact h1.add h2
  | smul c p _ h1 => exact h1.smul c

/-- `Δ : Q (m+2) → Q m` is surjective -/
lemma Q_lap_surj {m : ℕ} {g : E3 → ℝ} (hg : g ∈ Q m) : ∃ q ∈ Q (m + 2), ∀ x, Δ q x = g x := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, j, h, hh, e, rfl⟩ := hg
    obtain ⟨c, hc, H⟩ := pw_lap hh i
    refine ⟨c⁻¹ • pw (i + 1) h, Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨i + 1, j, h, hh, by omega, rfl⟩), fun x => ?_⟩
    rw [laplacian_smul c⁻¹ (pw_hom hh (i + 1)).c2.contDiffAt, H, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc.ne', one_mul]
  | zero => exact ⟨0, Submodule.zero_mem _, fun x => by
      show Δ (fun _ : E3 => (0 : ℝ)) x = 0
      rw [laplacian_const]; rfl⟩
  | add p q _ _ h1 h2 =>
    obtain ⟨a, ha, Ha⟩ := h1
    obtain ⟨b, hb, Hb⟩ := h2
    exact ⟨a + b, Submodule.add_mem _ ha hb, fun x => by
      rw [(Q_hom ha).c2.contDiffAt.laplacian_add (Q_hom hb).c2.contDiffAt, Ha, Hb]; rfl⟩
  | smul c p _ h1 =>
    obtain ⟨a, ha, Ha⟩ := h1
    exact ⟨c • a, Submodule.smul_mem _ _ ha, fun x => by
      rw [laplacian_smul c (Q_hom ha).c2.contDiffAt, Ha]; rfl⟩

/-- **Decomposition**: smooth homogeneous functions belong to `Q` -/
theorem homog_mem_Q (m : ℕ) : ∀ p : E3 → ℝ, Hom m p → p ∈ Q m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p hp
    have base : ∀ q : E3 → ℝ, SH m q → q ∈ Q m := fun q hq =>
      Submodule.subset_span ⟨0, m, q, hq, by ring, by funext x; simp [pw]⟩
    rcases lt_or_ge m 2 with hm | hm
    · exact base p ⟨hp, hp.lap_low hm⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      obtain ⟨q, hq, Hq⟩ := Q_lap_surj (ih m' (by omega) (Δ p) hp.lap)
      have hq' := Q_hom hq
      have h1 : SH (m' + 2) (p + (-1 : ℝ) • q) := by
        refine ⟨hp.add (hq'.smul _), fun x => ?_⟩
        rw [hp.c2.contDiffAt.laplacian_add (hq'.smul _).c2.contDiffAt,
          laplacian_smul (-1 : ℝ) hq'.c2.contDiffAt, Hq]
        simp
      have h2 : p = (p + (-1 : ℝ) • q) + q := by funext x; simp
      rw [h2]
      exact Submodule.add_mem _ (base _ h1) hq

/-! ## Density -/

/-- The restriction to `S²` -/
noncomputable def res (p : E3 → ℝ) : S2 → ℝ := fun ζ => p ζ

/-- The span of the restrictions of `SH` -/
def SHspan : Submodule ℝ (S2 → ℝ) := Submodule.span ℝ {g | ∃ (l : ℕ) (p : E3 → ℝ), SH l p ∧ g = res p}

lemma res_hom_mem {m : ℕ} {p : E3 → ℝ} (hp : Hom m p) : res p ∈ SHspan := by
  have h := homog_mem_Q m p hp
  induction h using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, j, h, hh, e, rfl⟩ := hg
    refine Submodule.subset_span ⟨j, h, hh, ?_⟩
    funext ζ
    have : ‖(ζ : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 ζ.2
    simp [res, pw, this]
  | zero => exact Submodule.zero_mem _
  | add p q _ _ h1 h2 =>
    exact Submodule.add_mem _ (h1 (Q_hom ‹_›)) (h2 (Q_hom ‹_›))
  | smul c p _ h1 => exact Submodule.smul_mem _ c (h1 (Q_hom ‹_›))

/-- The span of the restrictions of homogeneous functions -/
def HomSpan : Submodule ℝ (S2 → ℝ) := Submodule.span ℝ {g | ∃ (m : ℕ) (p : E3 → ℝ), Hom m p ∧ g = res p}

lemma HomSpan_le : HomSpan ≤ SHspan :=
  Submodule.span_le.2 fun _ ⟨_, _, hp, e⟩ => e ▸ res_hom_mem hp

lemma HomSpan_mul {f g : S2 → ℝ} (hf : f ∈ HomSpan) (hg : g ∈ HomSpan) : f * g ∈ HomSpan := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, p, hp, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨m', q, hq, rfl⟩ := hg
      exact Submodule.subset_span ⟨m + m', _, hp.mul hq, rfl⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul c a _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul c a _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h1

/-- The subalgebra of `C(S²)` -/
noncomputable def Alg : Subalgebra ℝ C(S2, ℝ) where
  carrier := {f | (f : S2 → ℝ) ∈ HomSpan}
  mul_mem' := fun {a b} ha hb => by
    show ((a : S2 → ℝ) * (b : S2 → ℝ)) ∈ HomSpan
    exact HomSpan_mul ha hb
  add_mem' := fun {a b} ha hb => by
    show ((a : S2 → ℝ) + (b : S2 → ℝ)) ∈ HomSpan
    exact HomSpan.add_mem ha hb
  algebraMap_mem' := fun c => by
    refine Submodule.subset_span ⟨0, fun _ => c, ⟨contDiff_const, fun t x => by simp⟩, ?_⟩
    funext ζ; rfl

lemma Alg_sep : (Alg).SeparatesPoints := by
  intro ζ ζ' hne
  have h1 : (ζ : E3) - ζ' ≠ 0 := sub_ne_zero.2 fun h => hne (Subtype.ext h)
  set v : E3 := (ζ : E3) - ζ'
  have hc : Continuous fun η : S2 => ⟪v, (η : E3)⟫_ℝ := continuous_const.inner continuous_subtype_val
  let G : C(S2, ℝ) := ⟨_, hc⟩
  suffices hG : (G : S2 → ℝ) ∈ HomSpan by
    refine ⟨G, ⟨G, hG, rfl⟩, ?_⟩
    intro h
    have h2 : ⟪v, v⟫_ℝ = 0 := by
      have h3 : ⟪v, (ζ : E3)⟫_ℝ = ⟪v, (ζ' : E3)⟫_ℝ := h
      show ⟪v, (ζ : E3) - ζ'⟫_ℝ = 0
      rw [inner_sub_right, h3, sub_self]
    exact h1 (inner_self_eq_zero.1 h2)
  refine Submodule.subset_span ⟨1, fun x => ⟪v, x⟫_ℝ, ⟨contDiff_const.inner ℝ contDiff_id, ?_⟩, rfl⟩
  intro t x
  show ⟪v, t • x⟫_ℝ = t ^ 1 * ⟪v, x⟫_ℝ
  rw [real_inner_smul_right, pow_one]

/-- **The restrictions of `SH` are dense in `C(S²)`** -/
theorem SH_dense {f : S2 → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ SHspan, Continuous g ∧ ∀ ζ, |g ζ - f ζ| < ε := by
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    Alg Alg_sep f hf ε hε
  have hg2 : ((g : C(S2, ℝ)) : S2 → ℝ) ∈ HomSpan := g.2
  exact ⟨((g : C(S2, ℝ)) : S2 → ℝ), HomSpan_le hg2, (g : C(S2, ℝ)).continuous, fun ζ => by
    have := hg ζ; rwa [Real.norm_eq_abs] at this⟩

end PaperVerify.IM3

#print axioms PaperVerify.IM3.SH_dense
