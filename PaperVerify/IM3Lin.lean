import PaperVerify.IM3Ray
import PaperVerify.IM3Calc
import PaperVerify.IM3Interp
import PaperVerify.ODE.CkBound
import PaperVerify.ODE.Ck
import PaperVerify.Travel.RayBound

/-!
# Proposition 4.10 (prop:lin), conditional version

`Xt n h (a,b)` is `X_n h` along the ray through `a/|a|` in the direction `b/|b|`; it is smooth near `S² × S²`.

* `Gx_bound`: `‖X_n h‖_{C^N} ≤ C‖h‖_{C^N}`, where `C` depends only on the class and `N` (no loss of
  derivatives, and caustics play no role);
* hypothesis `StripUnif 𝒩 Ns` (cor:stripunif of the paper): `‖h‖_{L²(Ω)} ≤ C ‖X_n h‖_{C^{Ns+1}}`, where the
  right-hand side is the supremum on `S² × S²` of the derivatives of `Xt` up to order `Ns+1`. It controls the
  `H^{Ns+1}(𝒫)` norm of the paper, so the hypothesis follows from the corollary in the paper;
* **`lin_of`**: `StripUnif ⇒ Lin 𝒩 XP Ns`, with `XP n₁ n₂ = sup_𝒫 |X₁f|`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-! ## Tools for derivatives -/

section Tools

variable {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma iter_clm (L : G →L[ℝ] H) {f : E → G} (hf : ContDiff ℝ ∞ f) (i : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ i (fun x => L (f x)) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ i f x‖ := by
  have := L.iteratedFDeriv_comp_left (hf.contDiffAt (x := x)) (i := i) (by exact_mod_cast le_top)
  rw [show (fun x => L (f x)) = L ∘ f from rfl, this]
  exact L.norm_compContinuousMultilinearMap_le _

/-- Leibniz -/
lemma iter_smul {c : E → ℝ} {f : E → G} (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) {K : ℕ}
    {A B : ℝ} {x : E} (hA : ∀ i ≤ K, ‖iteratedFDeriv ℝ i c x‖ ≤ A)
    (hB : ∀ i ≤ K, ‖iteratedFDeriv ℝ i f x‖ ≤ B) {i : ℕ} (hi : i ≤ K) :
    ‖iteratedFDeriv ℝ i (fun x => c x • f x) x‖ ≤ 2 ^ K * (A * B) := by
  have hA0 := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_smul_le (𝕜 := ℝ) hc hf x (n := i) (by exact_mod_cast le_top)).trans ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j c x‖ *
        ‖iteratedFDeriv ℝ (i - j) f x‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul (hA j (hj'.trans hi)) (hB _ ((Nat.sub_le _ _).trans hi)) (norm_nonneg _) hA0
    _ = 2 ^ i * (A * B) := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose i
    _ ≤ 2 ^ K * (A * B) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hA0 hB0)
        exact pow_le_pow_right₀ (by norm_num) hi

/-- Composition -/
lemma iter_comp {g : G → H} {f : E → G} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) {K : ℕ}
    {C D : ℝ} (hD : 1 ≤ D) {x : E} (hC : ∀ i ≤ K, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C)
    (hB : ∀ i, 1 ≤ i → i ≤ K → ‖iteratedFDeriv ℝ i f x‖ ≤ D) {i : ℕ} (hi : i ≤ K) :
    ‖iteratedFDeriv ℝ i (fun x => g (f x)) x‖ ≤ K.factorial * C * D ^ K := by
  have hC0 := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  have h := norm_iteratedFDeriv_comp_le hg hf (n := i) (by exact_mod_cast le_top) x (C := C) (D := D)
    (fun j hj => hC j (hj.trans hi))
    (fun j h1 h2 => (hB j h1 (h2.trans hi)).trans (le_self_pow₀ hD (by omega)))
  refine h.trans ?_
  have h1 : (i.factorial : ℝ) ≤ K.factorial := by exact_mod_cast Nat.factorial_le hi
  have h2 : D ^ i ≤ D ^ K := pow_le_pow_right₀ hD hi
  have h3 : 0 ≤ D ^ i := by positivity
  gcongr

lemma cs_bound [FiniteDimensional ℝ E] {f : E → G} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (K : ℕ) : ∃ B, 0 ≤ B ∧ ∀ i ≤ K, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B :=
  ODE.exists_bound_iteratedFDeriv (hf.of_le (by exact_mod_cast le_top)) hs

end Tools

/-! ## Normalization -/

noncomputable def bp1 : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
noncomputable def bp2 : ContDiffBump (1 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- A cutoff near the sphere -/
noncomputable def chS (a : E3) : ℝ := bp1 (‖a‖ ^ 2)

/-- The smoothed `a/|a|` -/
noncomputable def m0 (a : E3) : E3 := (bp2 (‖a‖ ^ 2) * (Real.sqrt (‖a‖ ^ 2))⁻¹) • a

lemma chS_smooth : ContDiff ℝ ∞ chS := bp1.contDiff.comp (contDiff_norm_sq ℝ)

lemma chS_nonneg (a : E3) : 0 ≤ chS a := bp1.nonneg
lemma chS_le (a : E3) : chS a ≤ 1 := bp1.le_one

lemma chS_zero {a : E3} (ha : ¬ (1 / 2 < ‖a‖ ^ 2 ∧ ‖a‖ ^ 2 < 3 / 2)) : chS a = 0 := by
  refine bp1.zero_of_le_dist ?_
  rw [Real.dist_eq]
  show (1 : ℝ) / 2 ≤ _
  by_contra hc
  push Not at hc
  have := abs_lt.1 hc
  exact ha ⟨by linarith, by linarith⟩

lemma chS_one {a : E3} (h1 : 3 / 4 ≤ ‖a‖ ^ 2) (h2 : ‖a‖ ^ 2 ≤ 5 / 4) : chS a = 1 := by
  refine bp1.one_of_mem_closedBall ?_
  rw [mem_closedBall, Real.dist_eq]
  show _ ≤ (1 : ℝ) / 4
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma chS_hcs : HasCompactSupport chS := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) 2) fun a ha => chS_zero fun h => ?_
  have : 2 < ‖a‖ := by simpa using ha
  nlinarith

lemma m0_smooth : ContDiff ℝ ∞ m0 := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => bp2 t * (Real.sqrt t)⁻¹ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : 0 < t
    · exact bp2.contDiff.contDiffAt.mul ((Real.contDiffAt_sqrt ht.ne').inv (Real.sqrt_pos.2 ht).ne')
    · have : (fun t : ℝ => bp2 t * (Real.sqrt t)⁻¹) =ᶠ[𝓝 t] fun _ => 0 := by
        push Not at ht
        filter_upwards [Iio_mem_nhds (show t < 1 / 4 by linarith)] with s hs
        have : bp2 s = 0 := bp2.zero_of_le_dist (by
          rw [Real.dist_eq]
          show (3 : ℝ) / 4 ≤ _
          rw [mem_Iio] at hs
          rw [abs_of_neg (by linarith)]; linarith)
        rw [this, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq this
  exact (h1.comp (contDiff_norm_sq ℝ)).smul contDiff_id

lemma m0_hcs : HasCompactSupport m0 := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) 2) fun a ha => ?_
  have h2 : 2 < ‖a‖ := by simpa using ha
  have : bp2 (‖a‖ ^ 2) = 0 := bp2.zero_of_le_dist (by
    rw [Real.dist_eq]
    show (3 : ℝ) / 4 ≤ _
    rw [abs_of_nonneg (by nlinarith)]; nlinarith)
  rw [m0, this, zero_mul, zero_smul]

lemma m0_eq {a : E3} (ha : chS a ≠ 0) : m0 a = ‖a‖⁻¹ • a ∧ ‖(‖a‖⁻¹ • a)‖ = 1 := by
  have h : 1 / 2 < ‖a‖ ^ 2 ∧ ‖a‖ ^ 2 < 3 / 2 := by
    by_contra hc; exact ha (chS_zero hc)
  have h0 : ‖a‖ ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
  refine ⟨?_, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]⟩
  have : bp2 (‖a‖ ^ 2) = 1 := bp2.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq]
    show _ ≤ (1 : ℝ) / 2
    exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩)
  rw [m0, this, one_mul, Real.sqrt_sq (norm_nonneg a)]

/-! ## Uniform derivative bounds for the ray flow -/

abbrev E6 := E3 × E3
abbrev E7 := ℝ × E6

/-- `X_n h`, extended to `(E3∖0)²` homogeneously of degree zero -/
noncomputable def Xt (n h : E3 → ℝ) (q : E6) : ℝ := Xr n h (‖q.1‖⁻¹ • q.1) (‖q.2‖⁻¹ • q.2)

/-- `X_n h` after truncation -/
noncomputable def Gx (n h : E3 → ℝ) (q : E6) : ℝ := chS q.1 * chS q.2 * Xt n h q

section Flow

variable (𝒩 : CausticClass)

/-- The time length `S = 4/μ` -/
noncomputable def Tm : ℝ := 4 / 𝒩.μ

lemma Tm_pos : 0 < Tm 𝒩 := div_pos (by norm_num) 𝒩.μ_pos

/-- The radius in phase space -/
noncomputable def Rm : ℝ := 2 + |𝒩.M 0| * Tm 𝒩 + |𝒩.M 0|

lemma Rm_pos : 0 < Rm 𝒩 := by have := Tm_pos 𝒩; unfold Rm; positivity

noncomputable def cut : ContDiffBump (0 : E7) := ⟨Rm 𝒩, Rm 𝒩 + 1, Rm_pos 𝒩, by linarith⟩

/-- The cutoff coefficient `b(q)·s·S` -/
noncomputable def cfV (q : E7) : ℝ := cut 𝒩 q * (q.1 * Tm 𝒩)

lemma cfV_smooth : ContDiff ℝ ∞ (cfV 𝒩) := (cut 𝒩).contDiff.mul (contDiff_fst.mul contDiff_const)

lemma cfV_hcs : HasCompactSupport (cfV 𝒩) := (cut 𝒩).hasCompactSupport.mul_right

/-- The truncated vector field with the frozen parameter `s` -/
noncomputable def VV (n : E3 → ℝ) (q : E7) : E7 := cfV 𝒩 q • ((0, fld n q.2) : E7)

variable {𝒩}

lemma fld_smooth {n : E3 → ℝ} (hn : 𝒩.mem n) : ContDiff ℝ ∞ (fld n) :=
  contDiff_snd.prodMk ((GF_smooth hn.nic).comp contDiff_fst)

lemma VV_smooth {n : E3 → ℝ} (hn : 𝒩.mem n) : ContDiff ℝ ∞ (VV 𝒩 n) :=
  (cfV_smooth 𝒩).smul (contDiff_const.prodMk ((fld_smooth hn).comp contDiff_snd))

lemma VV_hcs (n : E3 → ℝ) : HasCompactSupport (VV 𝒩 n) := (cfV_hcs 𝒩).smul_right

lemma M_nonneg {n : E3 → ℝ} (hn : 𝒩.mem n) (j : ℕ) : 0 ≤ 𝒩.M j :=
  (norm_nonneg _).trans (hn.2.2.2.1 j 0 (Nat.zero_le _) 0)

/-- The derivatives of `n∇n` are uniformly bounded -/
lemma GF_bound {n : E3 → ℝ} (hn : 𝒩.mem n) (K : ℕ) {i : ℕ} (hi : i ≤ K) (x : E3) :
    ‖iteratedFDeriv ℝ i (GF n) x‖ ≤ 2 ^ K * (𝒩.M (K + 1) * 𝒩.M (K + 1)) := by
  have hg : ContDiff ℝ ∞ (∇ n) := (toDual ℝ E3).symm.toContinuousLinearEquiv.contDiff.comp
    (hn.1.fderiv_right (m := ∞) (by exact_mod_cast le_top))
  refine iter_smul (c := n) (f := ∇ n) hn.1 hg (K := K)
    (fun j hj => hn.2.2.2.1 (K + 1) j (by omega) x) (fun j hj => ?_) hi
  rw [Travel.norm_iteratedFDeriv_grad (K := j) (hn.1.of_le (by exact_mod_cast le_top)) x le_rfl]
  exact hn.2.2.2.1 (K + 1) (j + 1) (by omega) x

/-- The derivatives of `VV` are uniformly bounded -/
lemma VV_bound (𝒩 : CausticClass) (K : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, 𝒩.mem n → ∀ i ≤ K, ∀ q,
    ‖iteratedFDeriv ℝ i (VV 𝒩 n) q‖ ≤ B := by
  -- the fixed part `(0, cfV·p, 0)`
  set U : E7 → E7 := fun q => cfV 𝒩 q • ((0, (q.2.2, 0)) : E7) with hU
  have hUs : ContDiff ℝ ∞ U := (cfV_smooth 𝒩).smul
    (contDiff_const.prodMk ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const))
  obtain ⟨B₁, hB₁0, hB₁⟩ := cs_bound hUs (cfV_hcs 𝒩).smul_right K
  obtain ⟨B₂, hB₂0, hB₂⟩ := cs_bound (cfV_smooth 𝒩) (cfV_hcs 𝒩) K
  let ι : E3 →L[ℝ] E7 := (ContinuousLinearMap.inr ℝ ℝ E6).comp (ContinuousLinearMap.inr ℝ E3 E3)
  let π : E7 →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ E3 E3).comp (ContinuousLinearMap.snd ℝ ℝ E6)
  have hπ : ‖π‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_one₀ (ContinuousLinearMap.norm_fst_le ℝ E3 E3) (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ E6)
  set P := 2 ^ K * (𝒩.M (K + 1) * 𝒩.M (K + 1)) with hP
  refine ⟨B₁ + 2 ^ K * (B₂ * (‖ι‖ * |P|)), by positivity, fun n hn i hi q => ?_⟩
  set W : E7 → E7 := fun q => cfV 𝒩 q • ι (GF n (π q)) with hW
  have hGs : ContDiff ℝ ∞ fun q => GF n (π q) := (GF_smooth hn.nic).comp π.contDiff
  have hWs : ContDiff ℝ ∞ W := (cfV_smooth 𝒩).smul (ι.contDiff.comp hGs)
  have e : VV 𝒩 n = U + W := by
    funext q
    simp only [VV, hU, hW, Pi.add_apply, ← smul_add]
    congr 1
    simp [ι, π, fld]
  rw [e, iteratedFDeriv_add_apply (hUs.contDiffAt.of_le (by exact_mod_cast le_top))
    (hWs.contDiffAt.of_le (by exact_mod_cast le_top))]
  refine (norm_add_le _ _).trans (add_le_add (hB₁ i hi q) ?_)
  refine iter_smul (cfV_smooth 𝒩) (ι.contDiff.comp hGs) (fun j hj => hB₂ j hj q) (fun j hj => ?_) hi
  refine (iter_clm ι hGs j q).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((ODE.norm_iteratedFDeriv_comp_contraction (GF_smooth hn.nic) π hπ q
    (by exact_mod_cast le_top)).trans (GF_bound hn K hj _)).trans (le_abs_self _)

/-- The flow of `VV` -/
lemma flow_exists' {n : E3 → ℝ} (hn : 𝒩.mem n) : ∃ ψ : ℝ → E7 → E7, (∀ q, ψ 0 q = q) ∧
    ∀ q t, HasDerivAt (fun t => ψ t q) (VV 𝒩 n (ψ t q)) t := by
  obtain ⟨K, hK⟩ := (VV_smooth hn).lipschitzWith_of_hasCompactSupport (VV_hcs n) (by simp)
  choose z hz h0 using fun q => global_sol hK q
  exact ⟨fun t q => z q t, h0, fun q t => hz q t⟩

/-- For `|σ| ≤ S` the trajectory stays in the region where the cutoff is 1 -/
lemma traj_in {n : E3 → ℝ} (hn : 𝒩.mem n) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {σ : ℝ}
    (h0 : 0 ≤ σ) (hσ : σ ≤ Tm 𝒩) : ‖traj n (a, b) σ‖ ≤ Rm 𝒩 := by
  obtain ⟨hT, hi⟩ := traj_spec hn.nic (a, b)
  have hM := M_nonneg hn 0
  have he := traj_energy hn.nic 𝒩.r₀_lt ha hb
  have hS := Tm_pos 𝒩
  have h2 : ∀ s, ‖(traj n (a, b) s).2‖ ≤ 𝒩.M 0 := fun s => by rw [he]; exact hn.nic.le _
  have h1 : ‖(traj n (a, b) σ).1 - (traj n (a, b) 0).1‖ ≤ 𝒩.M 0 * (σ - 0) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun s _ => (hT.d1 s).hasDerivWithinAt)
      (fun s _ => h2 s) σ ⟨h0, le_rfl⟩
  rw [hi, sub_zero] at h1
  have h3 : ‖(traj n (a, b) σ).1‖ ≤ 1 + 𝒩.M 0 * Tm 𝒩 := by
    have := norm_le_norm_add_norm_sub' (traj n (a, b) σ).1 a
    rw [ha] at this
    have := mul_le_mul_of_nonneg_left hσ hM
    linarith
  rw [Prod.norm_def, Rm, abs_of_nonneg hM]
  have h4 : 0 ≤ 𝒩.M 0 * Tm 𝒩 := by positivity
  exact max_le (by linarith) (by linarith [h2 σ])

/-- The flow and the rays -/
lemma flow_eq {n : E3 → ℝ} (hn : 𝒩.mem n) {ψ : ℝ → E7 → E7} (h0 : ∀ q, ψ 0 q = q)
    (hd : ∀ q t, HasDerivAt (fun t => ψ t q) (VV 𝒩 n (ψ t q)) t) {a b : E3} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ψ 1 (s, (a, b)) = (s, traj n (a, b) (s * Tm 𝒩)) := by
  obtain ⟨K, hK⟩ := (VV_smooth hn).lipschitzWith_of_hasCompactSupport (VV_hcs (𝒩 := 𝒩) n) (by simp)
  obtain ⟨hT, hi⟩ := traj_spec hn.nic (a, b)
  have hS := Tm_pos 𝒩
  have hc : ∀ t, HasDerivAt (fun t : ℝ => ((s, traj n (a, b) (t * (s * Tm 𝒩))) : E7))
      ((0, (s * Tm 𝒩) • fld n (traj n (a, b) (t * (s * Tm 𝒩)))) : E7) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => t * (s * Tm 𝒩)) (s * Tm 𝒩) t := by
      simpa using (hasDerivAt_id t).mul_const (s * Tm 𝒩)
    exact (hasDerivAt_const t s).prodMk ((hT _).scomp t h1)
  have hu := ODE.sol_unique hK (T := 1) (f := fun t => ψ t (s, (a, b)))
    (g := fun t => ((s, traj n (a, b) (t * (s * Tm 𝒩))) : E7))
    (fun t _ => (hd _ t).continuousAt.continuousWithinAt) (fun t _ => (hd _ t).hasDerivWithinAt)
    (fun t _ => (hc t).continuousAt.continuousWithinAt) (fun t ht => ?_) (by simp [h0, hi])
    1 ⟨zero_le_one, le_rfl⟩
  · simpa using hu
  · have h2 := traj_in hn ha hb (σ := t * (s * Tm 𝒩))
      (mul_nonneg ht.1 (mul_nonneg hs.1 hS.le)) (by
        have : t * s ≤ 1 := mul_le_one₀ ht.2.le hs.1 hs.2
        nlinarith)
    have h3 : cut 𝒩 (s, traj n (a, b) (t * (s * Tm 𝒩))) = 1 := by
      refine (cut 𝒩).one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      refine max_le ?_ h2
      rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
      have : 0 ≤ |𝒩.M 0| * Tm 𝒩 := by positivity
      show s ≤ Rm 𝒩
      have := abs_nonneg (𝒩.M 0)
      unfold Rm; linarith [hs.2]
    convert (hc t).hasDerivWithinAt using 1
    simp only [VV, cfV, h3, one_mul, Prod.smul_mk, smul_zero]

/-- Sends `(s,a,b)` to `(s, a/|a|, ε b/|b|)` -/
noncomputable def nuE (ε : ℝ) (p : E7) : E7 := (p.1, (m0 p.2.1, ε • m0 p.2.2))

lemma nuE_smooth (ε : ℝ) : ContDiff ℝ ∞ (nuE ε) :=
  contDiff_fst.prodMk ((m0_smooth.comp (contDiff_fst.comp contDiff_snd)).prodMk
    ((m0_smooth.comp (contDiff_snd.comp contDiff_snd)).const_smul ε))

/-- The derivatives of `nuE` are bounded -/
lemma nuE_bound (ε : ℝ) (K : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ (∀ i, 1 ≤ i → i ≤ K → ∀ p,
    ‖iteratedFDeriv ℝ i (nuE ε) p‖ ≤ D) ∧ ∀ p, ‖(nuE ε p).2‖ ≤ D := by
  obtain ⟨B, hB0, hB⟩ := cs_bound m0_smooth m0_hcs K
  let ι₀ : ℝ →L[ℝ] E7 := ContinuousLinearMap.inl ℝ ℝ E6
  let ι₁ : E3 →L[ℝ] E7 := (ContinuousLinearMap.inr ℝ ℝ E6).comp (ContinuousLinearMap.inl ℝ E3 E3)
  let ι₂ : E3 →L[ℝ] E7 := (ContinuousLinearMap.inr ℝ ℝ E6).comp (ContinuousLinearMap.inr ℝ E3 E3)
  let π₁ : E7 →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ E3 E3).comp (ContinuousLinearMap.snd ℝ ℝ E6)
  let π₂ : E7 →L[ℝ] E3 := (ContinuousLinearMap.snd ℝ E3 E3).comp (ContinuousLinearMap.snd ℝ ℝ E6)
  have hπ₁ : ‖π₁‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_fst_le ℝ E3 E3) (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ E6))
  have hπ₂ : ‖π₂‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_snd_le ℝ E3 E3) (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ E6))
  let L : E7 →L[ℝ] E7 := ι₀.comp (ContinuousLinearMap.fst ℝ ℝ E6)
  have g1 : ContDiff ℝ ∞ fun p => m0 (π₁ p) := m0_smooth.comp π₁.contDiff
  have g2 : ContDiff ℝ ∞ fun p => m0 (π₂ p) := m0_smooth.comp π₂.contDiff
  have e : nuE ε = (fun p => L p) + ((fun p => ι₁ (m0 (π₁ p))) + fun p => (ε • ι₂) (m0 (π₂ p))) := by
    funext p
    simp [nuE, L, ι₀, ι₁, ι₂, π₁, π₂]
  have s1 : ContDiff ℝ ∞ fun p => ι₁ (m0 (π₁ p)) := ι₁.contDiff.comp g1
  have s2 : ContDiff ℝ ∞ fun p => (ε • ι₂) (m0 (π₂ p)) := (ε • ι₂).contDiff.comp g2
  have hB' : ∀ a, ‖m0 a‖ ≤ B := fun a => by
    have := hB 0 (Nat.zero_le _) a; rwa [norm_iteratedFDeriv_zero] at this
  refine ⟨1 + ‖L‖ + (‖ι₁‖ * B + ‖ε • ι₂‖ * B) + (B + |ε| * B), ?_, fun i h1 hi p => ?_, fun p => ?_⟩
  · have : 0 ≤ ‖L‖ + (‖ι₁‖ * B + ‖ε • ι₂‖ * B) + (B + |ε| * B) := by positivity
    linarith
  · have t : ∀ {f : E7 → E7}, ContDiff ℝ ∞ f → ContDiffAt ℝ i f p := fun hf =>
      hf.contDiffAt.of_le (by exact_mod_cast le_top)
    have sL : ContDiff ℝ ∞ fun p => L p := L.contDiff
    have s12 : ContDiff ℝ ∞ ((fun p => ι₁ (m0 (π₁ p))) + fun p => (ε • ι₂) (m0 (π₂ p))) := s1.add s2
    rw [e, iteratedFDeriv_add_apply (t sL) (t s12), iteratedFDeriv_add_apply (t s1) (t s2)]
    have b1 : ‖iteratedFDeriv ℝ i (fun p => L p) p‖ ≤ ‖L‖ := by
      rcases Nat.lt_or_ge i 2 with h2 | h2
      · obtain rfl : i = 1 := by omega
        rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
      · rw [show (fun p => L p) = (L : E7 → E7) from rfl, ODE.iteratedFDeriv_clm_eq_zero L p h2, norm_zero]
        exact norm_nonneg _
    have b2 : ‖iteratedFDeriv ℝ i (fun p => ι₁ (m0 (π₁ p))) p‖ ≤ ‖ι₁‖ * B :=
      (iter_clm ι₁ g1 i p).trans (mul_le_mul_of_nonneg_left
        ((ODE.norm_iteratedFDeriv_comp_contraction m0_smooth π₁ hπ₁ p (by exact_mod_cast le_top)).trans
          (hB i hi _)) (norm_nonneg _))
    have b3 : ‖iteratedFDeriv ℝ i (fun p => (ε • ι₂) (m0 (π₂ p))) p‖ ≤ ‖ε • ι₂‖ * B :=
      (iter_clm (ε • ι₂) g2 i p).trans (mul_le_mul_of_nonneg_left
        ((ODE.norm_iteratedFDeriv_comp_contraction m0_smooth π₂ hπ₂ p (by exact_mod_cast le_top)).trans
          (hB i hi _)) (norm_nonneg _))
    have b4 : 0 ≤ B + |ε| * B := by positivity
    calc _ ≤ ‖L‖ + (‖ι₁‖ * B + ‖ε • ι₂‖ * B) :=
          (norm_add_le _ _).trans (add_le_add b1 ((norm_add_le _ _).trans (add_le_add b2 b3)))
      _ ≤ _ := by linarith
  · show ‖(m0 p.2.1, ε • m0 p.2.2)‖ ≤ _
    rw [Prod.norm_def, norm_smul, Real.norm_eq_abs]
    have b5 : |ε| * ‖m0 p.2.2‖ ≤ |ε| * B := mul_le_mul_of_nonneg_left (hB' _) (abs_nonneg _)
    have b6 : 0 ≤ |ε| * B := by positivity
    have b7 : 0 ≤ ‖L‖ + (‖ι₁‖ * B + ‖ε • ι₂‖ * B) := by positivity
    exact max_le (by linarith [hB' p.2.1]) (by linarith)

/-- **Smoothness and derivative bounds of the values `H(x(sS; â, εb̂))` along rays** -/
lemma pull_bound (𝒩 : CausticClass) (ε : ℝ) (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 𝒩.mem n →
    ∀ ψ : ℝ → E7 → E7, (∀ q, ψ 0 q = q) →
    (∀ q t, HasDerivAt (fun t => ψ t q) (VV 𝒩 n (ψ t q)) t) →
    ContDiff ℝ ∞ (ψ 1) ∧ ∀ (H : E3 → ℝ), ContDiff ℝ ∞ H → ∀ A, (∀ i ≤ K, ∀ x, ‖iteratedFDeriv ℝ i H x‖ ≤ A) →
      ∀ i ≤ K, ∀ p, ‖iteratedFDeriv ℝ i (fun p => H (ψ 1 (nuE ε p)).2.1) p‖ ≤ C * A := by
  obtain ⟨B, hB0, hB⟩ := VV_bound 𝒩 (K + 1)
  obtain ⟨C₁, hC₁⟩ := ODE.flow_bound K (E := E7) B
  obtain ⟨D, hD1, hD, hDv⟩ := nuE_bound ε K
  let π : E7 →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ E3 E3).comp (ContinuousLinearMap.snd ℝ ℝ E6)
  have hπ : ‖π‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_fst_le ℝ E3 E3) (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le ℝ ℝ E6))
  set C₂ := max (|C₁|) (D + B) with hC₂
  set D₂ := max 1 (K.factorial * C₂ * D ^ K) with hD₂
  refine ⟨K.factorial * D₂ ^ K, by positivity, fun n hn ψ h0 hd => ?_⟩
  have hsm : ContDiff ℝ ∞ (ψ 1) := contDiff_infty.2 fun k =>
    ODE.flow_contDiff k ((VV_smooth hn).of_le (by exact_mod_cast le_top)) (VV_hcs n) zero_le_one h0
      (fun q => continuous_iff_continuousAt.2 fun t => (hd q t).continuousAt)
      (fun q t _ => (hd q t).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨hsm, fun H hH A hA i hi p => ?_⟩
  have f1 := hC₁ ((VV_smooth hn).of_le (by exact_mod_cast le_top)) (VV_hcs n)
    (fun i hi z => hB n hn i hi z) h0
    (fun q => continuous_iff_continuousAt.2 fun t => (hd q t).continuousAt)
    (fun q t _ => (hd q t).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  -- the displacement is bounded
  have f2 : ∀ q, ‖ψ 1 q - q‖ ≤ B := fun q => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => ψ t q) (a := 0) (b := 1)
      (C := B) (fun t _ => (hd q t).hasDerivWithinAt) (fun t _ => by
        have := hB n hn 0 (Nat.zero_le _) (ψ t q); rwa [norm_iteratedFDeriv_zero] at this)
      1 ⟨zero_le_one, le_rfl⟩
    simpa [h0] using this
  have hπψ : ContDiff ℝ ∞ fun q => π (ψ 1 q) := π.contDiff.comp hsm
  have f3 : ∀ j ≤ K, ‖iteratedFDeriv ℝ j (fun q => π (ψ 1 q)) (nuE ε p)‖ ≤ C₂ := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [norm_iteratedFDeriv_zero]
      have e : π (ψ 1 (nuE ε p)) = π (ψ 1 (nuE ε p) - nuE ε p) + (nuE ε p).2.1 := by
        rw [map_sub]; simp [π]
      rw [e]
      refine (norm_add_le _ _).trans (le_trans ?_ (le_max_right _ _))
      have h1 : ‖π (ψ 1 (nuE ε p) - nuE ε p)‖ ≤ B :=
        (π.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hπ).trans (f2 _))
      have h2 : ‖(nuE ε p).2.1‖ ≤ D := (norm_fst_le _).trans (hDv p)
      linarith
    · refine (iter_clm π hsm j _).trans ((mul_le_of_le_one_left (norm_nonneg _) hπ).trans ?_)
      exact ((f1 j hj0 hj _).trans (le_abs_self _)).trans (le_max_left _ _)
  have f4 : ∀ j, 1 ≤ j → j ≤ K → ‖iteratedFDeriv ℝ j (fun p => π (ψ 1 (nuE ε p))) p‖ ≤ D₂ :=
    fun j _ hj => (iter_comp hπψ (nuE_smooth ε) hD1 f3 (fun j h1 h2 => hD j h1 h2 p) hj).trans
      (le_max_right _ _)
  have f5 := iter_comp hH (hπψ.comp (nuE_smooth ε)) (le_max_left _ _) (x := p)
    (fun j hj => hA j hj _) f4 hi
  refine f5.trans (le_of_eq ?_)
  ring

end Flow

/-! ## Derivative bounds for `X_n h` -/

/-- `σ ↦ −σ` corresponds to `b ↦ −b` -/
lemma traj_neg {r₀ μ M : ℝ} {n : E3 → ℝ} (hn : Nic r₀ μ M n) (a b : E3) (σ : ℝ) :
    (traj n (a, b) (-σ)).1 = (traj n (a, -b) σ).1 := by
  obtain ⟨h1, h2⟩ := traj_spec hn (a, b)
  have h3 := traj_eq hn h1.rev
  simp only [neg_zero, h2] at h3
  rw [h3]

/-- `X_n h` as an integral over `[0,1]` -/
lemma Xr_unit_int {𝒩 : CausticClass} {n h : E3 → ℝ} (hn : 𝒩.mem n) (hc : Continuous h)
    (h0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → h x = 0) {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    Xr n h a b = ∫ s in Ioc (0 : ℝ) 1, Tm 𝒩 * (h (traj n (a, b) (s * Tm 𝒩)).1 *
      n (traj n (a, b) (s * Tm 𝒩)).1 + h (traj n (a, -b) (s * Tm 𝒩)).1 *
        n (traj n (a, -b) (s * Tm 𝒩)).1) := by
  have hS := Tm_pos 𝒩
  have nic := hn.nic
  have hT := (traj_spec nic (a, b)).1.cont
  set u : ℝ → ℝ := fun σ => h (traj n (a, b) σ).1 * n (traj n (a, b) σ).1 with hu
  have huc : Continuous u := (hc.comp hT.fst).mul (nic.cont.comp hT.fst)
  rw [Xr_eq_interval nic 𝒩.μ_pos 𝒩.r₀_lt h0 ha hb (S := Tm 𝒩) le_rfl]
  simp_rw [traj_energy nic 𝒩.r₀_lt ha hb]
  show ∫ σ in Ioc (-Tm 𝒩) (Tm 𝒩), u σ = _
  have ii : ∀ x y, IntervalIntegrable u volume x y := fun x y => huc.intervalIntegrable x y
  rw [← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (-Tm 𝒩) 0) (ii 0 (Tm 𝒩)),
    ← intervalIntegral.integral_of_le zero_le_one]
  have e1 : ∫ σ in (-Tm 𝒩)..0, u σ = ∫ σ in (0:ℝ)..(Tm 𝒩), u (-σ) := by
    rw [intervalIntegral.integral_comp_neg]; simp
  have huc' : Continuous fun σ => u (-σ) := huc.comp continuous_neg
  rw [e1, ← intervalIntegral.integral_add (huc'.intervalIntegrable _ _) (ii _ _)]
  have e2 := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
    (f := fun σ => u (-σ) + u σ) (Tm 𝒩)
  rw [zero_mul, one_mul] at e2
  rw [← e2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [hu, traj_neg nic]
  ring

/-- **The `C^N` bound**: `Gx n h` is smooth and `‖Gx n h‖_{C^N} ≤ K‖h‖_{C^N}` -/
theorem Gx_bound (𝒩 : CausticClass) (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 𝒩.mem n → ∀ h : E3 → ℝ,
    ContDiff ℝ ∞ h → (∀ x, 𝒩.r₀ ≤ ‖x‖ → h x = 0) → ContDiff ℝ ∞ (Gx n h) ∧
    ∀ A, CjBound N h A → ∀ i ≤ N, ∀ q, ‖iteratedFDeriv ℝ i (Gx n h) q‖ ≤ K * A := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := pull_bound 𝒩 1 N
  obtain ⟨C₂, hC₂0, hC₂⟩ := pull_bound 𝒩 (-1) N
  -- the cutoff
  set c : E7 → ℝ := fun p => Tm 𝒩 * (chS p.2.1 * chS p.2.2) with hcdef
  have hcs : ContDiff ℝ ∞ c := contDiff_const.mul ((chS_smooth.comp (contDiff_fst.comp contDiff_snd)).mul
    (chS_smooth.comp (contDiff_snd.comp contDiff_snd)))
  have hcb : ∃ B, 0 ≤ B ∧ ∀ i ≤ N, ∀ p, ‖iteratedFDeriv ℝ i c p‖ ≤ B := by
    obtain ⟨B, hB0, hB⟩ := cs_bound chS_smooth chS_hcs N
    let π₁ : E7 →L[ℝ] E3 := (ContinuousLinearMap.fst ℝ E3 E3).comp (ContinuousLinearMap.snd ℝ ℝ E6)
    let π₂ : E7 →L[ℝ] E3 := (ContinuousLinearMap.snd ℝ E3 E3).comp (ContinuousLinearMap.snd ℝ ℝ E6)
    have hπ₁ : ‖π₁‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (ContinuousLinearMap.norm_fst_le ℝ E3 E3) (norm_nonneg _)
        (ContinuousLinearMap.norm_snd_le ℝ ℝ E6))
    have hπ₂ : ‖π₂‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_one₀ (ContinuousLinearMap.norm_snd_le ℝ E3 E3) (norm_nonneg _)
        (ContinuousLinearMap.norm_snd_le ℝ ℝ E6))
    have g1 : ContDiff ℝ ∞ fun p => chS (π₁ p) := chS_smooth.comp π₁.contDiff
    have g2 : ContDiff ℝ ∞ fun p => chS (π₂ p) := chS_smooth.comp π₂.contDiff
    let L : ℝ →L[ℝ] ℝ := Tm 𝒩 • ContinuousLinearMap.id ℝ ℝ
    refine ⟨‖L‖ * (2 ^ N * (B * B)), by positivity, fun i hi p => ?_⟩
    have e : c = fun p => L (chS (π₁ p) • chS (π₂ p)) := by
      funext p; simp [hcdef, L, π₁, π₂]
    rw [e]
    refine (iter_clm L (g1.smul g2) i p).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact iter_smul g1 g2
      (fun j hj => (ODE.norm_iteratedFDeriv_comp_contraction chS_smooth π₁ hπ₁ p
        (by exact_mod_cast le_top)).trans (hB j hj _))
      (fun j hj => (ODE.norm_iteratedFDeriv_comp_contraction chS_smooth π₂ hπ₂ p
        (by exact_mod_cast le_top)).trans (hB j hj _)) hi
  obtain ⟨B, hB0, hB⟩ := hcb
  refine ⟨2 ^ N * (B * ((C₁ + C₂) * (2 ^ N * |𝒩.M N|))), by positivity, fun n hn h hh h0 => ?_⟩
  obtain ⟨ψ, hψ0, hψd⟩ := flow_exists' hn
  obtain ⟨hsm, P₁⟩ := hC₁ n hn ψ hψ0 hψd
  obtain ⟨-, P₂⟩ := hC₂ n hn ψ hψ0 hψd
  set H : E3 → ℝ := fun x => h x • n x with hH
  have hHs : ContDiff ℝ ∞ H := hh.smul hn.1
  set u : ℝ → E7 → ℝ := fun ε p => H (ψ 1 (nuE ε p)).2.1 with hu
  have hus : ∀ ε, ContDiff ℝ ∞ (u ε) := fun ε =>
    hHs.comp (contDiff_fst.comp (contDiff_snd.comp (hsm.comp (nuE_smooth ε))))
  set F : E7 → ℝ := fun p => c p • (u 1 p + u (-1) p) with hF
  have hFs : ContDiff ℝ ∞ F := hcs.smul ((hus 1).add (hus (-1)))
  obtain ⟨I1, I2⟩ := paramInt hFs
  have eG : Gx n h = fun q => ∫ s in Ioc (0 : ℝ) 1, F (s, q) := by
    funext q
    by_cases hq : chS q.1 = 0 ∨ chS q.2 = 0
    · have e1 : chS q.1 * chS q.2 = 0 := mul_eq_zero.2 hq
      simp [Gx, hF, hcdef, e1]
    · push Not at hq
      obtain ⟨m1, u1⟩ := m0_eq hq.1
      obtain ⟨m2, u2⟩ := m0_eq hq.2
      rw [Gx, Xt, Xr_unit_int hn hh.continuous h0 u1 u2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
      have w1 : u 1 (s, q) = H (traj n (‖q.1‖⁻¹ • q.1, ‖q.2‖⁻¹ • q.2) (s * Tm 𝒩)).1 := by
        simp only [hu, nuE, m1, m2, one_smul]
        rw [flow_eq hn hψ0 hψd u1 u2 hs']
      have w2 : u (-1) (s, q) = H (traj n (‖q.1‖⁻¹ • q.1, -(‖q.2‖⁻¹ • q.2)) (s * Tm 𝒩)).1 := by
        simp only [hu, nuE, m1, m2, neg_smul, one_smul]
        rw [flow_eq hn hψ0 hψd u1 (by rw [norm_neg]; exact u2) hs']
      simp only [hF, w1, w2, hcdef, hH, smul_eq_mul]
      ring
  rw [eG]
  refine ⟨I1, fun A hA i hi q => I2 i _ (fun s _ q => ?_) q⟩
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)
  have hM := M_nonneg hn N
  set Q := 2 ^ N * (A * 𝒩.M N) with hQ
  have hHb : ∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i H x‖ ≤ Q := fun i hi x =>
    iter_smul hh hn.1 (fun j hj => hA j hj x) (fun j hj => hn.2.2.2.1 N j hj x) hi
  have r := iter_smul hcs ((hus 1).add (hus (-1))) (x := ((s, q) : E7)) (fun j hj => hB j hj _)
    (B := C₁ * Q + C₂ * Q) (fun j hj => ?_) hi
  · refine r.trans (le_of_eq ?_)
    rw [hQ, abs_of_nonneg hM]; ring
  · have := iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j) (x := ((s, q) : E7))
      ((hus 1).contDiffAt.of_le (by exact_mod_cast le_top))
      ((hus (-1)).contDiffAt.of_le (by exact_mod_cast le_top))
    rw [show (fun p => u 1 p + u (-1) p) = u 1 + u (-1) from rfl, this]
    exact (norm_add_le _ _).trans (add_le_add (P₁ H hHs Q hHb j hj _) (P₂ H hHs Q hHb j hj _))

/-! ## prop:lin -/

/-- `sup_𝒫 |X_n h|` -/
noncomputable def XP (r₀ : ℝ) (n h : E3 → ℝ) : ℝ :=
  ⨆ β : Pset r₀, |Xr n h β.1.1 (wm β.1)|

/-- cor:stripunif (hypothesis). The `C^{Ns+1}` norm of `Xt` on `S² × S²` controls the `H^{Ns+1}(𝒫)` norm of
the paper -/
def StripUnif (𝒩 : CausticClass) (Ns : ℕ) : Prop := ∃ C : ℝ, ∀ n, 𝒩.mem n → ∀ h : E3 → ℝ,
  ContDiff ℝ ∞ h → (∀ x, 𝒩.r₀ ≤ ‖x‖ → h x = 0) → ∀ A : ℝ,
    (∀ i ≤ Ns + 1, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 → ‖iteratedFDeriv ℝ i (Xt n h) q‖ ≤ A) →
    L2Omega h ≤ C * A

lemma XP_nonneg (r₀ : ℝ) (n h : E3 → ℝ) : 0 ≤ XP r₀ n h := Real.iSup_nonneg fun _ => abs_nonneg _

section

variable {𝒩 : CausticClass} {n h : E3 → ℝ}

lemma XP_bdd (hn : 𝒩.mem n) (h0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → h x = 0) {A : ℝ} (hA : ∀ x, |h x| ≤ A) :
    ∀ β : Pset 𝒩.r₀, |Xr n h β.1.1 (wm β.1)| ≤ 8 / 𝒩.μ * 𝒩.M 0 * A := fun β =>
  Xr_le hn.nic 𝒩.μ_pos 𝒩.r₀_lt h0 hA β.2.1
    (wm_norm β.2.1 β.2.2.1 (β.2.2.2.trans (by linarith [𝒩.r₀_lt])))

/-- The integral along any ray is `≤ sup_𝒫` -/
lemma Xr_le_XP (hn : 𝒩.mem n) (h0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → h x = 0) {A : ℝ} (hA : ∀ x, |h x| ≤ A)
    {a b : E3} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : |Xr n h a b| ≤ XP 𝒩.r₀ n h := by
  rcases Xr_eq_P hn.nic 𝒩.μ_pos 𝒩.r₀_pos.le 𝒩.r₀_lt h0 ha hb with h1 | ⟨β, hβ, h1⟩
  · rw [h1, abs_zero]; exact XP_nonneg _ _ _
  · rw [h1]
    exact le_ciSup (f := fun β : Pset 𝒩.r₀ => |Xr n h β.1.1 (wm β.1)|)
      ⟨_, by rintro _ ⟨β, rfl⟩; exact XP_bdd hn h0 hA β⟩ ⟨β, hβ⟩

end

/-- **Proposition 4.10 (prop:lin), conditional version**: assumes only cor:stripunif -/
theorem lin_of (𝒩 : CausticClass) {Ns : ℕ} (hS : StripUnif 𝒩 Ns) :
    Lin 𝒩 (fun n₁ n₂ => XP 𝒩.r₀ n₁ (n₁ - n₂)) Ns := by
  intro N₂ hN₂
  obtain ⟨C, HS⟩ := hS
  obtain ⟨K, hK0, HK⟩ := Gx_bound 𝒩 N₂
  have hN0 : 0 < N₂ := by omega
  have hNr : (0 : ℝ) < N₂ := by exact_mod_cast hN0
  choose! D hD0 HD using fun i (hi : i ≤ N₂) => landau (V := E6) i N₂ hi hN0
  set κ := max 1 (8 / 𝒩.μ * |𝒩.M 0|) with hκ
  have hκ1 : 1 ≤ κ := le_max_left _ _
  set κ' := max 1 (max κ K) with hκ'
  have hκ'1 : 1 ≤ κ' := le_max_left _ _
  set T := ∑ i ∈ Finset.range (Ns + 2), |D i| with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|C| * (T * κ' ^ (2 : ℝ)), fun n₁ n₂ h₁ h₂ A hA => ?_⟩
  set f := n₁ - n₂ with hf
  have hfs : ContDiff ℝ ∞ f := h₁.1.sub h₂.1
  have hf0 : ∀ x, 𝒩.r₀ ≤ ‖x‖ → f x = 0 := fun x hx => by
    simp [hf, h₁.2.2.1 x hx, h₂.2.2.1 x hx]
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _) 0)
  have hfA : ∀ x, |f x| ≤ A := fun x => by
    have := hA 0 (Nat.zero_le _) x; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  obtain ⟨gs, gb⟩ := HK n₁ h₁ f hfs hf0
  show L2Omega f ≤ |C| * (T * κ' ^ (2 : ℝ)) * XP 𝒩.r₀ n₁ f ^ _ * A ^ _
  set S := XP 𝒩.r₀ n₁ f with hSd
  have hS0 : 0 ≤ S := XP_nonneg _ _ _
  have hM := M_nonneg h₁ 0
  have hSA : S ≤ κ' * A := by
    have : S ≤ 8 / 𝒩.μ * 𝒩.M 0 * A :=
      Real.iSup_le (XP_bdd h₁ hf0 hfA) (by have := 𝒩.μ_pos; positivity)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hA0)
    rw [← abs_of_nonneg hM]
    exact ((le_max_right _ _).trans (le_max_left κ K)).trans (le_max_right _ _)
  set θ := ((Ns : ℝ) + 1) / N₂ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hNr]; exact_mod_cast hN₂.le
  -- `|Gx| ≤ S`
  have hG : ∀ q, |Gx n₁ f q| ≤ S := fun q => by
    by_cases hq : chS q.1 = 0 ∨ chS q.2 = 0
    · have e1 : chS q.1 * chS q.2 = 0 := mul_eq_zero.2 hq
      rw [Gx, e1, zero_mul, abs_zero]; exact hS0
    · push Not at hq
      have h3 := Xr_le_XP h₁ hf0 hfA (m0_eq hq.1).2 (m0_eq hq.2).2
      have c0 : 0 ≤ chS q.1 * chS q.2 := mul_nonneg (chS_nonneg _) (chS_nonneg _)
      have c1 : chS q.1 * chS q.2 ≤ 1 := mul_le_one₀ (chS_le _) (chS_nonneg _) (chS_le _)
      rw [Gx, abs_mul, abs_of_nonneg c0]
      exact (mul_le_of_le_one_left (abs_nonneg _) c1).trans h3
  have hbd : ∀ i, ∃ B, ∀ q, ‖iteratedFDeriv ℝ i (Gx n₁ f) q‖ ≤ B := fun i => by
    obtain ⟨K', -, HK'⟩ := Gx_bound 𝒩 i
    exact ⟨_, fun q => (HK' n₁ h₁ f hfs hf0).2 _ (𝒩.diff_bound i h₁ h₂) i le_rfl q⟩
  have hA' : ∀ q, ‖iteratedFDeriv ℝ N₂ (Gx n₁ f) q‖ ≤ κ' * A := fun q =>
    (gb A hA N₂ le_rfl q).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) hA0)
  have hκA : 0 ≤ κ' * A := by positivity
  have hSθ : 0 ≤ S ^ (1 - θ) := Real.rpow_nonneg hS0 _
  -- derivatives of all orders
  have key : ∀ i ≤ Ns + 1, ∀ q : E6, ‖q.1‖ = 1 → ‖q.2‖ = 1 →
      ‖iteratedFDeriv ℝ i (Xt n₁ f) q‖ ≤ T * (S ^ (1 - θ) * (κ' * A) ^ θ) := by
    intro i hi q hq1 hq2
    have hiN : i ≤ N₂ := by omega
    have e : Xt n₁ f =ᶠ[𝓝 q] Gx n₁ f := by
      have o1 : IsOpen {q : E6 | 3 / 4 < ‖q.1‖ ^ 2 ∧ ‖q.1‖ ^ 2 < 5 / 4} := by
        have hc : Continuous fun q : E6 => ‖q.1‖ ^ 2 := by fun_prop
        exact isOpen_Ioo.preimage hc
      have o2 : IsOpen {q : E6 | 3 / 4 < ‖q.2‖ ^ 2 ∧ ‖q.2‖ ^ 2 < 5 / 4} := by
        have hc : Continuous fun q : E6 => ‖q.2‖ ^ 2 := by fun_prop
        exact isOpen_Ioo.preimage hc
      filter_upwards [o1.mem_nhds (by rw [mem_setOf_eq, hq1]; norm_num),
        o2.mem_nhds (by rw [mem_setOf_eq, hq2]; norm_num)] with y y1 y2
      rw [Gx, chS_one y1.1.le y1.2.le, chS_one y2.1.le y2.2.le, one_mul, one_mul]
    rw [(e.iteratedFDeriv ℝ i).eq_of_nhds]
    refine (HD i hiN _ gs hbd S (κ' * A) hS0 hκA hG hA' q).trans ?_
    have t1 : S ^ (1 - (i : ℝ) / N₂) * (κ' * A) ^ ((i : ℝ) / N₂) ≤ S ^ (1 - θ) * (κ' * A) ^ θ := by
      have hiθ : (i : ℝ) / N₂ ≤ θ := by
        rw [hθ]; gcongr; exact_mod_cast hi
      have hi0 : 0 ≤ (i : ℝ) / N₂ := by positivity
      rcases hκA.eq_or_lt with hz | hz
      · have hS00 : S = 0 := le_antisymm (hSA.trans hz.symm.le) hS0
        rcases hi0.eq_or_lt with h4 | h4
        · rw [← h4, sub_zero, Real.rpow_one, hS00, zero_mul]
          exact mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg hκA _)
        · rw [← hz, Real.zero_rpow h4.ne', mul_zero]
          exact mul_nonneg hSθ (Real.rpow_nonneg le_rfl _)
      · have e1 : S ^ (1 - (i : ℝ) / N₂) = S ^ (1 - θ) * S ^ (θ - (i : ℝ) / N₂) := by
          rw [← Real.rpow_add_of_nonneg hS0 (by linarith) (by linarith)]; congr 1; ring
        have e2 : (κ' * A) ^ θ = (κ' * A) ^ (θ - (i : ℝ) / N₂) * (κ' * A) ^ ((i : ℝ) / N₂) := by
          rw [← Real.rpow_add hz]; congr 1; ring
        rw [e1, e2, mul_assoc]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hκA _)) hSθ
        exact Real.rpow_le_rpow hS0 hSA (by linarith)
    have t2 : D i ≤ T := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
    rw [mul_assoc]
    exact mul_le_mul t2 t1 (mul_nonneg (Real.rpow_nonneg hS0 _) (Real.rpow_nonneg hκA _)) hT0
  have fin := HS n₁ h₁ f hfs hf0 _ key
  have hAθ : 0 ≤ A ^ θ := Real.rpow_nonneg hA0 _
  have p1 : (κ' * A) ^ θ ≤ κ' ^ (2 : ℝ) * A ^ θ := by
    rw [Real.mul_rpow (by linarith) hA0]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hκ'1 (by linarith)) hAθ
  calc L2Omega f ≤ C * (T * (S ^ (1 - θ) * (κ' * A) ^ θ)) := fin
    _ ≤ |C| * (T * (S ^ (1 - θ) * (κ' * A) ^ θ)) := by
        refine mul_le_mul_of_nonneg_right (le_abs_self _) ?_
        exact mul_nonneg hT0 (mul_nonneg hSθ (Real.rpow_nonneg hκA _))
    _ ≤ |C| * (T * (S ^ (1 - θ) * (κ' ^ (2 : ℝ) * A ^ θ))) := by gcongr
    _ = _ := by ring

end PaperVerify.IM3

#print axioms PaperVerify.IM3.Gx_bound
#print axioms PaperVerify.IM3.lin_of
