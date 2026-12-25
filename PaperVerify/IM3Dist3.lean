import PaperVerify.IM3Dist2

/-!
# From the distance kernel of [SU04] to an integral over directions, part 3: the determinant of the
mixed second derivatives

* `det_rank1`: `det(c·I + ℓ ⊗ u) = c³ + c² ℓ(u)` (dimension 3);
* `expS_radial`: `D(expS n x)(v) v = |v| p(v)` (derivative along the ray);
* `Xi_det`: `Ξ_x(v) = n(x)τ(x,v) v/|v|` is differentiable at `v ≠ 0`, and
  `det DΞ_x(v) = (n(x)τ/|v|)² · n(x) n(y)²`, `y = expS n x v`;
* `Mk n r x y = ∂_y ∇_x (ρ²/2)(x,y)`: the mixed second derivatives of half the squared distance (as an element
  of `E3 →L E3`);
* **`Mk_det`**: `|det D(expS n x)(v)| · |det Mk(x, y)| = (n(x)τ/|v|)² · n(x) n(y)²`.
  This is the identity `|det ∂²(ρ²/2)/∂x∂y| = det g(x) |det ∂ξ/∂y|` of Section 7 of [SU04] in the parameters
  used here.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Asymptotics
open scoped Gradient RealInnerProductSpace NNReal ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The determinant of a rank-one perturbation (dimension 3) -/
lemma det_rank1 (c : ℝ) (ℓ : E3 →L[ℝ] ℝ) (u : E3) :
    (c • ContinuousLinearMap.id ℝ E3 + ℓ.smulRight u).det = c ^ 3 + c ^ 2 * ℓ u := by
  have hu : u = u 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      u 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      u 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  have hl : ℓ u = u 0 * ℓ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
      u 1 * ℓ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
      u 2 * ℓ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    conv_lhs => rw [hu]
    simp only [map_add, map_smul, smul_eq_mul]
  have hM : ∀ i j : Fin 3, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      ((c • ContinuousLinearMap.id ℝ E3 + ℓ.smulRight u : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) i j =
      (if i = j then c else 0) + ℓ (EuclideanSpace.single j (1 : ℝ)) * u i := by
    intro i j
    simp [LinearMap.toMatrix_apply]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp only [hM, hl]
  simp
  ring

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {r : ℝ}

lemma tauS_smul (n : E3 → ℝ) (x : E3) {v : E3} (hv : v ≠ 0) {s : ℝ} (hs : 0 < s) :
    tauS n x (s • v) = ∫ σ in (0:ℝ)..s * ‖v‖, n (traj n (x, n x • (‖v‖⁻¹ • v)) σ).1 ^ 2 := by
  have e1 : ‖s • v‖ = s * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have e2 : ‖s • v‖⁻¹ • (s • v) = ‖v‖⁻¹ • v := by
    rw [e1, smul_smul, mul_inv, mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  rw [tauS, e2, e1]

/-- Derivative along the ray: `D exp(v) v = |v| p(v)` -/
lemma expS_radial (hn : 𝒩.mem n) (x : E3) {v : E3} (hv : v ≠ 0) {G' : E3 →L[ℝ] E3}
    (hG : HasFDerivAt (expS n x) G' v) : G' v = ‖v‖ • pS n x v := by
  obtain ⟨hz, -⟩ := traj_spec hn.nic (x, n x • (‖v‖⁻¹ • v))
  have hG1 : HasFDerivAt (expS n x) G' ((1:ℝ) • v) := by rw [one_smul]; exact hG
  have hsm : HasDerivAt (fun s : ℝ => s • v) v 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const v
  have h1 : HasDerivAt (fun s : ℝ => expS n x (s • v)) (G' v) 1 := by
    have := hG1.comp_hasDerivAt (1:ℝ) hsm
    exact this
  have hm : HasDerivAt (fun s : ℝ => s * ‖v‖) ‖v‖ 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).mul_const ‖v‖
  have h2 : HasDerivAt (fun s : ℝ => (traj n (x, n x • (‖v‖⁻¹ • v)) (s * ‖v‖)).1)
      (‖v‖ • (traj n (x, n x • (‖v‖⁻¹ • v)) (1 * ‖v‖)).2) 1 := (hz.d1 _).scomp 1 hm
  have hE : (fun s : ℝ => expS n x (s • v)) =ᶠ[𝓝 1]
      fun s : ℝ => (traj n (x, n x • (‖v‖⁻¹ • v)) (s * ‖v‖)).1 := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with s hs
    exact expS_smul hn x v hs.le
  have h3 := (h2.congr_of_eventuallyEq hE).unique h1
  rw [← h3, one_mul, pS]

set_option maxHeartbeats 800000 in
/-- The derivative of `Ξ_x` and its determinant -/
theorem Xi_det (hn : 𝒩.mem n) (x : E3) {v : E3} (hv : v ≠ 0) {G' : E3 →L[ℝ] E3}
    (hG : HasFDerivAt (expS n x) G' v) : ∃ X' : E3 →L[ℝ] E3, HasFDerivAt (Xi n x) X' v ∧
      X'.det = (tauS n x v * n x * ‖v‖⁻¹) ^ 2 * (n x * n (expS n x v) ^ 2) := by
  have hL : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨hz, -⟩ := traj_spec hn.nic (x, n x • (‖v‖⁻¹ • v))
  have hT := tau_fderiv hn x hv hG
  obtain ⟨c, hcd⟩ : ∃ c : E3 → ℝ, c = fun w => tauS n x w * n x * ‖w‖⁻¹ := ⟨_, rfl⟩
  have hnd : DifferentiableAt ℝ (fun w : E3 => ‖w‖) v :=
    (differentiableAt_id (x := v)).norm ℝ hv
  have hcdiff : DifferentiableAt ℝ c v := by
    rw [hcd]
    exact (hT.differentiableAt.mul_const (n x)).mul (hnd.inv hL.ne')
  have hc := hcdiff.hasFDerivAt
  have hX : HasFDerivAt (fun w => c w • w)
      (c v • ContinuousLinearMap.id ℝ E3 + (fderiv ℝ c v).smulRight v) v := hc.smul (hasFDerivAt_id v)
  have hXi : Xi n x = fun w => c w • w := by
    funext w
    rw [Xi, hcd, smul_smul]
  rw [hXi]
  refine ⟨_, hX, ?_⟩
  rw [det_rank1]
  -- the derivative of `c` along the ray
  have hk : Continuous fun σ => n (traj n (x, n x • (‖v‖⁻¹ • v)) σ).1 ^ 2 :=
    (hn.nic.cont.comp hz.cont.fst).pow 2
  have hc1 : HasFDerivAt c (fderiv ℝ c v) ((1:ℝ) • v) := by rw [one_smul]; exact hc
  have hsm : HasDerivAt (fun s : ℝ => s • v) v 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const v
  have h1 : HasDerivAt (fun s : ℝ => c (s • v)) (fderiv ℝ c v v) 1 := hc1.comp_hasDerivAt 1 hsm
  have hm : HasDerivAt (fun s : ℝ => s * ‖v‖) ‖v‖ 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).mul_const ‖v‖
  have hΘ : HasDerivAt (fun s : ℝ => ∫ σ in (0:ℝ)..s * ‖v‖,
      n (traj n (x, n x • (‖v‖⁻¹ • v)) σ).1 ^ 2)
      (n (traj n (x, n x • (‖v‖⁻¹ • v)) (1 * ‖v‖)).1 ^ 2 * ‖v‖) 1 := by
    have := (hk.integral_hasStrictDerivAt 0 (1 * ‖v‖)).hasDerivAt.comp (1:ℝ) hm
    exact this
  have hinv : HasDerivAt (fun s : ℝ => (s * ‖v‖)⁻¹) (-‖v‖ / (1 * ‖v‖) ^ 2) 1 :=
    hm.inv (by rw [one_mul]; exact hL.ne')
  have h2 := (hΘ.mul_const (n x)).mul hinv
  have hE : (fun s : ℝ => c (s • v)) =ᶠ[𝓝 1] fun s : ℝ =>
      (∫ σ in (0:ℝ)..s * ‖v‖, n (traj n (x, n x • (‖v‖⁻¹ • v)) σ).1 ^ 2) * n x *
        (s * ‖v‖)⁻¹ := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with s hs
    rw [hcd]
    show tauS n x (s • v) * n x * ‖s • v‖⁻¹ = _
    rw [tauS_smul n x hv hs, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have h3 := (h2.congr_of_eventuallyEq hE).unique h1
  rw [← h3, hcd]
  simp only [one_mul]
  show (tauS n x v * n x * ‖v‖⁻¹) ^ 3 + (tauS n x v * n x * ‖v‖⁻¹) ^ 2 *
      (n (expS n x v) ^ 2 * ‖v‖ * n x * ‖v‖⁻¹ + tauS n x v * n x * (-‖v‖ / ‖v‖ ^ 2)) = _
  field_simp
  ring

/-- The mixed second derivatives `∂_y ∇_x (ρ²/2)` -/
noncomputable def Mk (n : E3 → ℝ) (r : ℝ) (x y : E3) : E3 →L[ℝ] E3 :=
  fderiv ℝ (fun y' => ∇ (fun x' => rhoS n r x' y' ^ 2 / 2) x) y

set_option maxHeartbeats 800000 in
/-- **The determinant of the mixed second derivatives** -/
theorem Mk_det (hn : 𝒩.mem n) (hs : SimpleBall n r) (hr0 : 0 < r) {x v : E3}
    (hx : ‖x‖ < r) (hv : v ≠ 0) (hy : ‖expS n x v‖ < r) :
    HasFDerivAt (expS n x) (fderiv ℝ (expS n x) v) v ∧
    |(fderiv ℝ (expS n x) v).det| * |(Mk n r x (expS n x v)).det| =
      (tauS n x v * n x * ‖v‖⁻¹) ^ 2 * (n x * n (expS n x v) ^ 2) := by
  have hseg := seg_in hn hx.le hy.le
  have hyx := no_loop hn hs hr0 hx.le hv hseg
  have hvS := vS_eq hn hs hr0 hx.le hv hy.le
  obtain ⟨A, hA1, hA2⟩ := vS_fderiv hn hs hr0 hx.le hy hyx
  rw [hvS] at hA1
  have hfd : fderiv ℝ (expS n x) v = A := hA1.fderiv
  obtain ⟨X', hX1, hX2⟩ := Xi_det hn x hv hA1
  have hX1' : HasFDerivAt (Xi n x) X' (vS n r x (expS n x v)) := by rw [hvS]; exact hX1
  have hcomp : HasFDerivAt (fun y' => Xi n x (vS n r x y')) (X'.comp (A.symm : E3 →L[ℝ] E3))
      (expS n x v) := hX1'.comp (expS n x v) hA2
  have hball : ∀ᶠ y' in 𝓝 (expS n x v), ‖y'‖ < r :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hy
  have hne : ∀ᶠ y' in 𝓝 (expS n x v), y' ≠ x :=
    (continuousAt_id (x := expS n x v)).eventually_ne hyx
  have hE : (fun y' => ∇ (fun x' => rhoS n r x' y' ^ 2 / 2) x) =ᶠ[𝓝 (expS n x v)]
      fun y' => -Xi n x (vS n r x y') := by
    filter_upwards [hball, hne] with y' h2 h3
    exact grad_rho_sq hn hs hr0 hx h2.le h3
  have hMk : Mk n r x (expS n x v) = -(X'.comp (A.symm : E3 →L[ℝ] E3)) :=
    (hcomp.neg.congr_of_eventuallyEq hE).fderiv
  refine ⟨by rw [hfd]; exact hA1, ?_⟩
  have hdn : (-(X'.comp (A.symm : E3 →L[ℝ] E3))).det =
      -(X'.det * (A.symm : E3 →L[ℝ] E3).det) := by
    have e : ((-(X'.comp (A.symm : E3 →L[ℝ] E3)) : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
        (-1 : ℝ) • ((X' : E3 →ₗ[ℝ] E3) ∘ₗ ((A.symm : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)) := by
      ext w; simp
    rw [ContinuousLinearMap.det, e, LinearMap.det_smul, LinearMap.det_comp,
      finrank_euclideanSpace_fin]
    simp only [ContinuousLinearMap.det]
    ring
  have hAA : (A : E3 →L[ℝ] E3).det * (A.symm : E3 →L[ℝ] E3).det = 1 := by
    have e : ((A : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) ∘ₗ ((A.symm : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) =
        LinearMap.id := by
      ext w; simp
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp, e,
      LinearMap.det_id]
  have hXn : 0 ≤ X'.det := by
    rw [hX2]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (hn.nic.pos x).le (sq_nonneg _))
  rw [hMk, hdn, hfd, abs_neg, abs_mul, ← hX2]
  calc |(A : E3 →L[ℝ] E3).det| * (|X'.det| * |(A.symm : E3 →L[ℝ] E3).det|)
      = |X'.det| * |(A : E3 →L[ℝ] E3).det * (A.symm : E3 →L[ℝ] E3).det| := by
        rw [abs_mul]; ring
    _ = X'.det := by rw [hAA, abs_one, mul_one, abs_of_nonneg hXn]

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.det_rank1
#print axioms PaperVerify.IM3.Xi_det
#print axioms PaperVerify.IM3.Mk_det
