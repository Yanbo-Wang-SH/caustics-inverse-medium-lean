import PaperVerify.IM8AddThm
import PaperVerify.IM8E3

/-!
# Rotations, surface measure and the addition theorem on the unit sphere `S²`

`S² ⊂ ℝ³` (`EuclideanSpace ℝ (Fin 3)`), `σ = volume.toSphere` (the surface measure of Mathlib,
`σ(S²) = 3·|B₁|`).
* `sphRot R`: the measurable equivalence of `S²` induced by a linear isometry `R`;
* **`sphRot_mp`**: `σ` is invariant under every `sphRot R`;
* `sphRot_trans`: the action is transitive (a Householder reflection sends `x₀` to any given `x`);
* **`perp_invariant`**: the orthogonal complement (`∫ f u dσ = 0`) in a function space of an invariant subspace `U` is
  invariant; hence the orthogonal complement of the part of degree `l−2` in the restrictions of homogeneous
  polynomials of degree `l`, that is, the spherical harmonics of degree `l`, is invariant;
* **`sphere_addition`**: if `W` is invariant under all `sphRot R` and `Y` is an orthonormal basis of `W` (`n = dim W`),
  then `Σ Yᵢ(x)² = n/σ(S²)` and `|Yᵢ(x)| ≤ √(n/σ(S²))`.
-/

open MeasureTheory Metric
open scoped Pointwise

namespace PaperVerify.IM8

noncomputable abbrev S2 := Metric.sphere (0 : E3) 1

noncomputable def sigma2 : Measure S2 := (volume : Measure E3).toSphere

instance : IsFiniteMeasure sigma2 := by unfold sigma2; infer_instance

theorem norm_R (R : E3 ≃ₗᵢ[ℝ] E3) (x : S2) : R (x : E3) ∈ Metric.sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, R.norm_map]; exact mem_sphere_zero_iff_norm.mp x.2

/-- The action of a linear isometry on the sphere (a homeomorphism). -/
noncomputable def sphRotH (R : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ₜ S2 where
  toFun x := ⟨R x, norm_R R x⟩
  invFun x := ⟨R.symm x, norm_R R.symm x⟩
  left_inv x := by ext1; simp
  right_inv x := by ext1; simp
  continuous_toFun := (R.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (R.symm.continuous.comp continuous_subtype_val).subtype_mk _

noncomputable def sphRot (R : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ᵐ S2 := (sphRotH R).toMeasurableEquiv

@[simp] theorem sphRot_val (R : E3 ≃ₗᵢ[ℝ] E3) (x : S2) : ((sphRot R x : S2) : E3) = R x := rfl

theorem img_pre (R : E3 ≃ₗᵢ[ℝ] E3) (s : Set S2) :
    ((↑) '' ((sphRot R) ⁻¹' s) : Set E3) = R ⁻¹' ((↑) '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨sphRot R x, hx, rfl⟩
  · rintro ⟨z, hz, hzy⟩
    have hy : y ∈ Metric.sphere (0 : E3) 1 := by
      rw [mem_sphere_zero_iff_norm, ← R.norm_map, ← hzy]; exact mem_sphere_zero_iff_norm.mp z.2
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    have : sphRot R ⟨y, hy⟩ = z := Subtype.ext (by simp [hzy])
    show sphRot R ⟨y, hy⟩ ∈ s
    rw [this]; exact hz

theorem smul_pre (R : E3 ≃ₗᵢ[ℝ] E3) (A : Set E3) :
    Set.Ioo (0 : ℝ) 1 • (R ⁻¹' A) = R ⁻¹' (Set.Ioo (0 : ℝ) 1 • A) := by
  ext y
  simp only [Set.mem_smul, Set.mem_preimage]
  constructor
  · rintro ⟨t, ht, b, hb, rfl⟩
    exact ⟨t, ht, R b, hb, by rw [R.map_smul]⟩
  · rintro ⟨t, ht, a, ha, hay⟩
    refine ⟨t, ht, R.symm a, by simpa using ha, ?_⟩
    rw [← R.symm.map_smul, hay, R.symm_apply_apply]

/-- **The surface measure is invariant under linear isometries.** -/
theorem sphRot_mp (R : E3 ≃ₗᵢ[ℝ] E3) : MeasurePreserving (sphRot R) sigma2 sigma2 := by
  refine ⟨(sphRot R).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphRot R).measurable hs, sigma2, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((sphRot R).measurable hs), img_pre, smul_pre]
  congr 1
  have hRm : MeasurePreserving (R.toHomeomorph.toMeasurableEquiv) volume volume :=
    R.measurePreserving
  exact hRm.measure_preimage_equiv _

theorem sphRot_trans (x₀ x : S2) : ∃ R : E3 ≃ₗᵢ[ℝ] E3, sphRot R x₀ = x := by
  have h : ‖(x₀ : E3)‖ = ‖(x : E3)‖ := by
    rw [mem_sphere_zero_iff_norm.mp x₀.2, mem_sphere_zero_iff_norm.mp x.2]
  exact ⟨_, Subtype.ext (Submodule.reflection_sub h)⟩

theorem sphRot_symm (R : E3 ≃ₗᵢ[ℝ] E3) (x : S2) : sphRot R.symm (sphRot R x) = x :=
  Subtype.ext (by simp)

/-- **The orthogonal complement of an invariant subspace is invariant.** -/
theorem perp_invariant (U : Set (S2 → ℝ)) (hU : ∀ R : E3 ≃ₗᵢ[ℝ] E3, ∀ u ∈ U, u ∘ sphRot R ∈ U)
    {f : S2 → ℝ} (hf : ∀ u ∈ U, ∫ x, f x * u x ∂sigma2 = 0) (R : E3 ≃ₗᵢ[ℝ] E3) :
    ∀ u ∈ U, ∫ x, f (sphRot R x) * u x ∂sigma2 = 0 := by
  intro u hu
  have hu' := hU R.symm u hu
  have e : (fun x => f (sphRot R x) * u x) =
      fun x => (fun y => f y * (u ∘ sphRot R.symm) y) (sphRot R x) := by
    funext x; simp [Function.comp, sphRot_symm]
  rw [e, (sphRot_mp R).integral_comp' (fun y => f y * (u ∘ sphRot R.symm) y)]
  exact hf _ hu'

theorem sigma2_pos : 0 < sigma2.real Set.univ := by
  unfold sigma2
  have hne : (volume : Measure E3).toSphere ≠ 0 := Measure.toSphere_ne_zero _
  rw [measureReal_def]
  exact ENNReal.toReal_pos (Measure.measure_univ_pos.mpr hne).ne' (measure_ne_top _ _)

/-- **The addition theorem on the sphere.** -/
theorem sphere_addition {n : ℕ} (W : Submodule ℝ (S2 → ℝ))
    (hW : ∀ R : E3 ≃ₗᵢ[ℝ] E3, ∀ f ∈ W, f ∘ sphRot R ∈ W)
    (Y : Fin n → S2 → ℝ) (hY : ∀ i, MB (Y i)) (hON : ON sigma2 Y)
    (hspan : Submodule.span ℝ (Set.range Y) = W) (x : S2) :
    ∑ i, Y i x ^ 2 = n / sigma2.real Set.univ ∧
      ∀ i, |Y i x| ≤ Real.sqrt (n / sigma2.real Set.univ) := by
  set G : Set (S2 ≃ᵐ S2) := Set.range sphRot
  have hG : ∀ g ∈ G, MeasurePreserving g sigma2 sigma2 := by
    rintro _ ⟨R, rfl⟩; exact sphRot_mp R
  have hinv : ∀ g ∈ G, ∀ i, (fun x => Y i (g x)) ∈ Submodule.span ℝ (Set.range Y) := by
    rintro _ ⟨R, rfl⟩ i
    rw [hspan]
    exact hW R (Y i) (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  have htrans : ∀ y, ∃ g ∈ G, g x = y := fun y => by
    obtain ⟨R, hR⟩ := sphRot_trans x y; exact ⟨_, ⟨R, rfl⟩, hR⟩
  exact ⟨addition_theorem hY hON G hG hinv x htrans sigma2_pos x,
    fun i => sup_bound hY hON G hG hinv x htrans sigma2_pos i x⟩

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sphRot_mp
#print axioms PaperVerify.IM8.perp_invariant
#print axioms PaperVerify.IM8.sphere_addition
