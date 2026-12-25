import PaperVerify.IM8SphereRot

/-!
# The space of spherical harmonics of degree `l`, its rotation invariance, and the addition theorem

* `polyFun P`: the restriction to `S²` of a polynomial `P ∈ ℝ[x₁,x₂,x₃]`;
* `td_bind_le`: if every `hᵢ` has degree `≤ 1`, then `deg P(h) ≤ deg P`; `polyFun_rot`: `P|_{S²} ∘ R = (P∘R)|_{S²}`;
* `Pspan l` (restrictions of polynomials of degree `≤ l`) and `Plow l` (degree `< l`) are invariant under linear
  isometries;
* **`Hl l`** `= Pspan l ⊖ Plow l` (in `L²(σ)`): the space of spherical harmonics of degree `l`
  (since `P_{≤l}|_{S²} = ⊕_{k≤l} ℋ_k`, this agrees with the restrictions of harmonic homogeneous polynomials of
  degree `l`); **`Hl_invariant`**;
* **`spherical_addition`**: if `Y₀…Y_{n−1}` is an orthonormal basis of `Hl l`, then
  `Σ Yᵢ(x)² = n/σ(S²)` and `|Yᵢ(x)| ≤ √(n/σ(S²))`. For `n = 2l+1` and `σ(S²) = 4π` the sum of squares in degree `l`
  is `(2l+1)/(4π)`.
-/

open MeasureTheory Metric MvPolynomial

namespace PaperVerify.IM8

/-- The restriction of a polynomial to `S²`. -/
noncomputable def polyFun (P : MvPolynomial (Fin 3) ℝ) : S2 → ℝ :=
  fun x => eval (fun i => (x : E3) i) P

theorem polyFun_cont (P : MvPolynomial (Fin 3) ℝ) : Continuous (polyFun P) :=
  (MvPolynomial.continuous_eval P).comp
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)

theorem td_bind_le {σ τ : Type*} (P : MvPolynomial σ ℝ) (h : σ → MvPolynomial τ ℝ)
    (hh : ∀ i, (h i).totalDegree ≤ 1) : (bind₁ h P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun d hd => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (h i ^ d i).totalDegree ≤ ∑ i ∈ d.support, d i := by
        refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
        calc d i * (h i).totalDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (hh i)
          _ = d i := mul_one _
    _ = d.sum (fun _ e => e) := rfl
    _ ≤ P.totalDegree := le_totalDegree hd

theorem eval_bind (x : Fin 3 → ℝ) (h : Fin 3 → MvPolynomial (Fin 3) ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    eval x (bind₁ h P) = eval (fun i => eval x (h i)) P :=
  eval₂Hom_bind₁ _ _ _ _

/-- Substitution of coordinates: `(Rx)ᵢ = Σⱼ R(eⱼ)ᵢ xⱼ`. -/
noncomputable def linSub (R : E3 ≃ₗᵢ[ℝ] E3) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  fun i => ∑ j, C ((R (EuclideanSpace.single j 1)) i) * X j

theorem linSub_deg (R : E3 ≃ₗᵢ[ℝ] E3) (i : Fin 3) : (linSub R i).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

theorem rot_coord (R : E3 ≃ₗᵢ[ℝ] E3) (x : E3) (i : Fin 3) :
    (R x) i = ∑ j, (R (EuclideanSpace.single j 1)) i * x j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
  simp [map_sum, map_smul, mul_comm]

theorem polyFun_rot (R : E3 ≃ₗᵢ[ℝ] E3) (P : MvPolynomial (Fin 3) ℝ) :
    polyFun P ∘ sphRot R = polyFun (bind₁ (linSub R) P) := by
  funext x
  rw [show polyFun (bind₁ (linSub R) P) x =
      eval (fun i => eval (fun j => (x : E3) j) (linSub R i)) P from eval_bind _ _ _]
  show eval (fun i => (R (x : E3)) i) P = _
  refine congrArg (fun v => eval v P) (funext fun i => ?_)
  rw [rot_coord]
  simp [linSub, eval_sum]

theorem span_inv (S : Set (S2 → ℝ)) (hS : ∀ R : E3 ≃ₗᵢ[ℝ] E3, ∀ f ∈ S, f ∘ sphRot R ∈ S)
    (R : E3 ≃ₗᵢ[ℝ] E3) : ∀ f ∈ Submodule.span ℝ S, f ∘ sphRot R ∈ Submodule.span ℝ S := by
  intro f hf
  have hle : Submodule.span ℝ S ≤
      (Submodule.span ℝ S).comap (LinearMap.funLeft ℝ ℝ (sphRot R)) :=
    Submodule.span_le.mpr fun g hg => Submodule.subset_span (hS R g hg)
  exact hle hf

def PolySet (l : ℕ) : Set (S2 → ℝ) := {f | ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree ≤ l ∧ polyFun P = f}
def PolySetLow (l : ℕ) : Set (S2 → ℝ) := {f | ∃ P : MvPolynomial (Fin 3) ℝ, P.totalDegree < l ∧ polyFun P = f}

theorem PolySet_inv (l : ℕ) : ∀ R : E3 ≃ₗᵢ[ℝ] E3, ∀ f ∈ PolySet l, f ∘ sphRot R ∈ PolySet l := by
  rintro R _ ⟨P, hP, rfl⟩
  exact ⟨_, (td_bind_le P _ (linSub_deg R)).trans hP, (polyFun_rot R P).symm⟩

theorem PolySetLow_inv (l : ℕ) :
    ∀ R : E3 ≃ₗᵢ[ℝ] E3, ∀ f ∈ PolySetLow l, f ∘ sphRot R ∈ PolySetLow l := by
  rintro R _ ⟨P, hP, rfl⟩
  exact ⟨_, lt_of_le_of_lt (td_bind_le P _ (linSub_deg R)) hP, (polyFun_rot R P).symm⟩

noncomputable def Pspan (l : ℕ) : Submodule ℝ (S2 → ℝ) := Submodule.span ℝ (PolySet l)
noncomputable def Plow (l : ℕ) : Submodule ℝ (S2 → ℝ) := Submodule.span ℝ (PolySetLow l)

instance : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)

theorem cont_MB {f : S2 → ℝ} (hf : Continuous f) : MB f := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable, C, fun x => by simpa [Real.norm_eq_abs] using hC x (Set.mem_univ x)⟩

theorem span_cont (S : Set (S2 → ℝ)) (hS : ∀ f ∈ S, Continuous f) :
    ∀ f ∈ Submodule.span ℝ S, Continuous f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact hS g hg
  | zero => exact continuous_const
  | add g h _ _ hg hh => exact hg.add hh
  | smul a g _ hg => exact continuous_const.mul hg

theorem Pspan_cont (l : ℕ) : ∀ f ∈ Pspan l, Continuous f :=
  span_cont _ (by rintro _ ⟨P, -, rfl⟩; exact polyFun_cont P)

theorem Plow_cont (l : ℕ) : ∀ f ∈ Plow l, Continuous f :=
  span_cont _ (by rintro _ ⟨P, -, rfl⟩; exact polyFun_cont P)

/-- **The space of spherical harmonics of degree `l`**: the part of `P_{≤l}|_{S²}` orthogonal to `P_{<l}|_{S²}`. -/
noncomputable def Hl (l : ℕ) : Submodule ℝ (S2 → ℝ) where
  carrier := {f | f ∈ Pspan l ∧ ∀ u ∈ Plow l, ∫ x, f x * u x ∂sigma2 = 0}
  zero_mem' := ⟨(Pspan l).zero_mem, fun u _ => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨(Pspan l).add_mem hf hg, fun u hu => ?_⟩
    have i1 := ((cont_MB (Pspan_cont l f hf)).mul (cont_MB (Plow_cont l u hu))).integrable
      (μ := sigma2)
    have i2 := ((cont_MB (Pspan_cont l g hg)).mul (cont_MB (Plow_cont l u hu))).integrable
      (μ := sigma2)
    simp only [Pi.add_apply, add_mul]
    rw [integral_add i1 i2, hf' u hu, hg' u hu, add_zero]
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨(Pspan l).smul_mem c hf, fun u hu => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, hf' u hu, mul_zero]

theorem Hl_cont (l : ℕ) : ∀ f ∈ Hl l, Continuous f := fun f hf => Pspan_cont l f hf.1

/-- **The space of spherical harmonics is invariant under linear isometries.** -/
theorem Hl_invariant (l : ℕ) (R : E3 ≃ₗᵢ[ℝ] E3) : ∀ f ∈ Hl l, f ∘ sphRot R ∈ Hl l := by
  rintro f ⟨hf, hf'⟩
  refine ⟨span_inv _ (PolySet_inv l) R f hf, ?_⟩
  have := perp_invariant (Plow l) (fun R' u hu => span_inv _ (PolySetLow_inv l) R' u hu) hf' R
  intro u hu
  exact this u hu

/-- **The addition theorem for spherical harmonics.** -/
theorem spherical_addition (l : ℕ) {n : ℕ} (Y : Fin n → S2 → ℝ) (hON : ON sigma2 Y)
    (hspan : Submodule.span ℝ (Set.range Y) = Hl l) (x : S2) :
    ∑ i, Y i x ^ 2 = n / sigma2.real Set.univ ∧
      ∀ i, |Y i x| ≤ Real.sqrt (n / sigma2.real Set.univ) := by
  have hY : ∀ i, MB (Y i) := fun i =>
    cont_MB (Hl_cont l (Y i) (hspan ▸ Submodule.subset_span ⟨i, rfl⟩))
  exact sphere_addition (Hl l) (Hl_invariant l) Y hY hON hspan x

end PaperVerify.IM8

#print axioms PaperVerify.IM8.td_bind_le
#print axioms PaperVerify.IM8.Hl_invariant
#print axioms PaperVerify.IM8.spherical_addition
