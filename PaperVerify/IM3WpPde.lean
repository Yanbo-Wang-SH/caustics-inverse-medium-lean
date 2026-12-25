import PaperVerify.IM3Wp
import PaperVerify.PDE.Laplace

/-!
# The equation satisfied by the Gaussian wave packet

`ψ_σ(x) = A(σ) exp{ik[S(σ) + p·y + ½ yᵀMy]}`, `y = x − x(σ)`, `M = YX⁻¹`, `S' = |p|²`, `A' = −½ tr M A`.
**`wps_pde`**: `(Δ + k²n²)ψ + 2ik ∂_σψ = k² ρ ψ`,
`ρ = n(x)² − n(x(σ))² − 2 (n∇n)(x(σ))·y − yᵀWy` (the second-order Taylor remainder of `n²`).
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- The quadratic form `yᵀMy` -/
noncomputable def qf (M : Mt) (y : E3) : ℂ := ∑ i, ∑ j, (y i : ℂ) * M i j * (y j : ℂ)

lemma qf_eq (M : Mt) (y : E3) : qf M y = inner ℂ (cv y) (Matrix.toEuclideanCLM (𝕜 := ℂ) M (cv y)) := by
  rw [cv, Matrix.toEuclideanCLM_toLp, PiLp.inner_apply, qf]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, RCLike.inner_apply, Complex.conj_ofReal, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma qf_norm (M : Mt) (y : E3) : ‖qf M y‖ ≤ ‖M‖ * ‖y‖ ^ 2 := by
  rw [qf_eq]
  refine (norm_inner_le_norm _ _).trans ?_
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm (cv y)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h
  calc _ ≤ ‖cv y‖ * (‖M‖ * ‖cv y‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by rw [cv_norm]; ring

/-- The phase -/
noncomputable def ph (S : ℝ) (p : E3) (M : Mt) (y : E3) : ℂ :=
  (S : ℂ) + (∑ i, (p i : ℂ) * (y i : ℂ)) + qf M y / 2

/-- A general Gaussian wave packet -/
noncomputable def gp (k : ℝ) (A : ℂ) (S : ℝ) (x0 p : E3) (M : Mt) (x : E3) : ℂ :=
  A * Complex.exp (Complex.I * k * ph S p M (x - x0))

lemma gp_smooth (k : ℝ) (A : ℂ) (S : ℝ) (x0 p : E3) (M : Mt) : ContDiff ℝ ∞ (gp k A S x0 p M) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun x : E3 => (((x - x0) i : ℝ) : ℂ) := fun i => by
    refine Complex.ofRealCLM.contDiff.comp ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).contDiff.comp (contDiff_id.sub contDiff_const)
  unfold gp ph qf
  refine contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul ?_))
  refine (contDiff_const.add (ContDiff.sum fun i _ => contDiff_const.mul (hc i))).add
    (ContDiff.div_const (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      ((hc i).mul contDiff_const).mul (hc j)) _)

/-- The second derivative in the direction `v` -/
lemma snd_dir {f : E3 → ℂ} (hf : ContDiff ℝ 2 f) (x v : E3) {g' : ℝ → ℂ} {g'' : ℂ}
    (h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x + t • v)) (g' t) t) (h2 : HasDerivAt g' g'' 0) :
    fderiv ℝ (fderiv ℝ f) x v v = g'' := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have e1 : ∀ t, g' t = fderiv ℝ f (x + t • v) v := fun t =>
    (h1 t).unique (((hf.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t (hl t))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (x + (0 : ℝ) • v) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) _
  have h3 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hl 0)
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have h5 := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
    rw [zero_smul, add_zero] at h5
    exact h5
  rw [show g' = fun t => fderiv ℝ f (x + t • v) v from funext e1] at h2
  exact h4.unique h2

lemma lap_basis (f : E3 → ℂ) (x : E3) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp [iteratedFDeriv_two_apply]

/-- `a_i = p_i + (My)_i` -/
noncomputable def ai (p : E3) (M : Mt) (y : E3) (i : Fin 3) : ℂ := (p i : ℂ) + ∑ j, M i j * (y j : ℂ)

lemma ph_line (S : ℝ) (p : E3) {M : Mt} (hM : Mᵀ = M) (y : E3) (i : Fin 3) (t : ℝ) :
    ph S p M (y + t • EuclideanSpace.single i 1) = ph S p M y + t * ai p M y i + t ^ 2 / 2 * M i i := by
  have hs : ∀ a b, M a b = M b a := fun a b => by
    conv_lhs => rw [← hM]
    rfl
  simp only [ph, qf, ai, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]
  fin_cases i <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, if_true, Fin.reduceEq, if_false,
      one_ne_zero, zero_ne_one]
    push_cast
    rw [hs 1 0, hs 2 0, hs 2 1]
    ring

/-- `Δψ = ψ Σ_i [(ik a_i)² + ik M_ii]` -/
lemma gp_lap (k : ℝ) (A : ℂ) (S : ℝ) (x0 p : E3) {M : Mt} (hM : Mᵀ = M) (x : E3) :
    Δ (gp k A S x0 p M) x = gp k A S x0 p M x *
      ∑ i, ((Complex.I * k * ai p M (x - x0) i) ^ 2 + Complex.I * k * M i i) := by
  rw [lap_basis, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set y := x - x0 with hy
  set c := Complex.I * k with hc
  have e : ∀ t : ℝ, gp k A S x0 p M (x + t • EuclideanSpace.single i 1) =
      A * Complex.exp (c * (ph S p M y + t * ai p M y i + t ^ 2 / 2 * M i i)) := fun t => by
    rw [gp, ← ph_line S p hM y i t, hy]; congr 4; abel
  have ht : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t => Complex.ofRealCLM.hasDerivAt
  have hin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c * (ph S p M y + t * ai p M y i + (t : ℂ) ^ 2 / 2 * M i i))
      (c * (ai p M y i + t * M i i)) t := fun t => by
    have h1 := (((ht t).mul_const (ai p M y i)).const_add (ph S p M y)).add
      ((((ht t).pow 2).div_const 2).mul_const (M i i))
    refine (h1.const_mul c).congr_deriv ?_
    push_cast; ring
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => gp k A S x0 p M (x + t • EuclideanSpace.single i 1))
      (A * Complex.exp (c * (ph S p M y + t * ai p M y i + (t : ℂ) ^ 2 / 2 * M i i)) *
        (c * (ai p M y i + t * M i i))) t := fun t => by
    simp_rw [e]
    refine ((hin t).cexp.const_mul A).congr_deriv ?_
    ring
  refine snd_dir (contDiff_infty.1 (gp_smooth k A S x0 p M) 2) x _ h1 ?_
  have h2 : HasDerivAt (fun t : ℝ => c * (ai p M y i + t * M i i)) (c * M i i) 0 := by
    refine ((((ht 0).mul_const (M i i)).const_add (ai p M y i)).const_mul c).congr_deriv ?_
    ring
  refine (((hin 0).cexp.const_mul A).mul h2).congr_deriv ?_
  simp only [gp, Complex.ofReal_zero, ← hy, ← hc]
  ring_nf

/-- The algebraic part of the wave-packet equation -/
lemma alg_pde (ψ k : ℂ) (p g y : Fin 3 → ℂ) {m : Mt} (W : Mt) (hs : ∀ a b, m a b = m b a) (N : ℂ) :
    ψ * (∑ i, ((Complex.I * k * (p i + ∑ j, m i j * y j)) ^ 2 + Complex.I * k * m i i)) + k ^ 2 * N * ψ +
      2 * Complex.I * k * (ψ * (-(1 / 2) * m.trace + Complex.I * k *
        ((∑ i, p i ^ 2) + ∑ i, (g i * y i - p i ^ 2) +
          ((∑ i, ∑ j, y i * (W - m * m) i j * y j) - 2 * ∑ i, ∑ j, p i * m i j * y j) / 2))) =
      k ^ 2 * (N - (∑ i, p i ^ 2) - 2 * (∑ i, g i * y i) - ∑ i, ∑ j, y i * W i j * y j) * ψ := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hM2 : ∀ a b, (m * m) a b = ∑ j, m a j * m j b := fun a b => Matrix.mul_apply
  simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply, hM2, Fin.sum_univ_three]
  rw [hs 1 0, hs 2 0, hs 2 1]
  linear_combination (ψ * k ^ 2 * ((p 0 + (m 0 0 * y 0 + m 0 1 * y 1 + m 0 2 * y 2)) ^ 2 +
    (p 1 + (m 0 1 * y 0 + m 1 1 * y 1 + m 1 2 * y 2)) ^ 2 +
    (p 2 + (m 0 2 * y 0 + m 1 2 * y 1 + m 2 2 * y 2)) ^ 2 +
    2 * ((g 0 * y 0 + g 1 * y 1 + g 2 * y 2) +
      ((y 0 * (W 0 0 - (m 0 0 * m 0 0 + m 0 1 * m 0 1 + m 0 2 * m 0 2)) * y 0 +
        y 0 * (W 0 1 - (m 0 0 * m 0 1 + m 0 1 * m 1 1 + m 0 2 * m 1 2)) * y 1 +
        y 0 * (W 0 2 - (m 0 0 * m 0 2 + m 0 1 * m 1 2 + m 0 2 * m 2 2)) * y 2 +
        y 1 * (W 1 0 - (m 0 1 * m 0 0 + m 1 1 * m 0 1 + m 1 2 * m 0 2)) * y 0 +
        y 1 * (W 1 1 - (m 0 1 * m 0 1 + m 1 1 * m 1 1 + m 1 2 * m 1 2)) * y 1 +
        y 1 * (W 1 2 - (m 0 1 * m 0 2 + m 1 1 * m 1 2 + m 1 2 * m 2 2)) * y 2 +
        y 2 * (W 2 0 - (m 0 2 * m 0 0 + m 1 2 * m 0 1 + m 2 2 * m 0 2)) * y 0 +
        y 2 * (W 2 1 - (m 0 2 * m 0 1 + m 1 2 * m 1 1 + m 2 2 * m 1 2)) * y 1 +
        y 2 * (W 2 2 - (m 0 2 * m 0 2 + m 1 2 * m 1 2 + m 2 2 * m 2 2)) * y 2) -
        2 * (p 0 * (m 0 0 * y 0 + m 0 1 * y 1 + m 0 2 * y 2) +
          p 1 * (m 0 1 * y 0 + m 1 1 * y 1 + m 1 2 * y 2) +
          p 2 * (m 0 2 * y 0 + m 1 2 * y 1 + m 2 2 * y 2))) / 2))) * hI

/-! ## The wave packet along the flow -/

section Along

variable {n : E3 → ℝ} {z : ℝ → E3 × E3} {W : ℝ → Mt} {w : ℝ} {X Y : ℝ → Mt}

noncomputable def Mm (X Y : ℝ → Mt) (σ : ℝ) : Mt := Y σ * (X σ)⁻¹

/-- The action `S(σ) = ∫₀^σ |p|²` -/
noncomputable def SS (z : ℝ → E3 × E3) (σ : ℝ) : ℝ := ∫ s in (0:ℝ)..σ, ‖(z s).2‖ ^ 2

/-- `A(σ) = exp(−½∫₀^σ tr M)` -/
noncomputable def AA (X Y : ℝ → Mt) (σ : ℝ) : ℂ :=
  Complex.exp (-(1 / 2) * ∫ s in (0:ℝ)..σ, (Mm X Y s).trace)

noncomputable def wps (k : ℝ) (z : ℝ → E3 × E3) (X Y : ℝ → Mt) (σ : ℝ) (x : E3) : ℂ :=
  gp k (AA X Y σ) (SS z σ) (z σ).1 (z σ).2 (Mm X Y σ) x

/-- The second-order Taylor remainder of `n²` -/
noncomputable def rem (n : E3 → ℝ) (z : ℝ → E3 × E3) (W : ℝ → Mt) (σ : ℝ) (x : E3) : ℂ :=
  ((n x ^ 2 - n (z σ).1 ^ 2 : ℝ) : ℂ) - 2 * ∑ i, ((GF n (z σ).1 i : ℝ) : ℂ) * (((x - (z σ).1) i : ℝ) : ℂ) -
    qf (W σ) (x - (z σ).1)

variable (hz : IsTraj n z) (h : LinSys W w X Y)
include hz h

lemma Mm_cont : Continuous (Mm X Y) := continuous_iff_continuousAt.2 fun σ => (h.M_deriv σ).continuousAt

lemma wps_deriv (k : ℝ) (σ : ℝ) (x : E3) : HasDerivAt (fun σ => wps k z X Y σ x)
    (wps k z X Y σ x * (-(1 / 2) * (Mm X Y σ).trace + Complex.I * k *
      (((‖(z σ).2‖ ^ 2 : ℝ) : ℂ) + ∑ i, (((GF n (z σ).1 i : ℝ) : ℂ) * (((x - (z σ).1) i : ℝ) : ℂ) -
        (((z σ).2 i : ℝ) : ℂ) ^ 2) +
      (qf (W σ - Mm X Y σ * Mm X Y σ) (x - (z σ).1) -
        2 * ∑ i, ∑ j, (((z σ).2 i : ℝ) : ℂ) * Mm X Y σ i j * (((x - (z σ).1) j : ℝ) : ℂ)) / 2))) σ := by
  have hs : ∀ a b, Mm X Y σ a b = Mm X Y σ b a := fun a b => by
    conv_lhs => rw [show Mm X Y σ = (Mm X Y σ)ᵀ from (h.M_symm σ).symm]
    rfl
  have hy : ∀ i : Fin 3, HasDerivAt (fun σ => (((x - (z σ).1) i : ℝ) : ℂ)) (-(((z σ).2 i : ℝ) : ℂ)) σ :=
    fun i => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt σ
      ((hz.d1 σ).const_sub x)
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt σ h1
    refine h2.congr_deriv ?_
    simp
  have hp : ∀ i : Fin 3, HasDerivAt (fun σ => (((z σ).2 i : ℝ) : ℂ)) (((GF n (z σ).1 i : ℝ) : ℂ)) σ :=
    fun i => by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt σ (hz.d2 σ)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt σ h1
  have hM : ∀ i j : Fin 3, HasDerivAt (fun σ => Mm X Y σ i j) ((W σ - Mm X Y σ * Mm X Y σ) i j) σ :=
    fun i j => by
    let L : Mt →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt σ (h.M_deriv σ)
  have hS : HasDerivAt (fun σ => ((SS z σ : ℝ) : ℂ)) ((‖(z σ).2‖ ^ 2 : ℝ) : ℂ) σ := by
    have hc : Continuous fun s => ‖(z s).2‖ ^ 2 := (hz.cont.snd.norm).pow 2
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt σ (hc.integral_hasStrictDerivAt 0 σ).hasDerivAt
  have hA : HasDerivAt (AA X Y) (AA X Y σ * (-(1 / 2) * (Mm X Y σ).trace)) σ := by
    have hc : Continuous fun s => (Mm X Y s).trace := by
      have := Mm_cont hz h
      unfold Matrix.trace
      exact continuous_finsetSum _ fun i _ => (this.matrix_elem i i)
    exact ((hc.integral_hasStrictDerivAt 0 σ).hasDerivAt.const_mul _).cexp
  have hph : HasDerivAt (fun σ => ph (SS z σ) (z σ).2 (Mm X Y σ) (x - (z σ).1))
      (((‖(z σ).2‖ ^ 2 : ℝ) : ℂ) + ∑ i, (((GF n (z σ).1 i : ℝ) : ℂ) * (((x - (z σ).1) i : ℝ) : ℂ) +
        (((z σ).2 i : ℝ) : ℂ) * (-(((z σ).2 i : ℝ) : ℂ))) +
      (∑ i, ∑ j, ((-(((z σ).2 i : ℝ) : ℂ) * Mm X Y σ i j + (((x - (z σ).1) i : ℝ) : ℂ) *
        (W σ - Mm X Y σ * Mm X Y σ) i j) * (((x - (z σ).1) j : ℝ) : ℂ) +
        (((x - (z σ).1) i : ℝ) : ℂ) * Mm X Y σ i j * (-(((z σ).2 j : ℝ) : ℂ)))) / 2) σ := by
    unfold ph qf
    exact (hS.add (HasDerivAt.fun_sum fun i _ => (hp i).mul (hy i))).add
      ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        ((hy i).mul (hM i j)).mul (hy j)).div_const 2)
  have hall := hA.mul ((hph.const_mul (Complex.I * k)).cexp)
  refine hall.congr_deriv ?_
  simp only [wps, gp, qf, Fin.sum_univ_three]
  rw [hs 1 0, hs 2 0, hs 2 1]
  ring

/-- **The wave-packet equation** -/
theorem wps_pde (hn : ∀ σ, ‖(z σ).2‖ = n (z σ).1) (k : ℝ) (σ : ℝ) (x : E3) {ψ' : ℂ}
    (hd : HasDerivAt (fun σ => wps k z X Y σ x) ψ' σ) :
    Δ (wps k z X Y σ) x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * wps k z X Y σ x + 2 * Complex.I * k * ψ' =
      (k : ℂ) ^ 2 * rem n z W σ x * wps k z X Y σ x := by
  have hs : ∀ a b, Mm X Y σ a b = Mm X Y σ b a := fun a b => by
    conv_lhs => rw [show Mm X Y σ = (Mm X Y σ)ᵀ from (h.M_symm σ).symm]
    rfl
  rw [hd.unique (wps_deriv hz h k σ x)]
  have hl : Δ (wps k z X Y σ) x = _ := gp_lap k (AA X Y σ) (SS z σ) (z σ).1 (z σ).2 (h.M_symm σ) x
  rw [hl]
  have hp2 : ((‖(z σ).2‖ ^ 2 : ℝ) : ℂ) = ∑ i, (((z σ).2 i : ℝ) : ℂ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  have hn2 : ((n (z σ).1 ^ 2 : ℝ) : ℂ) = ∑ i, (((z σ).2 i : ℝ) : ℂ) ^ 2 := by rw [← hp2, hn]
  change wps k z X Y σ x * _ + _ + _ = _
  have := alg_pde (wps k z X Y σ x) k (fun i => (((z σ).2 i : ℝ) : ℂ))
    (fun i => ((GF n (z σ).1 i : ℝ) : ℂ)) (fun i => (((x - (z σ).1) i : ℝ) : ℂ)) (W σ) hs
    ((n x ^ 2 : ℝ) : ℂ)
  rw [rem, hp2, Complex.ofReal_sub, hn2, Complex.ofReal_mul, Complex.ofReal_pow k 2]
  exact this

end Along

end PaperVerify.IM3

#print axioms PaperVerify.IM3.wps_pde
