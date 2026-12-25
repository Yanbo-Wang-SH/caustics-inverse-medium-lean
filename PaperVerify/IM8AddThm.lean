import Mathlib

/-!
# The addition theorem in abstract form

Let `μ` be a finite measure, let `Y₀, …, Y_{n−1}` be bounded measurable real functions that are orthonormal in
`L²(μ)`, and let `V = span Y`.
* `expand`: if `f ∈ V`, then `f = Σᵢ ⟨f, Yᵢ⟩ Yᵢ`;
* **`sum_sq_basis_indep`**: if `Z` is another orthonormal family in `V` of the same size, then
  `Σ Zⱼ(x)² = Σ Yᵢ(x)²` for every `x`;
* `sum_sq_invariant`: if `g` is measure preserving and `Yᵢ ∘ g ∈ V`, then `K(gx) = K(x)`, where `K = Σ Yᵢ²`;
* **`addition_theorem`**: if the action is transitive (every `x` is some `g(x₀)`), then `K ≡ n/μ(X)`;
* **`sup_bound`**: `|Yᵢ(x)| ≤ √(n/μ(X))`.
For `X = S²` with surface measure, `g` a rotation and `V` the spherical harmonics of degree `l` (`n = 2l+1`), this
says that the sum of squares in degree `l` is `(2l+1)/(4π)` and that each function is at most `√((2l+1)/(4π))`.
-/

open MeasureTheory

namespace PaperVerify.IM8

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {n : ℕ}

/-- Measurable and bounded. -/
def MB (f : X → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

theorem MB.mul {f g : X → ℝ} (hf : MB f) (hg : MB g) : MB (fun x => f x * g x) := by
  obtain ⟨hf1, C, hC⟩ := hf; obtain ⟨hg1, D, hD⟩ := hg
  refine ⟨hf1.mul hg1, C * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem MB.integrable {f : X → ℝ} (hf : MB f) : Integrable f μ := by
  obtain ⟨hf1, C, hC⟩ := hf
  exact Integrable.of_bound hf1.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

theorem MB.smul {f : X → ℝ} (hf : MB f) (c : ℝ) : MB (c • f) := by
  obtain ⟨hf1, C, hC⟩ := hf
  refine ⟨hf1.const_mul c, |c| * C, fun x => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

theorem MB.sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i, MB (f i)) :
    MB (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const, 0, fun x => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨h1, C, hC⟩ := hf a; obtain ⟨h2, D, hD⟩ := ih
    refine ⟨h1.add h2, C + D, fun x => ?_⟩
    simp only [Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (hC x) (hD x))

/-- Orthonormal. -/
def ON (μ : Measure X) (Y : Fin n → X → ℝ) : Prop :=
  ∀ i j, ∫ x, Y i x * Y j x ∂μ = (1 : Matrix (Fin n) (Fin n) ℝ) i j

/-- Expansion of a function in `V` in an orthonormal basis. -/
theorem expand {Y : Fin n → X → ℝ} (hY : ∀ i, MB (Y i)) (hON : ON μ Y) {f : X → ℝ}
    (hf : f ∈ Submodule.span ℝ (Set.range Y)) :
    f = ∑ i, (∫ x, f x * Y i x ∂μ) • Y i := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hf
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hfun : (fun x => (∑ j, c j • Y j) x * Y i x) = fun x => ∑ j, c j * (Y j x * Y i x) := by
    funext x; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
  have h1 : ∫ x, (∑ j, c j • Y j) x * Y i x ∂μ = c i := by
    rw [hfun, integral_finsetSum _ (fun j _ => ((hY j).mul (hY i)).integrable.const_mul (c j))]
    have hON' : ∀ a b, ∫ x, Y a x * Y b x ∂μ = (1 : Matrix (Fin n) (Fin n) ℝ) a b := hON
    simp_rw [integral_const_mul, hON', Matrix.one_apply]
    simp
  exact h1.symm

/-- **The sum of squares does not depend on the choice of the orthonormal basis.** -/
theorem sum_sq_basis_indep {Y Z : Fin n → X → ℝ} (hY : ∀ i, MB (Y i)) (hON : ON μ Y)
    (hZ : ∀ i, MB (Z i)) (hZON : ON μ Z) (hZV : ∀ j, Z j ∈ Submodule.span ℝ (Set.range Y))
    (x : X) : ∑ j, Z j x ^ 2 = ∑ i, Y i x ^ 2 := by
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => ∫ y, Z j y * Y i y ∂μ with hA
  have hZexp : ∀ j, Z j = ∑ i, A j i • Y i := fun j => expand hY hON (hZV j)
  -- A Aᵀ = 1
  have hAAt : A * A.transpose = 1 := by
    ext j k
    rw [Matrix.mul_apply, ← hZON j k]
    have hfun : (fun y => Z j y * Z k y) = fun y => ∑ i, A k i * (Z j y * Y i y) := by
      funext y
      rw [hZexp k]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hfun, integral_finsetSum _ (fun i _ => ((hZ j).mul (hY i)).integrable.const_mul (A k i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, Matrix.transpose_apply]
    have : A j i = ∫ y, Z j y * Y i y ∂μ := by rw [hA]; rfl
    rw [this]; ring
  have hAtA : A.transpose * A = 1 := mul_eq_one_comm.mp hAAt
  set v : Fin n → ℝ := fun i => Y i x
  have hZx : (fun j => Z j x) = A.mulVec v := by
    funext j
    rw [hZexp j]
    simp [Finset.sum_apply, Matrix.mulVec, dotProduct, v]
  have key : ∑ j, Z j x ^ 2 = (A.mulVec v) ⬝ᵥ (A.mulVec v) := by
    rw [← hZx]; simp [dotProduct, sq]
  rw [key, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hAtA,
    Matrix.one_mulVec]
  simp [dotProduct, sq, v]

/-- The sum of squares is invariant under measure-preserving maps. -/
theorem sum_sq_invariant {Y : Fin n → X → ℝ} (hY : ∀ i, MB (Y i)) (hON : ON μ Y)
    (g : X ≃ᵐ X) (hg : MeasurePreserving g μ μ)
    (hinv : ∀ i, (fun x => Y i (g x)) ∈ Submodule.span ℝ (Set.range Y)) (x : X) :
    ∑ i, Y i (g x) ^ 2 = ∑ i, Y i x ^ 2 := by
  have hZ : ∀ i, MB (fun x => Y i (g x)) := fun i => by
    obtain ⟨h1, C, hC⟩ := hY i
    exact ⟨h1.comp g.measurable, C, fun x => hC (g x)⟩
  have hZON : ON μ (fun i x => Y i (g x)) := by
    intro i j
    rw [← hON i j]
    exact hg.integral_comp' (fun y => Y i y * Y j y)
  exact sum_sq_basis_indep hY hON hZ hZON hinv x

/-- **The addition theorem (abstract form).** -/
theorem addition_theorem {Y : Fin n → X → ℝ} (hY : ∀ i, MB (Y i)) (hON : ON μ Y)
    (G : Set (X ≃ᵐ X)) (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (hinv : ∀ g ∈ G, ∀ i, (fun x => Y i (g x)) ∈ Submodule.span ℝ (Set.range Y))
    (x₀ : X) (htrans : ∀ x, ∃ g ∈ G, g x₀ = x) (hpos : 0 < μ.real Set.univ) (x : X) :
    ∑ i, Y i x ^ 2 = n / μ.real Set.univ := by
  have hconst : ∀ y, ∑ i, Y i y ^ 2 = ∑ i, Y i x₀ ^ 2 := by
    intro y
    obtain ⟨g, hgG, rfl⟩ := htrans y
    exact sum_sq_invariant hY hON g (hG g hgG) (hinv g hgG) x₀
  have hone : ∀ i, ∫ y, Y i y ^ 2 ∂μ = 1 := fun i => by
    rw [show (fun y => Y i y ^ 2) = fun y => Y i y * Y i y by funext y; ring, hON i i,
      Matrix.one_apply_eq]
  have hint : ∫ y, ∑ i, Y i y ^ 2 ∂μ = n := by
    rw [integral_finsetSum _ fun i _ => ((hY i).mul (hY i)).integrable.congr
      (Filter.Eventually.of_forall fun y => by simp [sq])]
    simp [hone]
  have hint2 : ∫ y, ∑ i, Y i y ^ 2 ∂μ = (∑ i, Y i x₀ ^ 2) * μ.real Set.univ := by
    simp_rw [hconst]; rw [integral_const, smul_eq_mul, mul_comm]
  rw [hconst x, eq_div_iff hpos.ne', ← hint2, hint]

theorem sup_bound {Y : Fin n → X → ℝ} (hY : ∀ i, MB (Y i)) (hON : ON μ Y)
    (G : Set (X ≃ᵐ X)) (hG : ∀ g ∈ G, MeasurePreserving g μ μ)
    (hinv : ∀ g ∈ G, ∀ i, (fun x => Y i (g x)) ∈ Submodule.span ℝ (Set.range Y))
    (x₀ : X) (htrans : ∀ x, ∃ g ∈ G, g x₀ = x) (hpos : 0 < μ.real Set.univ) (i : Fin n) (x : X) :
    |Y i x| ≤ Real.sqrt (n / μ.real Set.univ) := by
  rw [← addition_theorem hY hON G hG hinv x₀ htrans hpos x, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun j => Y j x ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.sum_sq_basis_indep
#print axioms PaperVerify.IM8.addition_theorem
#print axioms PaperVerify.IM8.sup_bound
