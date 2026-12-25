import Mathlib

/-!
# Fredholm theory for the volume potential equation: abstract part (operators)

The part that does not depend on the particular kernel. `X` is a complex Banach space (`L²(D)` in the applications),
`V` is a compact operator (the integral operator with kernel `Φ`), `Q q` is multiplication by `q`, and `B` is the
bilinear integral pairing.

* `isUnit_one_sub_of_injective`: Fredholm alternative: if `I − T` is injective, it is invertible;
* `uniform_inverse`: if the parameter ranges over a compact space and `T q` is continuous in operator norm, the
  inverse is continuous and uniformly bounded;
* `pairing_symm`: reciprocity `B ψ (Q R φ) = B φ (Q R ψ)`, `R = (I − VQ)^{-1}`;
* `pairing_differentiableOn`: `(x,y) ↦ B (ψ x) (S (φ y))` is jointly holomorphic;
* `pairing_norm_le`: the bound;
* `analytic_abstract`: the combined statement (uniform bound and continuity in `q`).

The concrete inputs (compactness of `V` on `L²(D)`, injectivity of `I − VQ`, and the properties of the free
kernel) are treated separately.
-/

open Topology

namespace PaperVerify.IM8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Fredholm alternative: if `T` is compact and `T v = v` implies `v = 0`, then `1 − T` is invertible. -/
lemma isUnit_one_sub_of_injective {T : X →L[ℂ] X} (hT : IsCompactOperator T)
    (hinj : ∀ v, T v = v → v = 0) : IsUnit (1 - T) := by
  rcases hT.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℂ) ≠ 0) with h | h
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact absurd (hinj v (by simpa using hv.apply_eq_smul)) hv.2
  · rw [spectrum.mem_resolventSet_iff] at h
    simpa using h

/-- Continuity and uniform bounds of the inverse over a compact parameter space. -/
theorem uniform_inverse {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (T : P → X →L[ℂ] X) (hc : Continuous T) (hu : ∀ q, IsUnit (1 - T q)) :
    Continuous (fun q => Ring.inverse (1 - T q)) ∧
      ∃ Λ : ℝ, ∀ q, ‖Ring.inverse (1 - T q)‖ ≤ Λ := by
  have hcont : Continuous (fun q => Ring.inverse (1 - T q)) := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have h1 : ContinuousAt Ring.inverse (1 - T q) := by
      have := NormedRing.inverse_continuousAt (hu q).unit
      rwa [IsUnit.unit_spec] at this
    exact ContinuousAt.comp (f := fun q => 1 - T q) h1 (continuous_const.sub hc).continuousAt
  refine ⟨hcont, ?_⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact ⟨C, fun q => hC q (Set.mem_univ q)⟩

/-- Reciprocity. -/
theorem pairing_symm (B : X →L[ℂ] X →L[ℂ] ℂ) (hB : ∀ a b, B a b = B b a)
    (V Q : X →L[ℂ] X) (hV : ∀ a b, B (V a) b = B a (V b)) (hQ : ∀ a b, B (Q a) b = B a (Q b))
    (hu : IsUnit (1 - V * Q)) (φ ψ : X) :
    B ψ (Q (Ring.inverse (1 - V * Q) φ)) = B φ (Q (Ring.inverse (1 - V * Q) ψ)) := by
  have hR : ∀ f : X, Ring.inverse (1 - V * Q) f - V (Q (Ring.inverse (1 - V * Q) f)) = f := by
    intro f
    have := congrArg (fun S : X →L[ℂ] X => S f) (Ring.mul_inverse_cancel _ hu)
    simpa using this
  obtain ⟨u, hu1⟩ : ∃ u, Ring.inverse (1 - V * Q) φ = u := ⟨_, rfl⟩
  obtain ⟨w, hw1⟩ : ∃ w, Ring.inverse (1 - V * Q) ψ = w := ⟨_, rfl⟩
  have hφ := hR φ
  have hψ := hR ψ
  rw [hu1] at hφ ⊢
  rw [hw1] at hψ ⊢
  rw [← hφ, ← hψ]
  simp only [map_sub, ContinuousLinearMap.sub_apply]
  rw [hB w (Q u), hQ u w, hV (Q w) (Q u), hB (Q w) (V (Q u))]

/-- Joint holomorphy. -/
theorem pairing_differentiableOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (B : X →L[ℂ] X →L[ℂ] ℂ) (S : X →L[ℂ] X)
    {U : Set E} {U' : Set F} {ψ : E → X} {φ : F → X} (hψ : DifferentiableOn ℂ ψ U)
    (hφ : DifferentiableOn ℂ φ U') :
    DifferentiableOn ℂ (fun p : E × F => B (ψ p.1) (S (φ p.2))) (U ×ˢ U') := by
  intro p hp
  have h1 : DifferentiableWithinAt ℂ (fun p : E × F => ψ p.1) (U ×ˢ U') p :=
    (hψ p.1 hp.1).comp p differentiableWithinAt_fst (fun x hx => hx.1)
  have h2 : DifferentiableWithinAt ℂ (fun p : E × F => S (φ p.2)) (U ×ˢ U') p :=
    S.differentiableAt.comp_differentiableWithinAt p
      ((hφ p.2 hp.2).comp p differentiableWithinAt_snd (fun x hx => hx.2))
  exact (B.isBoundedBilinearMap.differentiableAt (ψ p.1, S (φ p.2))).comp_differentiableWithinAt
    p (h1.prodMk h2)

/-- The bound. -/
theorem pairing_norm_le (B : X →L[ℂ] X →L[ℂ] ℂ) (Q R : X →L[ℂ] X) (φ ψ : X) :
    ‖B ψ (Q (R φ))‖ ≤ ‖B‖ * ‖Q‖ * ‖R‖ * ‖φ‖ * ‖ψ‖ := by
  have h1 := B.le_opNorm₂ ψ (Q (R φ))
  have h2 : ‖Q (R φ)‖ ≤ ‖Q‖ * ‖R‖ * ‖φ‖ := by
    calc ‖Q (R φ)‖ ≤ ‖Q‖ * ‖R φ‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (‖R‖ * ‖φ‖) := mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)
      _ = ‖Q‖ * ‖R‖ * ‖φ‖ := by ring
  calc ‖B ψ (Q (R φ))‖ ≤ ‖B‖ * ‖ψ‖ * ‖Q (R φ)‖ := h1
    _ ≤ ‖B‖ * ‖ψ‖ * (‖Q‖ * ‖R‖ * ‖φ‖) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (ContinuousLinearMap.opNorm_nonneg B) (norm_nonneg ψ))
    _ = _ := by ring

/-- **The combined operator statement**: let `V` be compact, let `q ↦ Q q` be continuous in operator norm on a
compact parameter space, and let all `I − V Q_q` be injective. Then `I − V Q_q` is invertible,
`q ↦ Q_q (I − V Q_q)^{-1}` is continuous, and `|B ψ (Q_q (I − V Q_q)^{-1} φ)| ≤ Λ ‖φ‖ ‖ψ‖` with `Λ` independent
of `q`. -/
theorem analytic_abstract {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (B : X →L[ℂ] X →L[ℂ] ℂ) {V : X →L[ℂ] X} (hV : IsCompactOperator V)
    (Q : P → X →L[ℂ] X) (hQ : Continuous Q) (hinj : ∀ q v, V (Q q v) = v → v = 0) :
    (∀ q, IsUnit (1 - V * Q q)) ∧
      Continuous (fun q => Q q * Ring.inverse (1 - V * Q q)) ∧
      ∃ Λ : ℝ, ∀ q φ ψ, ‖B ψ (Q q (Ring.inverse (1 - V * Q q) φ))‖ ≤ Λ * ‖φ‖ * ‖ψ‖ := by
  have hu : ∀ q, IsUnit (1 - V * Q q) := fun q =>
    isUnit_one_sub_of_injective (hV.comp_clm (Q q)) (fun v hv => hinj q v hv)
  obtain ⟨hcont, Λ, hΛ⟩ := uniform_inverse (fun q => V * Q q) (continuous_const.mul hQ) hu
  refine ⟨hu, hQ.mul hcont, ?_⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hQ.continuousOn
  refine ⟨‖B‖ * C * Λ, fun q φ ψ => ?_⟩
  have h := pairing_norm_le B (Q q) (Ring.inverse (1 - V * Q q)) φ ψ
  have hCq := hC q (Set.mem_univ q)
  have hΛq := hΛ q
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hCq
  have h3 : ‖B‖ * ‖Q q‖ * ‖Ring.inverse (1 - V * Q q)‖ ≤ ‖B‖ * C * Λ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hCq (ContinuousLinearMap.opNorm_nonneg B)) hΛq
      (ContinuousLinearMap.opNorm_nonneg _)
      (mul_nonneg (ContinuousLinearMap.opNorm_nonneg B) hC0)
  calc _ ≤ ‖B‖ * ‖Q q‖ * ‖Ring.inverse (1 - V * Q q)‖ * ‖φ‖ * ‖ψ‖ := h
    _ ≤ ‖B‖ * C * Λ * ‖φ‖ * ‖ψ‖ := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h3 (norm_nonneg φ)) (norm_nonneg ψ)
        linarith

end PaperVerify.IM8

#print axioms PaperVerify.IM8.pairing_symm
#print axioms PaperVerify.IM8.pairing_differentiableOn
#print axioms PaperVerify.IM8.analytic_abstract
