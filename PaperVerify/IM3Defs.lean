import PaperVerify.IM8SphereRot
import PaperVerify.PDE.Radiation
import PaperVerify.PDE.HelmRep

/-!
# Basic definitions and statements of the two main theorems

Paper: Y. Wang, D. Liao, "Stability of the inverse medium problem at a single high frequency in the
presence of caustics". The numbering is that of the paper.

## Conventions

* `E3 = EuclideanSpace ℝ (Fin 3)`, `Ω = B₁`, `Ω₀ = B_{r₀}`; the unit sphere is `S2`, with surface measure
  `sigma2 = volume.toSphere` (`IM8SphereRot`; for `σ(S²) = 4π` see `IM8SphArea`).
* `CjBound j f M`: `‖D^i f(x)‖ ≤ M` for all `i ≤ j` and all `x`. This differs from `‖f‖_{C^j} ≤ M` in the
  paper by a factor depending only on `j`; wherever it occurs, `M` or `Λ` is universally quantified,
  so the statements are equivalent.
* The class `𝒩^∞` (`CausticClass.mem`) follows Definition 2.1 item by item.
* The scattering Green function `IsScatGreen`: `G = Φ_k(x−y) + G^s(x,y)`, where for every `|y| > r₀`
  `G^s(·,y) ∈ C²`, `(Δ + k²n²)G^s = −k²(n²−1)Φ_k(·−y)`, and the strong radiation condition
  `PDE.Outgoing` holds. Since `n = 1` near `y`, the right-hand side is smooth, and this is the equation
  `ΔG + k²n²G = −δ_y` with the Sommerfeld condition (in strong form). Existence and uniqueness are
  proved in `IM3Green`, so the statements below are not vacuous.
* The difference of the data `δ_k`: the kernel of the difference of the two single layer operators is
  `G^s₁ − G^s₂` (the `Φ_k` terms cancel). The statements do not use the operator norm as a number. They
  are made for every `δ ≥ 0` with `|⟨(𝒮¹−𝒮²)φ, ψ⟩| ≤ δ‖φ‖‖ψ‖` for all `φ, ψ ∈ L²(S²)` (`DataBound`).
  The conclusions of the two main theorems are monotone in `δ`, so this is equivalent to the statement
  for `δ = δ_k`, and it avoids the default value of a supremum. The far-field data are treated in
  the same way (`FarBound`).
-/

open MeasureTheory Metric Laplacian Complex
open scoped ContDiff

namespace PaperVerify.IM3

/-- `ℝ³`. -/
abbrev E3 := PaperVerify.IM8.E3

/-- The unit sphere. -/
noncomputable abbrev S2 := PaperVerify.IM8.S2

/-- The surface measure on the unit sphere. -/
noncomputable abbrev sigma2 : Measure S2 := PaperVerify.IM8.sigma2

/-- `‖f‖_{C^j} ≤ M` (as a supremum bound for each order). -/
def CjBound (j : ℕ) (f : E3 → ℝ) (M : ℝ) : Prop :=
  ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ M

/-- `‖f‖_{L²(Ω)}`, `Ω = B₁`. -/
noncomputable def L2Omega (f : E3 → ℝ) : ℝ :=
  Real.sqrt (∫ x in ball (0 : E3) 1, f x ^ 2)

/-- Condition (NT): `2n² + x·∇(n²) ≥ μ`. -/
def NT (μ : ℝ) (n : E3 → ℝ) : Prop :=
  ∀ x, μ ≤ 2 * n x ^ 2 + fderiv ℝ (fun y => n y ^ 2) x x

/-- Condition (B): `n ∈ C^m`, `‖n‖_{C^m} ≤ M`, `n ≥ n₋`, and `n = 1` outside `Ω₀ = B_{r₀}`. -/
def CondB (r₀ : ℝ) (m : ℕ) (M nm : ℝ) (n : E3 → ℝ) : Prop :=
  ContDiff ℝ m n ∧ CjBound m n M ∧ (∀ x, nm ≤ n x) ∧ ∀ x, r₀ ≤ ‖x‖ → n x = 1

/-- The parameters of the class `𝒩^∞((M_j), n₋, μ)` (`r₀` is also a parameter). -/
structure CausticClass where
  r₀ : ℝ
  M : ℕ → ℝ
  nm : ℝ
  μ : ℝ
  r₀_pos : 0 < r₀
  r₀_lt : r₀ < 1
  nm_pos : 0 < nm
  μ_pos : 0 < μ

namespace CausticClass

/-- Definition 2.1: `n ∈ C^∞`, `n ≥ n₋`, `n = 1` outside `Ω₀`, `‖n‖_{C^j} ≤ M_j` for all `j`, and (NT). -/
def mem (𝒩 : CausticClass) (n : E3 → ℝ) : Prop :=
  ContDiff ℝ ∞ n ∧ (∀ x, 𝒩.nm ≤ n x) ∧ (∀ x, 𝒩.r₀ ≤ ‖x‖ → n x = 1) ∧
    (∀ j, CjBound j n (𝒩.M j)) ∧ NT 𝒩.μ n

end CausticClass

/-- The scattering Green function: for every `|y| > r₀`, `G^s(·,y)` is a `C²` outgoing solution of
`(Δ + k²n²)G^s(·,y) = −k²(n²−1)Φ_k(·−y)`. -/
def IsScatGreen (r₀ : ℝ) (n : E3 → ℝ) (k : ℝ) (Gs : E3 → E3 → ℂ) : Prop :=
  ∀ y : E3, r₀ < ‖y‖ →
    ContDiff ℝ 2 (fun x => Gs x y) ∧
    (∀ x, Δ (fun x => Gs x y) x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * Gs x y =
      -((k ^ 2 * (n x ^ 2 - 1) : ℝ) : ℂ) * PDE.Phi k (x - y)) ∧
    PDE.Outgoing k (fun x => (Gs x y).re) (fun x => (Gs x y).im)

/-- The pairing `⟨Tφ, ψ⟩_{L²(S²)}` of the integral operator with kernel `K` with `φ, ψ`. -/
noncomputable def pairing (K : E3 → E3 → ℂ) (φ ψ : S2 → ℂ) : ℂ :=
  ∫ ξ, (∫ η, K ξ η * φ η ∂sigma2) * (starRingEnd ℂ) (ψ ξ) ∂sigma2

/-- `δ` is an upper bound of `‖𝒮¹_k − 𝒮²_k‖_{L²(∂Ω)→L²(∂Ω)}`. -/
def DataBound (Gs₁ Gs₂ : E3 → E3 → ℂ) (δ : ℝ) : Prop :=
  ∀ φ ψ : Lp ℂ 2 sigma2,
    ‖pairing (fun ξ η => Gs₁ ξ η - Gs₂ ξ η) φ ψ‖ ≤ δ * ‖φ‖ * ‖ψ‖

/-- The scattered field of plane waves: for every direction `d ∈ S²`, `u^s(·,d) ∈ C²` is outgoing and
`(Δ + k²n²)u^s = −k²(n²−1)e^{ik d·x}`. -/
def IsScatPlane (n : E3 → ℝ) (k : ℝ) (us : E3 → E3 → ℂ) : Prop :=
  ∀ d : E3, ‖d‖ = 1 →
    ContDiff ℝ 2 (fun x => us x d) ∧
    (∀ x, Δ (fun x => us x d) x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * us x d =
      -((k ^ 2 * (n x ^ 2 - 1) : ℝ) : ℂ) * cexp (I * ((k * inner ℝ d x : ℝ) : ℂ))) ∧
    PDE.Outgoing k (fun x => (us x d).re) (fun x => (us x d).im)

/-- The far-field pattern: `u^s(rθ; d) = e^{ikr}r⁻¹(A(θ,d) + o(1))` as `r → ∞`. -/
def IsFarPattern (n : E3 → ℝ) (k : ℝ) (A : E3 → E3 → ℂ) : Prop :=
  ∃ us, IsScatPlane n k us ∧ ∀ θ d : E3, ‖θ‖ = 1 → ‖d‖ = 1 →
    Filter.Tendsto (fun r : ℝ => (r : ℂ) * cexp (-(I * ((k * r : ℝ) : ℂ))) * us (r • θ) d)
      Filter.atTop (nhds (A θ d))

/-- `δ` is an upper bound of `‖𝒜¹_k − 𝒜²_k‖_{L²(S²)→L²(S²)}`. -/
def FarBound (A₁ A₂ : E3 → E3 → ℂ) (δ : ℝ) : Prop :=
  ∀ φ ψ : Lp ℂ 2 sigma2,
    ‖pairing (fun a b => A₁ a b - A₂ a b) φ ψ‖ ≤ δ * ‖φ‖ * ‖ψ‖

section Statements

variable (𝒩 : CausticClass)

/-- **Theorem 2.2 (a)** (for a given threshold `ε₁`): if `‖f‖_{C¹} ≤ Λ‖f‖_{L²(Ω)}`, `k ≥ k(Λ)` and
`kδ_k ≤ ε₁`, then `‖f‖_{L²(Ω)} ≤ C_Λ δ_k`. -/
def CmainA (ε₁ : ℝ) : Prop :=
  ∀ Λ : ℝ, 0 < Λ → ∃ kΛ CΛ : ℝ, ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ k : ℝ, kΛ ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ,
      IsScatGreen 𝒩.r₀ n₁ k Gs₁ → IsScatGreen 𝒩.r₀ n₂ k Gs₂ →
      ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ → k * δ ≤ ε₁ →
      CjBound 1 (n₁ - n₂) (Λ * L2Omega (n₁ - n₂)) →
      L2Omega (n₁ - n₂) ≤ CΛ * δ

/-- **Theorem 2.2 (b)** (for a given threshold `ε₁`): `‖f‖_{L²(Ω)} ≤ C(δ_k^{1−ϑ} + k^{−σ})`. -/
def CmainB (ε₁ : ℝ) : Prop :=
  ∀ ϑ σ : ℝ, 0 < ϑ → ϑ < 1 → 0 < σ → ∃ kst C : ℝ, ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ k : ℝ, kst ≤ k → ∀ Gs₁ Gs₂ : E3 → E3 → ℂ,
      IsScatGreen 𝒩.r₀ n₁ k Gs₁ → IsScatGreen 𝒩.r₀ n₂ k Gs₂ →
      ∀ δ : ℝ, 0 ≤ δ → DataBound Gs₁ Gs₂ δ → k * δ ≤ ε₁ →
      L2Omega (n₁ - n₂) ≤ C * (δ ^ (1 - ϑ) + k ^ (-σ))

/-- **Theorem 2.2**: there is `ε₁ > 0`, depending only on the class, such that (a) and (b) hold. -/
def ThmCmain : Prop := ∃ ε₁ : ℝ, 0 < ε₁ ∧ CmainA 𝒩 ε₁ ∧ CmainB 𝒩 ε₁

/-- Theorem 5.1, part (a) (far-field data, threshold `ε₁'`). -/
def FarA (ε₁ : ℝ) : Prop :=
  ∀ Λ : ℝ, 0 < Λ → ∃ kΛ CΛ : ℝ, ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ k : ℝ, kΛ ≤ k → ∀ A₁ A₂ : E3 → E3 → ℂ,
      IsFarPattern n₁ k A₁ → IsFarPattern n₂ k A₂ →
      ∀ δ : ℝ, 0 ≤ δ → FarBound A₁ A₂ δ → k * δ ≤ ε₁ →
      CjBound 1 (n₁ - n₂) (Λ * L2Omega (n₁ - n₂)) →
      L2Omega (n₁ - n₂) ≤ CΛ * δ

/-- Theorem 5.1, part (b). -/
def FarB (ε₁ : ℝ) : Prop :=
  ∀ ϑ σ : ℝ, 0 < ϑ → ϑ < 1 → 0 < σ → ∃ kst C : ℝ, ∀ n₁ n₂ : E3 → ℝ, 𝒩.mem n₁ → 𝒩.mem n₂ →
    ∀ k : ℝ, kst ≤ k → ∀ A₁ A₂ : E3 → E3 → ℂ,
      IsFarPattern n₁ k A₁ → IsFarPattern n₂ k A₂ →
      ∀ δ : ℝ, 0 ≤ δ → FarBound A₁ A₂ δ → k * δ ≤ ε₁ →
      L2Omega (n₁ - n₂) ≤ C * (δ ^ (1 - ϑ) + k ^ (-σ))

/-- **Theorem 5.1** (far field): Theorem 2.2 holds for `δ_k^∞`, with threshold `ε₁'`. -/
def ThmFar : Prop := ∃ ε₁ : ℝ, 0 < ε₁ ∧ FarA 𝒩 ε₁ ∧ FarB 𝒩 ε₁

end Statements

/-! ## Some simple properties -/

lemma DataBound.mono {Gs₁ Gs₂ : E3 → E3 → ℂ} {δ δ' : ℝ} (h : DataBound Gs₁ Gs₂ δ)
    (hδ : δ ≤ δ') : DataBound Gs₁ Gs₂ δ' := fun φ ψ =>
  (h φ ψ).trans (by gcongr)

lemma FarBound.mono {A₁ A₂ : E3 → E3 → ℂ} {δ δ' : ℝ} (h : FarBound A₁ A₂ δ)
    (hδ : δ ≤ δ') : FarBound A₁ A₂ δ' := fun φ ψ =>
  (h φ ψ).trans (by gcongr)

/-- For identical data, `δ = 0` is an upper bound. -/
lemma DataBound.self (Gs : E3 → E3 → ℂ) : DataBound Gs Gs 0 := fun φ ψ => by
  simp [pairing]

lemma CausticClass.mem_condB (𝒩 : CausticClass) {n : E3 → ℝ} (h : 𝒩.mem n) (m : ℕ) :
    CondB 𝒩.r₀ m (𝒩.M m) 𝒩.nm n :=
  ⟨h.1.of_le (by exact_mod_cast le_top), h.2.2.2.1 m, h.2.1, h.2.2.1⟩

lemma CjBound.mono {j j' : ℕ} {f : E3 → ℝ} {M M' : ℝ} (h : CjBound j f M) (hj : j' ≤ j)
    (hM : M ≤ M') : CjBound j' f M' := fun i hi x =>
  (h i (hi.trans hj) x).trans hM

end PaperVerify.IM3
