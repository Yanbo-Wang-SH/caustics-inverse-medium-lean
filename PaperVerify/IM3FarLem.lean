import PaperVerify.IM3Split
import PaperVerify.IM3Far

/-!
# Lemma 5.3 (lem:far) and Theorem 5.1

* **`lem_far`**: if `n₁, n₂` satisfy `n ∈ C¹`, `n = 1` outside `B_{r₀}`, `|n| ≤ M` and (NT), and `k ≥ 1`, then
  `δ_k ≤ C δ_k^∞ + C e^{−ck}‖n₁−n₂‖_{L²(Ω)}`, where `C, c` depend only on `r₀, μ, M`;
* `lemFar_class`: the same for the class `𝒩^∞`;
* **`thmFar`**: `ThmCmain 𝒩 → ThmFar 𝒩`;
* `exists_farPattern`: existence of the far-field pattern.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open PaperVerify.PDE PaperVerify.IM8

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

section

variable {r₀ μ M : ℝ}

/-- The difference of the quadratic forms of two media -/
noncomputable def DB (r₀ : ℝ) (n₁ n₂ : E3 → ℝ) (k : ℝ) (w w' : E3 → ℂ) : ℂ :=
  BB r₀ n₁ k w w' - BB r₀ n₂ k w w'

lemma memLp_int {f : S2 → ℂ} (hf : MemLp f 2 sigma2) : Integrable f sigma2 :=
  hf.integrable (by norm_num)

lemma nn_Lp (φ : Lp ℂ 2 sigma2) : nn φ = ‖φ‖ := by
  rw [nn, ← toReal_eLpNorm_sq (Lp.memLp φ), Real.sqrt_sq ENNReal.toReal_nonneg, Lp.norm_def]

/-- Complex conjugation -/
noncomputable def cj (f : S2 → ℂ) : S2 → ℂ := fun η => (starRingEnd ℂ) (f η)

lemma cj_memLp {f : S2 → ℂ} (hf : MemLp f 2 sigma2) : MemLp (cj f) 2 sigma2 :=
  hf.of_le (continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun η => by simp [cj])

lemma nn_cj (f : S2 → ℂ) : nn (cj f) = nn f := by simp [nn, cj]

lemma cj_cj (f : S2 → ℂ) : cj (cj f) = f := by funext η; simp [cj]

/-- The pairing with the difference of the kernels -/
lemma pairing_sub (hμ : 0 < μ) (hr : r₀ < 1) {n₁ n₂ : E3 → ℝ} (h₁ : Cls r₀ μ M n₁)
    (h₂ : Cls r₀ μ M n₂) {k : ℝ} (hk : 1 ≤ k) {K₁ K₂ P₁ P₂ : E3 → E3 → ℂ} (k₁ : KH K₁) (k₂ : KH K₂)
    {c : ℂ} (e₁ : ∀ ξ η : S2, P₁ ξ η = c * BB r₀ n₁ k (K₁ η) (K₂ ξ))
    (e₂ : ∀ ξ η : S2, P₂ ξ η = c * BB r₀ n₂ k (K₁ η) (K₂ ξ)) {φ ψ : S2 → ℂ}
    (hφ : MemLp φ 2 sigma2) (hψ : MemLp ψ 2 sigma2) :
    pairing (fun ξ η => P₁ ξ η - P₂ ξ η) φ ψ = c * DB r₀ n₁ n₂ k (wI K₁ φ) (wI K₂ (cj ψ)) := by
  obtain ⟨a1, a2, a3⟩ := gen_pair hμ hr h₁ hk k₁ k₂ e₁ (memLp_int hφ) (memLp_int (cj_memLp hψ))
  obtain ⟨b1, b2, b3⟩ := gen_pair hμ hr h₂ hk k₁ k₂ e₂ (memLp_int hφ) (memLp_int (cj_memLp hψ))
  rw [pairing, DB, mul_sub, ← a3, ← b3, ← integral_sub a2 b2]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  show (∫ η : S2, (P₁ ξ η - P₂ ξ η) * φ η ∂sigma2) * (starRingEnd ℂ) (ψ ξ) =
    (∫ η : S2, P₁ ξ η * φ η ∂sigma2) * cj ψ ξ - (∫ η : S2, P₂ ξ η * φ η ∂sigma2) * cj ψ ξ
  rw [← sub_mul, ← integral_sub (a1 ξ) (b1 ξ)]
  simp_rw [sub_mul]
  rfl

lemma DB_add_left (hμ : 0 < μ) (hr : r₀ < 1) {n₁ n₂ : E3 → ℝ} (h₁ : Cls r₀ μ M n₁)
    (h₂ : Cls r₀ μ M n₂) {k : ℝ} (hk : 1 ≤ k) {w v v' : E3 → ℂ} (hw : Inc r₀ w) (hv : Inc r₀ v)
    (hv' : Inc r₀ v') : DB r₀ n₁ n₂ k (fun x => v x + v' x) w =
      DB r₀ n₁ n₂ k v w + DB r₀ n₁ n₂ k v' w := by
  rw [DB, DB, DB, BB_add_left hμ hr h₁ hk hw hv hv', BB_add_left hμ hr h₂ hk hw hv hv']; ring

lemma DB_add_right (hμ : 0 < μ) (hr : r₀ < 1) {n₁ n₂ : E3 → ℝ} (h₁ : Cls r₀ μ M n₁)
    (h₂ : Cls r₀ μ M n₂) {k : ℝ} (hk : 1 ≤ k) {w v v' : E3 → ℂ} (hw : Inc r₀ w) (hv : Inc r₀ v)
    (hv' : Inc r₀ v') : DB r₀ n₁ n₂ k w (fun x => v x + v' x) =
      DB r₀ n₁ n₂ k w v + DB r₀ n₁ n₂ k w v' := by
  rw [DB, DB, DB, BB_add_right hμ hr h₁ hk hw hv hv', BB_add_right hμ hr h₂ hk hw hv hv']; ring

lemma Inc.sub {w v : E3 → ℂ} (hw : Inc r₀ w) (hv : Inc r₀ v) : Inc r₀ fun x => w x - v x := by
  obtain ⟨c1, A, hA0, hA⟩ := hw
  obtain ⟨c2, B, hB0, hB⟩ := hv
  exact ⟨c1.sub c2, A + B, add_nonneg hA0 hB0, fun x hx =>
    (norm_sub_le _ _).trans (add_le_add (hA x hx) (hB x hx))⟩

/-- A polynomial times an exponential -/
lemma poly_exp {c : ℝ} (hc : 0 < c) : ∃ D : ℝ, 0 < D ∧ ∀ k : ℝ, 1 ≤ k →
    k ^ 8 * Real.exp (-(c * k)) ≤ D * Real.exp (-(c / 2 * k)) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
  obtain ⟨X, hX⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 1 one_pos)
  have hcont : Continuous fun x : ℝ => x ^ 8 * Real.exp (-x) := by fun_prop
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max X 0)).exists_bound_of_continuousOn
    hcont.continuousOn
  have all : ∀ x : ℝ, 0 ≤ x → x ^ 8 * Real.exp (-x) ≤ max B 1 := fun x hx => by
    rcases le_total x (max X 0) with h1 | h1
    · exact ((le_abs_self _).trans (hB x ⟨hx, h1⟩)).trans (le_max_left _ _)
    · exact (hX x ((le_max_left _ _).trans h1)).le.trans (le_max_right _ _)
  refine ⟨(2 / c) ^ 8 * max B 1, by positivity, fun k hk => ?_⟩
  have h1 := all (c / 2 * k) (by positivity)
  have e1 : k ^ 8 = (2 / c) ^ 8 * (c / 2 * k) ^ 8 := by
    rw [← mul_pow]; congr 1; field_simp
  have e2 : Real.exp (-(c * k)) = Real.exp (-(c / 2 * k)) * Real.exp (-(c / 2 * k)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e1, e2]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 / c) ^ 8 * Real.exp (-(c / 2 * k)))
  linarith

/-- The estimate on the class of finite sums -/
lemma far_fs (hμ : 0 < μ) (hr0 : 0 ≤ r₀) (hr : r₀ < 1) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ n₁ n₂, Cls r₀ μ M n₁ → Cls r₀ μ M n₂ → ∀ k : ℝ, 1 ≤ k → ∀ A₁ A₂ : E3 → E3 → ℂ,
      IsFarPattern n₁ k A₁ → IsFarPattern n₂ k A₂ → ∀ δ : ℝ, 0 ≤ δ → FarBound A₁ A₂ δ →
      ∀ φ ψ : FS, ‖DB r₀ n₁ n₂ k (wI (KN k) φ.f) (wI (KN k) ψ.f)‖ ≤
        (C * δ + C * Real.exp (-(c * k)) * L2Omega (n₁ - n₂)) * nn φ.f * nn ψ.f := by
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := split_plus hr0 hr
  obtain ⟨C₂, c₂, hC₂, hc₂, H₂⟩ := split_minus hr0 hr
  obtain ⟨K, hK0, HK⟩ := BB_diff_bound (M := M) hμ hr
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  obtain ⟨D, hD, HD⟩ := poly_exp hc0
  have hσ : 0 ≤ σr := Real.sqrt_nonneg _
  set b := (1 - r₀)⁻¹ * σr with hb
  have hb0 : 0 ≤ b := mul_nonneg (inv_nonneg.2 (by linarith)) hσ
  set X := 4 * Real.pi * (C₁ * C₂) + K * D * (C₁ * b + (C₁ * σr) * C₂) + 1 with hX
  have hX0 : 0 < X := by positivity
  refine ⟨X, c / 2, hX0, by positivity, fun n₁ n₂ h₁ h₂ k hk A₁ A₂ hA₁ hA₂ δ hδ0 hδ φ ψ => ?_⟩
  obtain ⟨Φ, p1, p2⟩ := H₁ k hk φ
  obtain ⟨Ψ, q1, q2⟩ := H₂ k hk ψ
  set L := L2Omega (n₁ - n₂)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have mφ := cont_memLp φ.f_cont
  have mψ := cont_memLp ψ.f_cont
  have mΦ := cont_memLp Φ.f_cont
  have mΨ := cont_memLp Ψ.f_cont
  have iφ := wI_inc (KN_KH k) hr (memLp_int mφ)
  have iψ := wI_inc (KN_KH k) hr (memLp_int mψ)
  have iΦ := wI_inc (KE_KH k) hr (memLp_int mΦ)
  have iΨ := wI_inc (KM_KH k) hr (memLp_int mΨ)
  have nφ := nn_nonneg φ.f
  have nψ := nn_nonneg ψ.f
  -- bounds
  have bψ : ∀ x, ‖x‖ < r₀ → ‖wI (KN k) ψ.f x‖ ≤ b * nn ψ.f := fun x hx => by
    have h3 := wI_le (KN_KH k) (memLp_int mψ) (r := r₀) (B := (1 - r₀)⁻¹) (fun η z hz => by
      rw [KN, norm_Phi]
      have h4 : 1 - r₀ ≤ ‖(η : E3) - z‖ := by
        have := norm_sub_norm_le (η : E3) z
        rw [norm_S2] at this; linarith
      refine inv_anti₀ (by linarith) (h4.trans ?_)
      have := norm_nonneg ((η : E3) - z)
      nlinarith [Real.pi_gt_three]) hx.le
    refine h3.trans ?_
    rw [hb, mul_assoc]
    exact mul_le_mul_of_nonneg_left (l1_le_nn mψ) (inv_nonneg.2 (by linarith))
  have bΦ : ∀ x, ‖x‖ < r₀ → ‖wI (KE k) Φ.f x‖ ≤ C₁ * σr * nn φ.f := fun x hx => by
    have h3 := wI_le (KE_KH k) (memLp_int mΦ) (r := r₀) (B := 1) (fun η z _ => by
      rw [KE, mul_comm I, norm_exp_ofReal_mul_I]) hx.le
    rw [one_mul] at h3
    refine h3.trans ((l1_le_nn mΦ).trans ?_)
    calc σr * nn Φ.f ≤ σr * (C₁ * nn φ.f) := mul_le_mul_of_nonneg_left p1 hσ
      _ = _ := by ring
  set E := Real.exp (-(c * k)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have eE1 : Real.exp (-(c₁ * k)) ≤ E := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (by linarith : 0 ≤ k); linarith)
  have eE2 : Real.exp (-(c₂ * k)) ≤ E := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (by linarith : 0 ≤ k); linarith)
  -- decomposition into three terms
  have d1 : wI (KN k) φ.f = fun x => wI (KE k) Φ.f x + (wI (KN k) φ.f x - wI (KE k) Φ.f x) := by
    funext x; ring
  have d2 : wI (KN k) ψ.f = fun x => wI (KM k) Ψ.f x + (wI (KN k) ψ.f x - wI (KM k) Ψ.f x) := by
    funext x; ring
  have s1 : DB r₀ n₁ n₂ k (wI (KN k) φ.f) (wI (KN k) ψ.f) =
      DB r₀ n₁ n₂ k (wI (KE k) Φ.f) (wI (KM k) Ψ.f) +
      DB r₀ n₁ n₂ k (wI (KE k) Φ.f) (fun x => wI (KN k) ψ.f x - wI (KM k) Ψ.f x) +
      DB r₀ n₁ n₂ k (fun x => wI (KN k) φ.f x - wI (KE k) Φ.f x) (wI (KN k) ψ.f) := by
    conv_lhs => rw [d1]
    rw [DB_add_left hμ hr h₁ h₂ hk iψ iΦ (iφ.sub iΦ)]
    congr 1
    conv_lhs => rw [d2]
    rw [DB_add_right hμ hr h₁ h₂ hk iΦ iΨ (iψ.sub iΨ)]
  -- main term: the far-field data
  have t1 : ‖DB r₀ n₁ n₂ k (wI (KE k) Φ.f) (wI (KM k) Ψ.f)‖ ≤
      4 * Real.pi * (C₁ * C₂) * δ * nn φ.f * nn ψ.f := by
    have hp := pairing_sub hμ hr h₁ h₂ hk (KE_KH k) (KM_KH k)
      (fun θ d => far_form hμ hr h₁ hk hA₁ θ d) (fun θ d => far_form hμ hr h₂ hk hA₂ θ d) mΦ
      (cj_memLp mΨ)
    rw [cj_cj] at hp
    have hf := hδ (mΦ.toLp _) ((cj_memLp mΨ).toLp _)
    have e : pairing (fun a b => A₁ a b - A₂ a b) (mΦ.toLp _) ((cj_memLp mΨ).toLp _) =
        pairing (fun a b => A₁ a b - A₂ a b) Φ.f (cj Ψ.f) := by
      rw [pairing, pairing]
      have a1 := mΦ.coeFn_toLp
      have a2 := (cj_memLp mΨ).coeFn_toLp
      refine integral_congr_ae ?_
      filter_upwards [a2] with ξ hξ
      rw [hξ]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [a1] with η hη
      rw [hη]
    rw [e, hp, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hf
    have n1 : ‖mΦ.toLp Φ.f‖ = nn Φ.f := by
      rw [Lp.norm_toLp, nn, ← toReal_eLpNorm_sq mΦ, Real.sqrt_sq ENNReal.toReal_nonneg]
    have n2 : ‖(cj_memLp mΨ).toLp (cj Ψ.f)‖ = nn Ψ.f := by
      rw [Lp.norm_toLp, ← nn_cj, nn, ← toReal_eLpNorm_sq (cj_memLp mΨ),
        Real.sqrt_sq ENNReal.toReal_nonneg]
    rw [n1, n2, inv_mul_le_iff₀ (by positivity)] at hf
    refine hf.trans ?_
    have h5 : nn Φ.f * nn Ψ.f ≤ (C₁ * nn φ.f) * (C₂ * nn ψ.f) :=
      mul_le_mul p1 q1 (nn_nonneg _) (by positivity)
    calc 4 * Real.pi * (δ * nn Φ.f * nn Ψ.f) = 4 * Real.pi * δ * (nn Φ.f * nn Ψ.f) := by ring
      _ ≤ 4 * Real.pi * δ * ((C₁ * nn φ.f) * (C₂ * nn ψ.f)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have t2 : ‖DB r₀ n₁ n₂ k (wI (KE k) Φ.f) (fun x => wI (KN k) ψ.f x - wI (KM k) Ψ.f x)‖ ≤
      K * k ^ 8 * (C₁ * σr * nn φ.f) * (C₂ * E * nn ψ.f) * L :=
    HK n₁ n₂ h₁ h₂ k hk _ _ iΦ.1 (iψ.sub iΨ).1 _ _ (by positivity) (by positivity) bΦ
      fun x hx => (q2 x hx).trans (by gcongr)
  have t3 : ‖DB r₀ n₁ n₂ k (fun x => wI (KN k) φ.f x - wI (KE k) Φ.f x) (wI (KN k) ψ.f)‖ ≤
      K * k ^ 8 * (C₁ * E * nn φ.f) * (b * nn ψ.f) * L :=
    HK n₁ n₂ h₁ h₂ k hk _ _ (iφ.sub iΦ).1 iψ.1 _ _ (by positivity) (by positivity)
      (fun x hx => (p2 x hx).trans (by gcongr)) bψ
  rw [s1]
  refine (norm_add₃_le).trans ((add_le_add (add_le_add t1 t2) t3).trans ?_)
  have hke := HD k hk
  set E' := Real.exp (-(c / 2 * k)) with hE'
  have hE'0 : 0 < E' := Real.exp_pos _
  have u1 : K * k ^ 8 * (C₁ * σr * nn φ.f) * (C₂ * E * nn ψ.f) * L +
      K * k ^ 8 * (C₁ * E * nn φ.f) * (b * nn ψ.f) * L ≤
      K * D * (C₁ * b + (C₁ * σr) * C₂) * (E' * L * nn φ.f * nn ψ.f) := by
    have := mul_le_mul_of_nonneg_left hke
      (by positivity : 0 ≤ K * (C₁ * b + (C₁ * σr) * C₂) * (L * nn φ.f * nn ψ.f))
    calc _ = K * (C₁ * b + (C₁ * σr) * C₂) * (L * nn φ.f * nn ψ.f) * (k ^ 8 * E) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have u2 : K * D * (C₁ * b + (C₁ * σr) * C₂) * (E' * L * nn φ.f * nn ψ.f) ≤
      X * (E' * L * nn φ.f * nn ψ.f) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ 4 * Real.pi * (C₁ * C₂) := by positivity
    rw [hX]; linarith
  have u3 : 4 * Real.pi * (C₁ * C₂) * (δ * nn φ.f * nn ψ.f) ≤ X * (δ * nn φ.f * nn ψ.f) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ K * D * (C₁ * b + (C₁ * σr) * C₂) := by positivity
    rw [hX]; linarith
  linarith

/-- **Lemma 5.3 (lem:far)** -/
theorem lem_far (hμ : 0 < μ) (hr0 : 0 ≤ r₀) (hr : r₀ < 1) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ n₁ n₂, Cls r₀ μ M n₁ → Cls r₀ μ M n₂ → ∀ k : ℝ, 1 ≤ k →
      ∀ Gs₁ Gs₂ A₁ A₂ : E3 → E3 → ℂ, IsScatGreen r₀ n₁ k Gs₁ → IsScatGreen r₀ n₂ k Gs₂ →
        IsFarPattern n₁ k A₁ → IsFarPattern n₂ k A₂ → ∀ δ : ℝ, 0 ≤ δ → FarBound A₁ A₂ δ →
          DataBound Gs₁ Gs₂ (C * δ + C * Real.exp (-(c * k)) * L2Omega (n₁ - n₂)) := by
  obtain ⟨C, c, hC, hc, H⟩ := far_fs (M := M) hμ hr0 hr
  obtain ⟨K, hK0, HK⟩ := BB_diff_bound (M := M) hμ hr
  refine ⟨C, c, hC, hc, fun n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ A₁ A₂ hG₁ hG₂ hA₁ hA₂ δ hδ0 hδ φ ψ => ?_⟩
  set Z := C * δ + C * Real.exp (-(c * k)) * L2Omega (n₁ - n₂) with hZ
  have hL : 0 ≤ L2Omega (n₁ - n₂) := Real.sqrt_nonneg _
  have hZ0 : 0 ≤ Z := by positivity
  have mφ := Lp.memLp φ
  have mψ := cj_memLp (Lp.memLp ψ)
  rw [pairing_sub hμ hr h₁ h₂ hk (KN_KH k) (KN_KH k) (fun ξ η => near_form hμ hr h₁ hk hG₁ ξ η)
    (fun ξ η => near_form hμ hr h₂ hk hG₂ ξ η) mφ (Lp.memLp ψ), one_mul, ← nn_Lp φ, ← nn_Lp ψ,
    ← nn_cj ψ]
  -- a rough bound
  obtain ⟨B, hB0, hB⟩ := (KN_KH k).bound hr
  have hσ : 0 ≤ σr := Real.sqrt_nonneg _
  have sup : ∀ {f : S2 → ℂ}, MemLp f 2 sigma2 → ∀ x, ‖x‖ < r₀ → ‖wI (KN k) f x‖ ≤ B * σr * nn f :=
    fun hf x hx => (wI_le (KN_KH k) (memLp_int hf) hB hx.le).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (l1_le_nn hf) hB0)
  set Q := K * k ^ 8 * (B * σr) * (B * σr) * L2Omega (n₁ - n₂) with hQ
  have hk0 : 0 ≤ k := by linarith
  have hQ0 : 0 ≤ Q := by positivity
  have inc : ∀ {f : S2 → ℂ}, MemLp f 2 sigma2 → Inc r₀ (wI (KN k) f) := fun hf =>
    wI_inc (KN_KH k) hr (memLp_int hf)
  have crude : ∀ {f g : S2 → ℂ}, MemLp f 2 sigma2 → MemLp g 2 sigma2 →
      ‖DB r₀ n₁ n₂ k (wI (KN k) f) (wI (KN k) g)‖ ≤ Q * nn f * nn g := fun {f g} hf hg => by
    have := HK n₁ n₂ h₁ h₂ k hk _ _ (inc hf).1 (inc hg).1 (B * σr * nn f) (B * σr * nn g)
      (mul_nonneg (by positivity) (nn_nonneg f)) (mul_nonneg (by positivity) (nn_nonneg g))
      (sup hf) (sup hg)
    refine this.trans (le_of_eq ?_)
    rw [hQ]; ring
  -- `wI` is additive only for `|z| < 1`; the quadratic form does not see values outside `B_{r₀}`
  have lin : ∀ {f g : S2 → ℂ}, MemLp f 2 sigma2 → MemLp g 2 sigma2 → ∀ {w : E3 → ℂ}, Inc r₀ w →
      DB r₀ n₁ n₂ k w (wI (KN k) (fun η => f η + g η)) =
        DB r₀ n₁ n₂ k w (wI (KN k) f) + DB r₀ n₁ n₂ k w (wI (KN k) g) := by
    intro f g hf hg w hw
    rw [← DB_add_right hμ hr h₁ h₂ hk hw (inc hf) (inc hg)]
    have hfg : MemLp (fun η => f η + g η) 2 sigma2 := hf.add hg
    have e : ∀ x, ‖x‖ < r₀ → wI (KN k) (fun η => f η + g η) x = wI (KN k) f x + wI (KN k) g x :=
      fun x hx => wI_add (KN_KH k) (memLp_int hf) (memLp_int hg) (by linarith)
    rw [DB, DB, BB_congr_right hμ hr h₁ hk hw (inc hfg) ((inc hf).add (inc hg)) e,
      BB_congr_right hμ hr h₂ hk hw (inc hfg) ((inc hf).add (inc hg)) e]
  have symm : ∀ {w w' : E3 → ℂ}, Inc r₀ w → Inc r₀ w' →
      DB r₀ n₁ n₂ k w w' = DB r₀ n₁ n₂ k w' w := fun hw hw' => by
    rw [DB, DB, BB_symm hμ hr h₁ hk hw hw', BB_symm hμ hr h₂ hk hw hw']
  set f : S2 → ℂ := ⇑φ
  set g : S2 → ℂ := cj ⇑ψ
  have nf := nn_nonneg f
  have ng := nn_nonneg g
  have key : ∀ ε : ℝ, 0 < ε → ‖DB r₀ n₁ n₂ k (wI (KN k) f) (wI (KN k) g)‖ ≤
      Z * (nn f + ε) * (nn g + ε) + Q * (nn f + ε) * ε + Q * ε * nn g := by
    intro ε hε
    obtain ⟨a, ha⟩ := fs_dense mφ hε
    obtain ⟨b, hb⟩ := fs_dense mψ hε
    have ma := cont_memLp a.f_cont
    have mb := cont_memLp b.f_cont
    have da : MemLp (fun η => f η - a.f η) 2 sigma2 := mφ.sub ma
    have db : MemLp (fun η => g η - b.f η) 2 sigma2 := mψ.sub mb
    have na : nn a.f ≤ nn f + ε := by
      have h1 := nn_add_le mφ (cj_memLp (cj_memLp (ma.sub mφ)))
      have e1 : (fun η => f η + cj (cj (a.f - f)) η) = a.f := by
        rw [cj_cj]; funext η; simp
      have e2 : nn (cj (cj (a.f - f))) = nn (fun η => f η - a.f η) := by
        rw [cj_cj]; simp only [nn, Pi.sub_apply]; simp_rw [norm_sub_rev]
      rw [e1, e2] at h1; linarith
    have nb : nn b.f ≤ nn g + ε := by
      have h1 := nn_add_le mψ (cj_memLp (cj_memLp (mb.sub mψ)))
      have e1 : (fun η => g η + cj (cj (b.f - g)) η) = b.f := by
        rw [cj_cj]; funext η; simp
      have e2 : nn (cj (cj (b.f - g))) = nn (fun η => g η - b.f η) := by
        rw [cj_cj]; simp only [nn, Pi.sub_apply]; simp_rw [norm_sub_rev]
      rw [e1, e2] at h1; linarith
    have ef : f = fun η => a.f η + (f η - a.f η) := by funext η; ring
    have eg : g = fun η => b.f η + (g η - b.f η) := by funext η; ring
    have s1 : DB r₀ n₁ n₂ k (wI (KN k) f) (wI (KN k) g) =
        DB r₀ n₁ n₂ k (wI (KN k) a.f) (wI (KN k) b.f) +
        DB r₀ n₁ n₂ k (wI (KN k) a.f) (wI (KN k) fun η => g η - b.f η) +
        DB r₀ n₁ n₂ k (wI (KN k) fun η => f η - a.f η) (wI (KN k) g) := by
      have h1 : DB r₀ n₁ n₂ k (wI (KN k) f) (wI (KN k) g) =
          DB r₀ n₁ n₂ k (wI (KN k) a.f) (wI (KN k) g) +
          DB r₀ n₁ n₂ k (wI (KN k) fun η => f η - a.f η) (wI (KN k) g) := by
        rw [symm (inc mφ) (inc mψ), symm (inc ma) (inc mψ), symm (inc da) (inc mψ),
          ← lin ma da (inc mψ), ← ef]
      have h2 : DB r₀ n₁ n₂ k (wI (KN k) a.f) (wI (KN k) g) =
          DB r₀ n₁ n₂ k (wI (KN k) a.f) (wI (KN k) b.f) +
          DB r₀ n₁ n₂ k (wI (KN k) a.f) (wI (KN k) fun η => g η - b.f η) := by
        rw [← lin mb db (inc ma), ← eg]
      rw [h1, h2]
    have naa := nn_nonneg a.f
    have nbb := nn_nonneg b.f
    have r1 : ‖DB r₀ n₁ n₂ k (wI (KN k) a.f) (wI (KN k) b.f)‖ ≤ Z * (nn f + ε) * (nn g + ε) :=
      (H n₁ n₂ h₁ h₂ k hk A₁ A₂ hA₁ hA₂ δ hδ0 hδ a b).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left na hZ0) nb nbb (by positivity))
    have r2 : ‖DB r₀ n₁ n₂ k (wI (KN k) a.f) (wI (KN k) fun η => g η - b.f η)‖ ≤
        Q * (nn f + ε) * ε :=
      (crude ma db).trans (mul_le_mul (mul_le_mul_of_nonneg_left na hQ0) hb (nn_nonneg _)
        (by positivity))
    have r3 : ‖DB r₀ n₁ n₂ k (wI (KN k) fun η => f η - a.f η) (wI (KN k) g)‖ ≤ Q * ε * nn g :=
      (crude da mψ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hQ0) ng)
    rw [s1]
    exact (norm_add₃_le).trans (add_le_add (add_le_add r1 r2) r3)
  have hlim : Tendsto (fun ε : ℝ => Z * (nn f + ε) * (nn g + ε) + Q * (nn f + ε) * ε + Q * ε * nn g)
      (𝓝[>] 0) (𝓝 (Z * nn f * nn g)) := by
    have hc : Continuous fun ε : ℝ =>
        Z * (nn f + ε) * (nn g + ε) + Q * (nn f + ε) * ε + Q * ε * nn g := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

end

/-! ## Theorem 5.1 for the class `𝒩^∞` -/

lemma CausticClass.mem.cls {𝒩 : CausticClass} {n : E3 → ℝ} (h : 𝒩.mem n) :
    Cls 𝒩.r₀ 𝒩.μ (𝒩.M 0) n := ⟨h.med, fun x => by
  have := h.2.2.2.1 0 0 le_rfl x
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this⟩

theorem lemFar_class (𝒩 : CausticClass) : LemFar 𝒩 := by
  obtain ⟨C, c, hC, hc, H⟩ := lem_far (M := 𝒩.M 0) 𝒩.μ_pos 𝒩.r₀_pos.le 𝒩.r₀_lt
  exact ⟨C, c, hC, hc, fun n₁ n₂ h₁ h₂ k hk Gs₁ Gs₂ A₁ A₂ g₁ g₂ a₁ a₂ δ hδ0 hδ =>
    H n₁ n₂ h₁.cls h₂.cls k hk Gs₁ Gs₂ A₁ A₂ g₁ g₂ a₁ a₂ δ hδ0 hδ⟩

/-- **Theorem 5.1**, derived from Theorem 2.2 without further hypotheses -/
theorem thmFar (𝒩 : CausticClass) (h : ThmCmain 𝒩) : ThmFar 𝒩 := thmFar_of 𝒩 h (lemFar_class 𝒩)

/-- **The far-field pattern exists** (so the statement of Theorem 5.1 is not vacuous) -/
theorem exists_farPattern {r₀ μ M : ℝ} (hμ : 0 < μ) (hr : r₀ < 1) {n : E3 → ℝ}
    (hn : Cls r₀ μ M n) {k : ℝ} (hk : 1 ≤ k) : ∃ A, IsFarPattern n k A := by
  have hs : ∀ d : E3, ∃ g : E3 → ℂ, ContDiff ℝ 1 g ∧ (∀ x, r₀ ≤ ‖x‖ → g x = 0) ∧
      ∀ x, g x = pot n k x * KE k d x + pot n k x * conv k g x := fun d => by
    have hKc : ContDiff ℝ 1 (KE k d) := by
      unfold KE
      exact Complex.contDiff_exp.comp (contDiff_const.mul (ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))))
    exact exists_outgoing hμ hn.med hk ((hn.med.pot_contDiff k).mul hKc) le_rfl
      fun x hx => by rw [hn.med.pot_zero k hx, zero_mul]
  choose g hg hg0 hfix using hs
  refine ⟨fun θ d => ∫ y, pwv k θ y * g d y, fun x d => conv k (g d) x, fun d _ => ?_, ?_⟩
  · obtain ⟨s1, s2, s3⟩ := sol_of_fix hn.med k (hg d) (hcs_of_zero (hg0 d)) (hfix d)
    exact ⟨s1, fun x => by rw [s2 x]; simp only [pot, KE]; ring, s3⟩
  · intro θ d hθ _
    have hgi : Integrable (g d) :=
      (hg d).continuous.integrable_of_hasCompactSupport (hcs_of_zero (hg0 d))
    have e : ∀ r : ℝ, (r : ℂ) * cexp (-(I * ((k * r : ℝ) : ℂ))) * conv k (g d) (r • θ) =
        ∫ y, eR k r * Phi k (r • θ - y) * g d y := fun r => by
      show eR k r * conv k (g d) (r • θ) = _
      rw [conv, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      show eR k r * (Phi k (y - r • θ) * g d y) = _
      rw [← Phi_neg k (y - r • θ), neg_sub]; ring
    simp_rw [e]
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖g d y‖) ?_ ?_ hgi.norm ?_
    · refine Eventually.of_forall fun r => ?_
      have hm : Measurable fun y : E3 => Phi k (r • θ - y) :=
        (measurable_Phi k).comp (measurable_const.sub measurable_id)
      exact ((measurable_const.mul hm).mul (hg d).continuous.measurable).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 2] with r hr2
      refine Eventually.of_forall fun y => ?_
      rcases lt_or_ge ‖y‖ r₀ with hy | hy
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (far_bound hθ k (by linarith) (by linarith))
      · rw [hg0 d y hy]; simp
    · exact Eventually.of_forall fun y => (far_tendsto hθ k).mul_const _

end PaperVerify.IM3

#print axioms PaperVerify.IM3.lem_far
#print axioms PaperVerify.IM3.thmFar
#print axioms PaperVerify.IM3.exists_farPattern
