import PaperVerify.IM3FarLem

/-!
# Volume sources and the data

* `sol n k F`: the outgoing solution of `(Δ+k²n²)u = −F` (`F ∈ C¹_c`); `PP n k F G = ∫ u_F G`, which is symmetric
  and bilinear;
* `PP_data`: if `F, G` are supported in `{|x| ≥ 1}`, then
  `|PP n₁ F G − PP n₂ F G| ≤ δ N(F) N(G)`, where `N(F) = ∫₀^∞ ‖F(R·)‖_{L²(S²)} R dR`;
* `u_L2`: `‖u_F‖_{L²(B₂)} ≤ C k⁻¹ ‖F‖_{L²}` if `supp F ⊂ B₂`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open PaperVerify.PDE PaperVerify.IM8

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

/-- Smooth compactly supported sources -/
structure Sr (F : E3 → ℂ) : Prop where
  c1 : ContDiff ℝ 1 F
  cs : HasCompactSupport F

lemma Sr.add {F G : E3 → ℂ} (hF : Sr F) (hG : Sr G) : Sr fun x => F x + G x :=
  ⟨hF.c1.add hG.c1, hF.cs.add hG.cs⟩

lemma Sr.smul {F : E3 → ℂ} (hF : Sr F) (c : ℂ) : Sr fun x => c * F x :=
  ⟨contDiff_const.mul hF.c1, hF.cs.mul_left⟩

lemma Sr.mul_pot {r₀ μ : ℝ} {n : E3 → ℝ} (hn : Med r₀ μ n) (k : ℝ) {u : E3 → ℂ} (hu : ContDiff ℝ 1 u) :
    Sr fun x => pot n k x * u x :=
  ⟨(hn.pot_contDiff k).mul hu, hcs_of_zero (ρ := r₀) fun x hx => by
    show pot n k x * u x = 0
    rw [hn.pot_zero k hx, zero_mul]⟩

section

variable {r₀ μ : ℝ} {n : E3 → ℝ}

/-- The density -/
def IsDen (n : E3 → ℝ) (k : ℝ) (F g : E3 → ℂ) : Prop := Sr g ∧ ∀ x, g x = F x + pot n k x * conv k g x

lemma exists_den (hμ : 0 < μ) (hn : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k) {F : E3 → ℂ} (hF : Sr F) :
    ∃ g, IsDen n k F g := by
  obtain ⟨ρ, hρ⟩ := exists_radius hF.cs
  obtain ⟨g, h1, h2, h3⟩ := exists_outgoing hμ hn hk hF.c1 (le_max_right ρ r₀)
    fun x hx => hρ x ((le_max_left _ _).trans hx)
  exact ⟨g, ⟨h1, hcs_of_zero h2⟩, h3⟩

open Classical in
/-- The outgoing solution -/
noncomputable def sol (n : E3 → ℝ) (k : ℝ) (F : E3 → ℂ) : E3 → ℂ :=
  if h : ∃ g, IsDen n k F g then conv k h.choose else 0

/-- `∫ u_F G` -/
noncomputable def PP (n : E3 → ℝ) (k : ℝ) (F G : E3 → ℂ) : ℂ := ∫ x, sol n k F x * G x

variable (hμ : 0 < μ) (hn : Med r₀ μ n) {k : ℝ} (hk : 1 ≤ k)
include hμ hn hk

lemma sol_den {F : E3 → ℂ} (hF : Sr F) : ∃ g, IsDen n k F g ∧ sol n k F = conv k g := by
  have h := exists_den hμ hn hk hF
  exact ⟨h.choose, h.choose_spec, by rw [sol, dif_pos h]⟩

lemma sol_spec {F : E3 → ℂ} (hF : Sr F) : ContDiff ℝ 2 (sol n k F) ∧
    (∀ x, Δ (sol n k F) x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * sol n k F x = -F x) ∧
    Outgoing k (fun x => (sol n k F x).re) (fun x => (sol n k F x).im) := by
  obtain ⟨g, hg, e⟩ := sol_den hμ hn hk hF
  rw [e]
  exact sol_of_fix hn k hg.1.c1 hg.1.cs hg.2

/-- A compactly supported `C²` function is its own outgoing solution -/
lemma sol_of_cs {F u : E3 → ℂ} (hF : Sr F) (hu : ContDiff ℝ 2 u) (hus : HasCompactSupport u)
    (h : ∀ x, Δ u x + ((k ^ 2 * n x ^ 2 : ℝ) : ℂ) * u x = -F x) : sol n k F = u := by
  obtain ⟨h1, h2, h3⟩ := sol_spec hμ hn hk hF
  refine outgoing_unique hμ hn hk h1 hu h2 h h3 ?_
  obtain ⟨ρ', hρ'⟩ := exists_radius hus
  set ρ := max ρ' 0
  have hρ : ∀ y, ρ ≤ ‖y‖ → u y = 0 := fun y hy => hρ' y ((le_max_left _ _).trans hy)
  refine ⟨ρ + 1, 0, by linarith [le_max_right ρ' 0], fun x hx => ?_⟩
  have hz : u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_lt (continuous_const (y := ρ)) continuous_norm).mem_nhds
      (show ρ < ‖x‖ by linarith)] with y hy using hρ y (le_of_lt hy)
  have h4 : u x = 0 := hz.eq_of_nhds
  have hr : (fun x => (u x).re) =ᶠ[𝓝 x] fun _ => 0 := hz.mono fun y hy => by simp [hy]
  have hi : (fun x => (u x).im) =ᶠ[𝓝 x] fun _ => 0 := hz.mono fun y hy => by simp [hy]
  have g1 : ‖gradv (fun x => (u x).re) x‖ ^ 2 = 0 := by
    rw [norm_gradv_sq, gradSq]
    simp [hr.fderiv_eq]
  have g2 : ‖gradv (fun x => (u x).im) x‖ ^ 2 = 0 := by
    rw [norm_gradv_sq, gradSq]
    simp [hi.fderiv_eq]
  have g1' : gradv (fun x => (u x).re) x = 0 := by simpa using g1
  have g2' : gradv (fun x => (u x).im) x = 0 := by simpa using g2
  simp [h4, g1', g2']

lemma PP_eq {F G gF gG : E3 → ℂ} (hF : Sr F) (hG : Sr G) (hgF : IsDen n k F gF) (hgG : IsDen n k G gG) :
    ∫ x, conv k gF x * G x = ∫ x, F x * conv k gG x := by
  have c : ∀ {g : E3 → ℂ}, Sr g → Continuous (conv k g) := fun hg =>
    (contDiff_one_conv k hg.c1.continuous hg.cs).continuous
  have hp : Continuous (pot n k) := (hn.pot_contDiff k).continuous
  have i1 : Integrable fun x => conv k gF x * gG x :=
    ((c hgF.1).mul hgG.1.c1.continuous).integrable_of_hasCompactSupport hgG.1.cs.mul_left
  have i2 : Integrable fun x => gF x * conv k gG x :=
    (hgF.1.c1.continuous.mul (c hgG.1)).integrable_of_hasCompactSupport hgF.1.cs.mul_right
  have hps : HasCompactSupport (pot n k) := hcs_of_zero (ρ := r₀) fun x hx => hn.pot_zero k hx
  have i3 : Integrable fun x => pot n k x * (conv k gF x * conv k gG x) :=
    (hp.mul ((c hgF.1).mul (c hgG.1))).integrable_of_hasCompactSupport hps.mul_right
  have e1 : (fun x => conv k gF x * G x) = fun x => conv k gF x * gG x -
      pot n k x * (conv k gF x * conv k gG x) := by funext x; rw [hgG.2 x]; ring
  have e2 : (fun x => F x * conv k gG x) = fun x => gF x * conv k gG x -
      pot n k x * (conv k gF x * conv k gG x) := by funext x; rw [hgF.2 x]; ring
  rw [e1, e2, integral_sub i1 i3, integral_sub i2 i3,
    conv_symm k hgF.1.c1.continuous hgF.1.cs hgG.1.c1.continuous hgG.1.cs]

lemma PP_symm {F G : E3 → ℂ} (hF : Sr F) (hG : Sr G) : PP n k F G = PP n k G F := by
  obtain ⟨gF, h1, e1⟩ := sol_den hμ hn hk hF
  obtain ⟨gG, h2, e2⟩ := sol_den hμ hn hk hG
  rw [PP, PP, e1, e2, PP_eq hμ hn hk hF hG h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

lemma sol_cont {F : E3 → ℂ} (hF : Sr F) : Continuous (sol n k F) := (sol_spec hμ hn hk hF).1.continuous

lemma PP_add_right {F G H : E3 → ℂ} (hF : Sr F) (hG : Sr G) (hH : Sr H) :
    PP n k F (fun x => G x + H x) = PP n k F G + PP n k F H := by
  have hc := sol_cont hμ hn hk hF
  have i1 : Integrable fun x => sol n k F x * G x :=
    (hc.mul hG.c1.continuous).integrable_of_hasCompactSupport hG.cs.mul_left
  have i2 : Integrable fun x => sol n k F x * H x :=
    (hc.mul hH.c1.continuous).integrable_of_hasCompactSupport hH.cs.mul_left
  rw [PP, PP, PP, ← integral_add i1 i2]
  simp_rw [mul_add]

lemma PP_add_left {F G H : E3 → ℂ} (hF : Sr F) (hG : Sr G) (hH : Sr H) :
    PP n k (fun x => F x + G x) H = PP n k F H + PP n k G H := by
  rw [PP_symm hμ hn hk (hF.add hG) hH, PP_add_right hμ hn hk hH hF hG, PP_symm hμ hn hk hH hF,
    PP_symm hμ hn hk hH hG]

lemma PP_smul_right (F G : E3 → ℂ) (c : ℂ) : PP n k F (fun x => c * G x) = c * PP n k F G := by
  rw [PP, PP, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- Relation with `BB`: if `F` vanishes in `B_{r₀}`, then `PP n F G = ∫ Φ*F·G + BB(Φ*F, Φ*G)` -/
lemma PP_BB {M : ℝ} (hr : r₀ < 1) (hM : ∀ x, |n x| ≤ M) {F G : E3 → ℂ} (hF : Sr F) (hG : Sr G)
    (hF0 : ∀ x, ‖x‖ < r₀ → F x = 0) (hG0 : ∀ x, ‖x‖ < r₀ → G x = 0) :
    PP n k F G = (∫ x, conv k F x * G x) + BB r₀ n k (conv k F) (conv k G) := by
  obtain ⟨g, hg, e⟩ := sol_den hμ hn hk hF
  have c : ∀ {g : E3 → ℂ}, Sr g → ContDiff ℝ 1 (conv k g) := fun hg =>
    contDiff_one_conv k hg.c1.continuous hg.cs
  set d : E3 → ℂ := fun x => pot n k x * conv k g x with hd
  have hds : Sr d := Sr.mul_pot hn k (c hg.1)
  have hgd : g = fun x => F x + d x := funext hg.2
  have hconv : ∀ x, conv k g x = conv k F x + conv k d x := fun x => by
    obtain ⟨ρ₁, h1⟩ := exists_radius hF.cs
    obtain ⟨ρ₂, h2⟩ := exists_radius hds.cs
    have h3 := conv_sub_L2 k (ρ := max ρ₁ ρ₂)
      (hg.1.c1.continuous.memLp_of_hasCompactSupport hg.1.cs)
      (hds.c1.continuous.memLp_of_hasCompactSupport hds.cs)
      (fun x hx => by
        rw [hgd]; simp only
        rw [h1 x ((le_max_left _ _).trans hx), h2 x ((le_max_right _ _).trans hx), add_zero])
      (fun x hx => h2 x ((le_max_right _ _).trans hx)) x
    have h4 : (fun y => g y - d y) = F := by funext y; rw [hgd]; simp
    rw [h4] at h3
    rw [h3]; ring
  have hD : Dens r₀ n k (conv k F) d := by
    refine ⟨hds.c1.continuous, fun x hx => ?_, fun x => ?_⟩
    · simp only [hd, hn.pot_zero k hx, zero_mul]
    · simp only [hd]; rw [hconv x]
  have cF := (c hF).continuous
  have cG := (c hG).continuous
  have bdd : ∀ {f : E3 → ℂ}, Continuous f → ∃ A, 0 ≤ A ∧ ∀ x, ‖x‖ < r₀ → ‖f x‖ ≤ A := fun {f} hf => by
    obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E3) r₀).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨max A 0, le_max_right _ _, fun x hx => (hA x (by simpa using hx.le)).trans (le_max_left _ _)⟩
  rw [PP, e, BB_eq (M := M) hμ hr ⟨hn, hM⟩ hk cF.continuousOn cG.continuousOn (bdd cG) hD]
  have e1 : (fun x => conv k g x * G x) = fun x => conv k F x * G x + conv k d x * G x := by
    funext x; rw [hconv]; ring
  have i1 : Integrable fun x => conv k F x * G x :=
    (cF.mul hG.c1.continuous).integrable_of_hasCompactSupport hG.cs.mul_left
  have i2 : Integrable fun x => conv k d x * G x :=
    ((c hds).continuous.mul hG.c1.continuous).integrable_of_hasCompactSupport hG.cs.mul_left
  rw [e1, integral_add i1 i2,
    conv_symm k hds.c1.continuous hds.cs hG.c1.continuous hG.cs]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

end

/-- `‖u_F‖_{L²(B₂)} ≤ C k⁻¹‖F‖₂` -/
theorem u_L2 {μ Nmax : ℝ} (hμ : 0 < μ) (hN : 0 < Nmax) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (r₀ : ℝ) (n : E3 → ℝ), r₀ < 1 →
    Med r₀ μ n → (∀ x, n x ^ 2 ≤ Nmax) → ∀ k : ℝ, 1 ≤ k → ∀ F, Sr F → (∀ x, 2 < ‖x‖ → F x = 0) →
      k ^ 2 * ∫ x in ball (0 : E3) 2, ‖sol n k F x‖ ^ 2 ≤ C * ∫ x, ‖F x‖ ^ 2 := by
  obtain ⟨C, hC, H⟩ := lem_res_sq hμ hN
  refine ⟨C, hC, fun r₀ n hr hn hNm k hk F hF hF0 => ?_⟩
  obtain ⟨u, Du, hu, huu, -, hb⟩ := H r₀ n hr hn hNm k hk F
    (hF.c1.continuous.memLp_of_hasCompactSupport hF.cs) hF0
  obtain ⟨g, hg, e⟩ := sol_den hμ hn hk hF
  have h1 : sol n k F = u := by rw [e]; exact huu _ (isRes_of_fix hg.1.c1 hg.1.cs hg.2)
  rw [h1]
  have h2 : 0 ≤ ∫ x in ball (0 : E3) 2, ‖Du x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  linarith

end PaperVerify.IM3

#print axioms PaperVerify.IM3.PP_BB
#print axioms PaperVerify.IM3.u_L2
#print axioms PaperVerify.IM3.sol_of_cs
