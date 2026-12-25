import PaperVerify.Travel.RayCk
import PaperVerify.ODE.CkBound
import PaperVerify.LinAlg.BdOn

/-!
# Uniform bounds for the ray field with a medium parameter

The frozen field `Ṽ(τ, z) = (0, χ(τ) c(z) rayV(n + τh)(z))` on `ℝ × (F × F)` has all
derivatives of order `≤ K` bounded by a constant depending only on the class bounds
(`|D^i n|, |D^i h| ≤ H` for `i ≤ K + 1`, `n + τh ≥ a₁` for `|τ| ≤ r`, `|D^i c| ≤ Bc`,
`|p| ≤ P` on the support of `c`) (`frozRay_bound`).
-/

open Set Filter Topology InnerProductSpace
open scoped NNReal Gradient ContDiff

set_option linter.unusedSectionVars false

namespace PaperVerify.Travel

open LinAlg

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- the parameters of the ray field as a point of a finite-dimensional space -/
abbrev RP (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :=
  ℝ × (ℝ × (ℝ × (ℝ × (F × (F × (ℝ × F))))))

/-- the ray field as a fixed function of its parameters -/
noncomputable def rayΦ (w : RP F) : ℝ × (F × F) :=
  ((0:ℝ), (w.1 * w.2.1) • ((w.2.2.1 + w.2.2.2.2.2.2.1 * w.2.2.2.1)⁻¹ ^ 2 • w.2.2.2.2.2.2.2,
    (‖w.2.2.2.2.2.2.2‖ ^ 2 * (w.2.2.1 + w.2.2.2.2.2.2.1 * w.2.2.2.1)⁻¹ ^ 3) •
      (w.2.2.2.2.1 + w.2.2.2.2.2.2.1 • w.2.2.2.2.2.1)))

lemma contDiffOn_rayΦ :
    ContDiffOn ℝ ⊤ (rayΦ (F := F)) {w | w.2.2.1 + w.2.2.2.2.2.2.1 * w.2.2.2.1 ≠ 0} := by
  set U := {w : RP F | w.2.2.1 + w.2.2.2.2.2.2.1 * w.2.2.2.1 ≠ 0}
  have hN : ContDiff ℝ ⊤ (fun w : RP F => w.2.2.1 + w.2.2.2.2.2.2.1 * w.2.2.2.1) := by fun_prop
  have hNi : ContDiffOn ℝ ⊤ (fun w : RP F => (w.2.2.1 + w.2.2.2.2.2.2.1 * w.2.2.2.1)⁻¹) U :=
    hN.contDiffOn.inv fun w hw => hw
  have hp : ContDiff ℝ ⊤ (fun w : RP F => w.2.2.2.2.2.2.2) := by fun_prop
  have hab : ContDiff ℝ ⊤ (fun w : RP F => w.1 * w.2.1) := by fun_prop
  have hg : ContDiff ℝ ⊤ (fun w : RP F => w.2.2.2.2.1 + w.2.2.2.2.2.2.1 • w.2.2.2.2.2.1) := by
    fun_prop
  unfold rayΦ
  refine contDiffOn_const.prodMk (hab.contDiffOn.smul (ContDiffOn.prodMk ?_ ?_))
  · exact (hNi.pow 2).smul hp.contDiffOn
  · exact ((hp.norm_sq ℝ).contDiffOn.mul (hNi.pow 3)).smul hg.contDiffOn

/-- the parameter map -/
noncomputable def rayι (χ : ℝ → ℝ) (n h : F → ℝ) (c : F × F → ℝ) (q : ℝ × (F × F)) : RP F :=
  (χ q.1, (c q.2, (n q.2.1, (h q.2.1, (∇ n q.2.1, (∇ h q.2.1, (q.1, q.2.2)))))))

lemma frozRay_eq {χ : ℝ → ℝ} {n h : F → ℝ} {c : F × F → ℝ} (hn : Differentiable ℝ n)
    (hh : Differentiable ℝ h) :
    (fun q : ℝ × (F × F) => ((0:ℝ), χ q.1 • rayVc (fun x => n x + q.1 * h x) c q.2)) =
      rayΦ ∘ rayι χ n h c := by
  funext q
  simp only [Function.comp_apply, rayΦ, rayι, rayVc, rayV, grad_add hn hh, smul_smul, mul_comm]

lemma norm_iteratedFDeriv_prodMk_le {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : WithTop ℕ∞} {f : E → G} {g : E → H} (hf : ContDiff ℝ N f) (hg : ContDiff ℝ N g)
    (x : E) {i : ℕ} (hi : (i : WithTop ℕ∞) ≤ N) :
    ‖iteratedFDeriv ℝ i (fun x => (f x, g x)) x‖ ≤
      max ‖iteratedFDeriv ℝ i f x‖ ‖iteratedFDeriv ℝ i g x‖ := by
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt hi, ContinuousMultilinearMap.opNorm_prod]

lemma norm_iteratedFDeriv_clm_ge1 {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) (x : E) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i L x‖ ≤ ‖L‖ := by
  rcases Nat.lt_or_ge i 2 with h | h
  · obtain rfl : i = 1 := by omega
    rw [norm_iteratedFDeriv_one, L.fderiv]
  · rw [ODE.iteratedFDeriv_clm_eq_zero L x h, norm_zero]; exact norm_nonneg _

lemma norm_iteratedFDeriv_grad {n : F → ℝ} {K : ℕ} (hn : ContDiff ℝ ((K : WithTop ℕ∞) + 1) n)
    (x : F) {i : ℕ} (hi : i ≤ K) :
    ‖iteratedFDeriv ℝ i (∇ n) x‖ = ‖iteratedFDeriv ℝ (i + 1) n x‖ := by
  have : ∇ n = (toDual ℝ F).symm ∘ fderiv ℝ n := by funext x; rfl
  rw [this, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, norm_iteratedFDeriv_fderiv]

/-- **uniform bounds for the frozen ray field** -/
theorem frozRay_bound (K : ℕ) {a₁ H r Bc P Bχ : ℝ} (ha : 0 < a₁) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (χ : ℝ → ℝ) (n h : F → ℝ) (c : F × F → ℝ), ContDiff ℝ ∞ χ →
    (∀ i ≤ K, ∀ s, ‖iteratedFDeriv ℝ i χ s‖ ≤ Bχ) → (∀ s, r / 2 ≤ |s| → χ =ᶠ[𝓝 s] 0) →
    (∀ s, |χ s| ≤ 1) →
    ContDiff ℝ ((K : WithTop ℕ∞) + 1) n → ContDiff ℝ ((K : WithTop ℕ∞) + 1) h →
    (∀ i ≤ K + 1, ∀ x, ‖iteratedFDeriv ℝ i n x‖ ≤ H) →
    (∀ i ≤ K + 1, ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ H) →
    (∀ τ ∈ Icc (-r) r, ∀ x, a₁ ≤ n x + τ * h x) →
    ContDiff ℝ K c → (∀ i ≤ K, ∀ z, ‖iteratedFDeriv ℝ i c z‖ ≤ Bc) →
    (∀ z, c z ≠ 0 → ‖z.2‖ ≤ P) →
    ∀ i ≤ K, ∀ q, ‖iteratedFDeriv ℝ i (fun q : ℝ × (F × F) =>
      ((0:ℝ), χ q.1 • rayVc (fun x => n x + q.1 * h x) c q.2)) q‖ ≤ M := by
  -- the target set of the parameters
  set Ud : Set (RP F) := {w | w.2.2.1 + w.2.2.2.2.2.2.1 * w.2.2.2.1 ≠ 0} with hUd
  set t : Set (RP F) := {w | |w.1| < 2 ∧ |w.2.1| < Bc + 1 ∧ |w.2.2.1| < H + 1 ∧
    |w.2.2.2.1| < H + 1 ∧ ‖w.2.2.2.2.1‖ < H + 1 ∧ ‖w.2.2.2.2.2.1‖ < H + 1 ∧
    |w.2.2.2.2.2.2.1| < r ∧ ‖w.2.2.2.2.2.2.2‖ < P + 1 ∧
    a₁ / 2 < w.2.2.1 + w.2.2.2.2.2.2.1 * w.2.2.2.1} with ht
  set tc : Set (RP F) := {w | |w.1| ≤ 2 ∧ |w.2.1| ≤ Bc + 1 ∧ |w.2.2.1| ≤ H + 1 ∧
    |w.2.2.2.1| ≤ H + 1 ∧ ‖w.2.2.2.2.1‖ ≤ H + 1 ∧ ‖w.2.2.2.2.2.1‖ ≤ H + 1 ∧
    |w.2.2.2.2.2.2.1| ≤ r ∧ ‖w.2.2.2.2.2.2.2‖ ≤ P + 1 ∧
    a₁ / 2 ≤ w.2.2.1 + w.2.2.2.2.2.2.1 * w.2.2.2.1} with htc
  have hUdo : IsOpen Ud := isOpen_ne_fun (by fun_prop) continuous_const
  have hto : IsOpen t := by
    exact ((isOpen_lt (f := fun w : RP F => |w.1|) (g := fun _ => (2 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isOpen_lt (f := fun w : RP F => |w.2.1|) (g := fun _ => (Bc + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isOpen_lt (f := fun w : RP F => |w.2.2.1|) (g := fun _ => (H + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isOpen_lt (f := fun w : RP F => |w.2.2.2.1|) (g := fun _ => (H + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isOpen_lt (f := fun w : RP F => ‖w.2.2.2.2.1‖) (g := fun _ => (H + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isOpen_lt (f := fun w : RP F => ‖w.2.2.2.2.2.1‖) (g := fun _ => (H + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isOpen_lt (f := fun w : RP F => |w.2.2.2.2.2.2.1|) (g := fun _ => (r : ℝ)) (by fun_prop) (by fun_prop)).inter ((isOpen_lt (f := fun w : RP F => ‖w.2.2.2.2.2.2.2‖) (g := fun _ => (P + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter (isOpen_lt (f := fun _ : RP F => a₁ / 2) (g := fun w : RP F => w.2.2.1 + w.2.2.2.2.2.2.1 * w.2.2.2.1) (by fun_prop) (by fun_prop))))))))))
  have htcc : IsClosed tc := by
    exact ((isClosed_le (f := fun w : RP F => |w.1|) (g := fun _ => (2 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isClosed_le (f := fun w : RP F => |w.2.1|) (g := fun _ => (Bc + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isClosed_le (f := fun w : RP F => |w.2.2.1|) (g := fun _ => (H + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isClosed_le (f := fun w : RP F => |w.2.2.2.1|) (g := fun _ => (H + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isClosed_le (f := fun w : RP F => ‖w.2.2.2.2.1‖) (g := fun _ => (H + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isClosed_le (f := fun w : RP F => ‖w.2.2.2.2.2.1‖) (g := fun _ => (H + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter ((isClosed_le (f := fun w : RP F => |w.2.2.2.2.2.2.1|) (g := fun _ => (r : ℝ)) (by fun_prop) (by fun_prop)).inter ((isClosed_le (f := fun w : RP F => ‖w.2.2.2.2.2.2.2‖) (g := fun _ => (P + 1 : ℝ)) (by fun_prop) (by fun_prop)).inter (isClosed_le (f := fun _ : RP F => a₁ / 2) (g := fun w : RP F => w.2.2.1 + w.2.2.2.2.2.2.1 * w.2.2.2.1) (by fun_prop) (by fun_prop))))))))))
  have htt : t ⊆ tc := fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.1.le,
    hw.2.2.2.2.1.le, hw.2.2.2.2.2.1.le, hw.2.2.2.2.2.2.1.le, hw.2.2.2.2.2.2.2.1.le,
    hw.2.2.2.2.2.2.2.2.le⟩
  have hclos : closure t ⊆ tc := closure_minimal htt htcc
  have htcb : Bornology.IsBounded tc := by
    set R : ℝ := max (max 2 (Bc + 1)) (max (H + 1) (max r (P + 1)))
    refine (Metric.isBounded_closedBall (x := (0 : RP F)) (r := R)).subset fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hw
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first
      | exact h1.trans (by simp [R])
      | exact h2.trans (by simp [R])
      | exact h3.trans (by simp [R])
      | exact h4.trans (by simp [R])
      | exact h5.trans (by simp [R])
      | exact h6.trans (by simp [R])
      | exact h7.trans (by simp [R])
      | exact h8.trans (by simp [R])
  have htcU : tc ⊆ Ud := fun w hw => (lt_of_lt_of_le (half_pos ha) hw.2.2.2.2.2.2.2.2).ne'
  obtain ⟨CΦ, hΦ⟩ := BdOn.of_compact hUdo hto ((htcb.subset htt).isCompact_closure)
    (hclos.trans htcU) ((contDiffOn_rayΦ (F := F)).of_le le_top) K
  set D := max (max Bχ Bc) (max H 1) with hD
  set M := (K.factorial : ℝ) * max CΦ 0 * max 1 D ^ K with hM
  refine ⟨M, by positivity, ?_⟩
  intro χ n h c hχ hχb hχs hχ1 hn hh hnb hhb hpos hc hcb hcs i hi q
  have hdn : Differentiable ℝ n := hn.differentiable (by simp)
  have hdh : Differentiable ℝ h := hh.differentiable (by simp)
  rw [frozRay_eq hdn hdh]
  set U : Set (ℝ × (F × F)) := {q | |q.1| < r / 2 ∧ ‖q.2.2‖ < P + 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt (f := fun q : ℝ × (F × F) => |q.1|) (g := fun _ => r / 2) (by fun_prop)
      (by fun_prop)).inter (isOpen_lt (f := fun q : ℝ × (F × F) => ‖q.2.2‖)
      (g := fun _ => P + 1) (by fun_prop) (by fun_prop))
  by_cases hqU : q ∈ U
  · -- smooth region: composition bound
    have hK1 : ((K : ℕ) : WithTop ℕ∞) ≤ (K : WithTop ℕ∞) + 1 := by norm_num
    have hιc : ContDiff ℝ K (rayι χ n h c) := by
      unfold rayι
      refine ((hχ.of_le (by exact_mod_cast le_top)).comp contDiff_fst).prodMk ((hc.comp contDiff_snd).prodMk
        (((hn.of_le hK1).comp (contDiff_fst.comp contDiff_snd)).prodMk
        (((hh.of_le hK1).comp (contDiff_fst.comp contDiff_snd)).prodMk
        (((contDiff_grad_of hn).comp (contDiff_fst.comp contDiff_snd)).prodMk
        (((contDiff_grad_of hh).comp (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))))))
    have hmaps : MapsTo (rayι χ n h c) U t := by
      intro q' hq'
      have hτ : q'.1 ∈ Icc (-r) r := by
        have := hq'.1; rw [abs_lt] at this; constructor <;> linarith
      have hn0 := hnb 0 (by omega) q'.2.1
      have hh0 := hhb 0 (by omega) q'.2.1
      have hn1 := hnb 1 (by omega) q'.2.1
      have hh1 := hhb 1 (by omega) q'.2.1
      have hc0 := hcb 0 (by omega) q'.2
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hn0 hh0 hc0
      have hg1 : ‖∇ n q'.2.1‖ ≤ H := by
        have := norm_iteratedFDeriv_grad hn q'.2.1 (i := 0) (by omega)
        rw [norm_iteratedFDeriv_zero] at this; rw [this]; exact hn1
      have hg2 : ‖∇ h q'.2.1‖ ≤ H := by
        have := norm_iteratedFDeriv_grad hh q'.2.1 (i := 0) (by omega)
        rw [norm_iteratedFDeriv_zero] at this; rw [this]; exact hh1
      simp only [rayι, ht, mem_setOf_eq]
      refine ⟨(hχ1 _).trans_lt (by norm_num), by linarith, by linarith, by linarith,
        by linarith, by linarith, ?_, hq'.2, ?_⟩
      · show |q'.1| < r
        have := hq'.1
        have hr2 : 0 < r := by
          have := abs_nonneg q'.1; linarith
        linarith
      · show a₁ / 2 < n q'.2.1 + q'.1 * h q'.2.1
        linarith [hpos q'.1 hτ q'.2.1]
    have hD1 : ∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ U,
        ‖iteratedFDerivWithin ℝ j (rayι χ n h c) U x‖ ≤ D := by
      intro j hj1 hjK x hx
      rw [iteratedFDerivWithin_of_isOpen j hUo hx]
      have hjK' : (j : WithTop ℕ∞) ≤ (K : WithTop ℕ∞) := by exact_mod_cast hjK
      have hfst1 : ‖ContinuousLinearMap.fst ℝ ℝ (F × F)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simpa using norm_fst_le q
      have hsnd1 : ‖ContinuousLinearMap.snd ℝ ℝ (F × F)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simpa using norm_snd_le q
      set Lx := (ContinuousLinearMap.fst ℝ F F).comp (ContinuousLinearMap.snd ℝ ℝ (F × F))
      set Lp := (ContinuousLinearMap.snd ℝ F F).comp (ContinuousLinearMap.snd ℝ ℝ (F × F))
      have hLx : ‖Lx‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
        simp only [Lx, ContinuousLinearMap.coe_comp', Function.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_mul]
        exact (norm_fst_le _).trans (norm_snd_le _)
      have hLp : ‖Lp‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
        simp only [Lp, ContinuousLinearMap.coe_comp', Function.comp_apply,
          ContinuousLinearMap.coe_snd', one_mul]
        exact (norm_snd_le _).trans (norm_snd_le _)
      have c1 : ‖iteratedFDeriv ℝ j (fun q : ℝ × (F × F) => χ q.1) x‖ ≤ D :=
        (ODE.norm_iteratedFDeriv_comp_contraction hχ _ hfst1 x
          (by exact_mod_cast le_top)).trans ((hχb j hjK _).trans (by simp [hD]))
      have c2 : ‖iteratedFDeriv ℝ j (fun q : ℝ × (F × F) => c q.2) x‖ ≤ D :=
        (ODE.norm_iteratedFDeriv_comp_contraction hc _ hsnd1 x hjK').trans
          ((hcb j hjK _).trans (by simp [hD]))
      have c3 : ‖iteratedFDeriv ℝ j (fun q : ℝ × (F × F) => n q.2.1) x‖ ≤ D :=
        (ODE.norm_iteratedFDeriv_comp_contraction (hn.of_le hK1) Lx hLx x hjK').trans
          ((hnb j (by omega) _).trans (by simp [hD]))
      have c4 : ‖iteratedFDeriv ℝ j (fun q : ℝ × (F × F) => h q.2.1) x‖ ≤ D :=
        (ODE.norm_iteratedFDeriv_comp_contraction (hh.of_le hK1) Lx hLx x hjK').trans
          ((hhb j (by omega) _).trans (by simp [hD]))
      have c5 : ‖iteratedFDeriv ℝ j (fun q : ℝ × (F × F) => ∇ n q.2.1) x‖ ≤ D := by
        refine (ODE.norm_iteratedFDeriv_comp_contraction (contDiff_grad_of hn) Lx hLx x
          hjK').trans ?_
        rw [norm_iteratedFDeriv_grad hn _ hjK]
        exact (hnb (j + 1) (by omega) _).trans (by simp [hD])
      have c6 : ‖iteratedFDeriv ℝ j (fun q : ℝ × (F × F) => ∇ h q.2.1) x‖ ≤ D := by
        refine (ODE.norm_iteratedFDeriv_comp_contraction (contDiff_grad_of hh) Lx hLx x
          hjK').trans ?_
        rw [norm_iteratedFDeriv_grad hh _ hjK]
        exact (hhb (j + 1) (by omega) _).trans (by simp [hD])
      have c7 : ‖iteratedFDeriv ℝ j (fun q : ℝ × (F × F) => q.1) x‖ ≤ D :=
        (norm_iteratedFDeriv_clm_ge1 (ContinuousLinearMap.fst ℝ ℝ (F × F)) x hj1).trans
          (hfst1.trans (by simp [hD]))
      have c8 : ‖iteratedFDeriv ℝ j (fun q : ℝ × (F × F) => q.2.2) x‖ ≤ D :=
        (norm_iteratedFDeriv_clm_ge1 Lp x hj1).trans (hLp.trans (by simp [hD]))
      have k1 : ContDiff ℝ K (fun q : ℝ × (F × F) => χ q.1) := (hχ.of_le (by exact_mod_cast le_top)).comp contDiff_fst
      have k2 : ContDiff ℝ K (fun q : ℝ × (F × F) => c q.2) := hc.comp contDiff_snd
      have k3 : ContDiff ℝ K (fun q : ℝ × (F × F) => n q.2.1) :=
        (hn.of_le hK1).comp (contDiff_fst.comp contDiff_snd)
      have k4 : ContDiff ℝ K (fun q : ℝ × (F × F) => h q.2.1) :=
        (hh.of_le hK1).comp (contDiff_fst.comp contDiff_snd)
      have k5 : ContDiff ℝ K (fun q : ℝ × (F × F) => ∇ n q.2.1) :=
        (contDiff_grad_of hn).comp (contDiff_fst.comp contDiff_snd)
      have k6 : ContDiff ℝ K (fun q : ℝ × (F × F) => ∇ h q.2.1) :=
        (contDiff_grad_of hh).comp (contDiff_fst.comp contDiff_snd)
      have k7 : ContDiff ℝ K (fun q : ℝ × (F × F) => q.1) := contDiff_fst
      have k8 : ContDiff ℝ K (fun q : ℝ × (F × F) => q.2.2) := contDiff_snd.comp contDiff_snd
      have t7 := k7.prodMk k8
      have t6 := k6.prodMk t7
      have t5 := k5.prodMk t6
      have t4 := k4.prodMk t5
      have t3 := k3.prodMk t4
      have t2 := k2.prodMk t3
      unfold rayι
      refine (norm_iteratedFDeriv_prodMk_le k1 t2 x hjK').trans (max_le c1 ?_)
      refine (norm_iteratedFDeriv_prodMk_le k2 t3 x hjK').trans (max_le c2 ?_)
      refine (norm_iteratedFDeriv_prodMk_le k3 t4 x hjK').trans (max_le c3 ?_)
      refine (norm_iteratedFDeriv_prodMk_le k4 t5 x hjK').trans (max_le c4 ?_)
      refine (norm_iteratedFDeriv_prodMk_le k5 t6 x hjK').trans (max_le c5 ?_)
      refine (norm_iteratedFDeriv_prodMk_le k6 t7 x hjK').trans (max_le c6 ?_)
      exact (norm_iteratedFDeriv_prodMk_le k7 k8 x hjK').trans (max_le c7 c8)
    have hb := (hΦ.mono (le_max_left CΦ 0)).comp (le_max_right _ _) hιc.contDiffOn hD1
      hUo.uniqueDiffOn hto.uniqueDiffOn hmaps
    have := hb.2 i hi q hqU
    rwa [iteratedFDerivWithin_of_isOpen i hUo hqU] at this
  · -- outside: the field vanishes near `q`
    have hz : (rayΦ ∘ rayι χ n h c) =ᶠ[𝓝 q] fun _ => 0 := by
      simp only [hU, mem_setOf_eq, not_and_or, not_lt] at hqU
      rcases hqU with h1 | h1
      · have := (continuous_fst.continuousAt (x := q)).tendsto.eventually (hχs q.1 h1)
        filter_upwards [this] with q' hq'
        simp [rayΦ, rayι, hq']
      · have hopen : IsOpen {q' : ℝ × (F × F) | P < ‖q'.2.2‖} :=
          isOpen_lt continuous_const (by fun_prop)
        filter_upwards [hopen.mem_nhds (show P < ‖q.2.2‖ by linarith)] with q' hq'
        have : c q'.2 = 0 := by
          by_contra hne; exact absurd (hcs _ hne) (not_le.2 hq')
        simp [rayΦ, rayι, this]
    rw [(hz.iteratedFDeriv ℝ i).self_of_nhds]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp; positivity
    · rw [iteratedFDeriv_const_of_ne h0.ne', Pi.zero_apply, norm_zero]; positivity


/-- **uniform bounds for the ray flow with a medium parameter**: on the strip `|τ| < r/3`,
the derivatives of order `1, …, K` of `(τ, a) ↦ φ_τ(t, a)` are bounded by a constant
depending only on the class bounds -/
theorem ray_flow_bound (K : ℕ) {a₁ H r Bc P : ℝ} (ha : 0 < a₁) (hr : 0 < r) : ∃ C : ℝ,
    ∀ (n h : F → ℝ) (c : F × F → ℝ),
    ContDiff ℝ ((K : WithTop ℕ∞) + 2) n → ContDiff ℝ ((K : WithTop ℕ∞) + 2) h →
    (∀ i ≤ K + 2, ∀ x, ‖iteratedFDeriv ℝ i n x‖ ≤ H) →
    (∀ i ≤ K + 2, ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ H) →
    (∀ τ ∈ Icc (-r) r, ∀ x, a₁ ≤ n x + τ * h x) →
    ContDiff ℝ ((K : WithTop ℕ∞) + 1) c → HasCompactSupport c →
    (∀ i ≤ K + 1, ∀ z, ‖iteratedFDeriv ℝ i c z‖ ≤ Bc) → (∀ z, c z ≠ 0 → ‖z.2‖ ≤ P) →
    ∀ {φ : ℝ → ℝ → F × F → F × F}, (∀ τ a, φ τ 0 a = a) →
    (∀ τ a, Continuous fun s => φ τ s a) →
    (∀ τ ∈ Ioo (-r) r, ∀ a, ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => φ τ s a)
      (rayVc (fun x => n x + τ * h x) c (φ τ s a)) (Ici s) s) →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ i, 1 ≤ i → i ≤ K → ∀ q : ℝ × (F × F), |q.1| < r / 3 →
      ‖iteratedFDeriv ℝ i (fun q : ℝ × (F × F) => φ q.1 t q.2) q‖ ≤ C := by
  let χb : ContDiffBump (0 : ℝ) := ⟨r / 3, 2 * r / 5, by positivity, by linarith⟩
  obtain ⟨Bχ, -, hBχ⟩ := ODE.exists_bound_iteratedFDeriv (K := K + 1) (f := (χb : ℝ → ℝ))
    χb.contDiff χb.hasCompactSupport
  obtain ⟨M, hM0, hM⟩ := frozRay_bound (F := F) (K + 1) (H := H) (r := r) (Bc := Bc) (P := P)
    (Bχ := Bχ) ha
  obtain ⟨C, hC⟩ := ODE.flow_bound K (E := ℝ × (F × F)) M
  refine ⟨C, ?_⟩
  intro n h c hn hh hnb hhb hpos hc hcs hcb hcP φ hφ0 hφc hφd t ht i hi1 hiK q hq
  set V : ℝ × (F × F) → ℝ × (F × F) :=
    fun q => ((0:ℝ), (χb : ℝ → ℝ) q.1 • rayVc (fun x => n x + q.1 * h x) c q.2) with hVd
  have hK2 : ((K + 1 : ℕ) : WithTop ℕ∞) + 1 = (K : WithTop ℕ∞) + 2 := by
    push_cast; rw [add_assoc]; norm_num
  have hK1 : ((K + 1 : ℕ) : WithTop ℕ∞) = (K : WithTop ℕ∞) + 1 := by push_cast; rfl
  have hχs : ∀ s : ℝ, r / 2 ≤ |s| → (χb : ℝ → ℝ) =ᶠ[𝓝 s] 0 := by
    intro s hs
    have hopen : IsOpen {s' : ℝ | 2 * r / 5 < |s'|} :=
      isOpen_lt (f := fun _ : ℝ => 2 * r / 5) (g := fun s' : ℝ => |s'|) (by fun_prop) (by fun_prop)
    filter_upwards [hopen.mem_nhds (show 2 * r / 5 < |s| by linarith)] with s' hs'
    exact χb.zero_of_le_dist (by simp [χb, Real.dist_eq]; exact hs'.le)
  have hχ1 : ∀ s, |(χb : ℝ → ℝ) s| ≤ 1 := fun s => by
    rw [abs_of_nonneg χb.nonneg]; exact χb.le_one
  have hMb := hM (χb : ℝ → ℝ) n h c χb.contDiff (fun i hi s => hBχ i hi s) hχs hχ1
    (hK2 ▸ hn) (hK2 ▸ hh) (fun i hi x => hnb i (by omega) x) (fun i hi x => hhb i (by omega) x)
    hpos (hK1 ▸ hc) (fun i hi z => hcb i (by omega) z) hcP
  -- the frozen field is `C^{K+1}` with compact support
  have hVc : ContDiff ℝ ((K : WithTop ℕ∞) + 1) V := by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    by_cases hq' : |q.1| < r
    · have hS : Ioo (-r) r ×ˢ (univ : Set (F × F)) ∈ 𝓝 q :=
        (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨abs_lt.1 hq', mem_univ _⟩
      have hposr : ∀ t ∈ Ioo (-r) r, ∀ x, 0 < n x + t * h x := fun t ht x =>
        ha.trans_le (hpos t ⟨ht.1.le, ht.2.le⟩ x)
      have hr' := contDiffOn_rayVc_param (m := (K : WithTop ℕ∞) + 1)
        (by rw [add_assoc]; exact hn.of_le (by norm_num))
        (by rw [add_assoc]; exact hh.of_le (by norm_num)) hposr hc
      exact contDiffAt_const.prodMk ((χb.contDiff.comp contDiff_fst).contDiffAt.smul
        (hr'.contDiffAt hS))
    · have hz : V =ᶠ[𝓝 q] fun _ => 0 := by
        have := (continuous_fst.continuousAt (x := q)).tendsto.eventually
          (hχs q.1 (by push_neg at hq'; linarith))
        filter_upwards [this] with q' hq''
        simp [hVd, hq'']
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hVs : HasCompactSupport V := by
    refine HasCompactSupport.intro (χb.hasCompactSupport.prod hcs) fun q hq => ?_
    simp only [mem_prod, not_and_or] at hq
    rcases hq with h1 | h1
    · simp [hVd, image_eq_zero_of_notMem_tsupport h1]
    · simp [hVd, rayVc, image_eq_zero_of_notMem_tsupport h1]
  -- its flow
  have hV1 : ContDiff ℝ 1 V := hVc.of_le (by simp)
  obtain ⟨LV, hLV⟩ := (hV1.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hVs.fderiv (𝕜 := ℝ))
  have hLV0 : 0 ≤ LV := (norm_nonneg _).trans (hLV 0)
  obtain ⟨KV, hKV⟩ := hV1.lipschitzWith_of_hasCompactSupport hVs (by norm_num)
  obtain ⟨ψ, hψ0, hψc, hψd⟩ := ODE.flow_exists (V := V) (DV := fderiv ℝ V) (L := ⟨LV, hLV0⟩)
    (fun x => ((hV1.differentiable (by norm_num)) x).hasFDerivAt) (fun x => hLV x) zero_le_one
  have hψb := hC hVc hVs (fun i hi z => hMb i hi z) hψ0 hψc hψd t ht
  have hψk := ODE.flow_contDiff K hVc hVs zero_le_one hψ0 hψc hψd t ht
  -- on the strip the frozen flow is the ray flow
  have hfr : ∀ q' : ℝ × (F × F), |q'.1| ≤ r / 3 → ψ t q' = (q'.1, φ q'.1 t q'.2) := by
    intro q' hq'
    have h1 : (χb : ℝ → ℝ) q'.1 = 1 := χb.one_of_mem_closedBall (by
      simp [χb, Real.dist_eq]; exact hq')
    have hsol : ∀ s ∈ Ico (0:ℝ) 1, HasDerivWithinAt (fun s => ((q'.1, φ q'.1 s q'.2) :
        ℝ × (F × F))) (V (q'.1, φ q'.1 s q'.2)) (Ici s) s := by
      intro s hs
      have := (hasDerivWithinAt_const s (Ici s) q'.1).prodMk (hφd q'.1 ⟨by linarith [(abs_le.1 hq').1], by linarith [(abs_le.1 hq').2]⟩ q'.2 s hs)
      convert this using 1
      simp [hVd, h1]
    exact ODE.sol_unique hKV (hψc q').continuousOn (hψd q')
      (continuous_const.prodMk (hφc q'.1 q'.2)).continuousOn hsol
      (by rw [hψ0, hφ0]) t ht
  have hev : (fun q' : ℝ × (F × F) => φ q'.1 t q'.2) =ᶠ[𝓝 q] fun q' => (ψ t q').2 := by
    have hopen : IsOpen {q' : ℝ × (F × F) | |q'.1| < r / 3} :=
      isOpen_lt (f := fun q' : ℝ × (F × F) => |q'.1|) (g := fun _ => r / 3) (by fun_prop)
        (by fun_prop)
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    rw [hfr q' hq'.le]
  rw [(hev.iteratedFDeriv ℝ i).self_of_nhds]
  have hiK' : (i : WithTop ℕ∞) ≤ (K : WithTop ℕ∞) := by exact_mod_cast hiK
  have hsnd1 : ‖ContinuousLinearMap.snd ℝ ℝ (F × F)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simpa using norm_snd_le q
  have := ContinuousLinearMap.norm_iteratedFDeriv_comp_left
    (L := ContinuousLinearMap.snd ℝ ℝ (F × F)) (f := ψ t) (x := q) hψk.contDiffAt hiK'
  refine (this.trans (mul_le_of_le_one_left (norm_nonneg _) hsnd1)).trans ?_
  exact hψb i hi1 hiK q


end PaperVerify.Travel
