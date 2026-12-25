import PaperVerify.IM3Win2

/-!
# The integral over `x` inside the window

* `win_free`: inside the free-flight window the trajectory is a straight line and
  `S(T*+s) = S(T*) + s`;
* `AA_lip`, `Mm_lip`: Lipschitz bounds for `A, M` in `σ`;
* `mdl_x`: the integral of the model over `x` is `A°e^{ik(S*+p*·D₀)}·mF(s)`;
* `win_int`: `|∫(pk·χψ_σ − model)dx| ≤ C((√k)⁻¹+|D₀|+m₀) k^{−3/2} e^{−ck(s−D₀·p*)²}`.
-/

open Set Filter Topology MeasureTheory Metric InnerProductSpace Matrix Laplacian
open scoped Gradient RealInnerProductSpace NNReal ContDiff Matrix.Norms.L2Operator
open PaperVerify.PDE

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a b : E3}

lemma win_free (hn : 𝒩.mem n) (h : St a b) {Ts τ : ℝ} (hτ : 0 ≤ τ)
    (hf : ∀ σ, |σ - Ts| ≤ τ → 𝒩.r₀ < ‖(traj n (a, b) σ).1‖) :
    ‖(traj n (a, b) Ts).2‖ = 1 ∧ ∀ s, |s| ≤ τ →
      traj n (a, b) (Ts + s) =
        ((traj n (a, b) Ts).1 + s • (traj n (a, b) Ts).2, (traj n (a, b) Ts).2) ∧
      SS (traj n (a, b)) (Ts + s) = SS (traj n (a, b)) Ts + s := by
  have hfs := free_seg (a := a) (b := b) hn (s := Ts - τ) (t := Ts + τ) (fun σ hσ =>
    hf σ (by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]))
  have hp1 : ‖(traj n (a, b) Ts).2‖ = 1 := by
    rw [h.energy hn, hn.nic.one _ (hf Ts (by simpa using hτ)).le]
  obtain ⟨hpT, hxT⟩ := hfs Ts ⟨by linarith, by linarith⟩
  have hwin : ∀ s, |s| ≤ τ → traj n (a, b) (Ts + s) =
      ((traj n (a, b) Ts).1 + s • (traj n (a, b) Ts).2, (traj n (a, b) Ts).2) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hfs (Ts + s) ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
    refine Prod.ext ?_ ?_
    · show (traj n (a, b) (Ts + s)).1 = (traj n (a, b) Ts).1 + s • (traj n (a, b) Ts).2
      rw [h2, hxT, hpT, add_assoc, ← add_smul]
      congr 2; ring
    · show (traj n (a, b) (Ts + s)).2 = (traj n (a, b) Ts).2
      rw [h1, hpT]
  refine ⟨hp1, fun s hs => ⟨hwin s hs, ?_⟩⟩
  have hz := (traj_spec hn.nic (a, b)).1
  have hc : Continuous fun r => ‖(traj n (a, b) r).2‖ ^ 2 := (hz.cont.snd.norm).pow 2
  have e1 : SS (traj n (a, b)) (Ts + s) - SS (traj n (a, b)) Ts =
      ∫ r in Ts..(Ts + s), ‖(traj n (a, b) r).2‖ ^ 2 := by
    rw [SS, SS, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have e2 : ∫ r in Ts..(Ts + s), ‖(traj n (a, b) r).2‖ ^ 2 = ∫ _r in Ts..(Ts + s), (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' : |r - Ts| ≤ τ := by
      have := abs_sub_left_of_mem_uIcc hr
      rw [add_sub_cancel_left] at this
      exact this.trans hs
    have h3 := hwin (r - Ts) hr'
    rw [add_sub_cancel] at h3
    have h4 : (traj n (a, b) r).2 = (traj n (a, b) Ts).2 := by rw [h3]
    show ‖(traj n (a, b) r).2‖ ^ 2 = 1
    rw [h4, hp1]; norm_num
  have e3 : ∫ _r in Ts..(Ts + s), (1 : ℝ) = s := by
    rw [intervalIntegral.integral_const]; simp
  linarith

end

/-! ## Lipschitz bounds for `A, M` in `σ` -/

section

variable {𝒩 : CausticClass} {n : E3 → ℝ} {a b : E3} {w : ℝ} {X Y : ℝ → Mt}

lemma AA_deriv' {W : ℝ → Mt} (h : LinSys W w X Y) (σ : ℝ) :
    HasDerivAt (AA X Y) (AA X Y σ * (-(1 / 2) * (Mm X Y σ).trace)) σ :=
  ((h.trcont.integral_hasStrictDerivAt 0 σ).hasDerivAt.const_mul _).cexp

lemma AA_lip (hL : LinSys (Wr n a b) w X Y) {T : ℝ} (hT : 0 ≤ T) {σ σ' : ℝ} (hσ : σ ∈ Icc 0 T)
    (hσ' : σ' ∈ Icc 0 T) :
    ‖AA X Y σ - AA X Y σ'‖ ≤
      Real.exp (3 / 2 * eT w T ^ 2 * T) * (3 / 2 * eT w T ^ 2) * |σ - σ'| := by
  have h1 := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := AA X Y)
    (f' := fun s => AA X Y s * (-(1 / 2) * (Mm X Y s).trace))
    (C := Real.exp (3 / 2 * eT w T ^ 2 * T) * (3 / 2 * eT w T ^ 2))
    (fun s _ => (AA_deriv' hL s).hasDerivWithinAt) (fun s hs => by
      have a1 := (AA_bound hL hs.1 hs.2).2
      have a2 := (trace_le (Mm X Y s)).trans (mul_le_mul_of_nonneg_left
        (XY_le hL hs.1 hs.2).2.2 (by norm_num : (0 : ℝ) ≤ 3))
      have a5 : ‖(-(1 / 2 : ℂ))‖ = 1 / 2 := by norm_num
      rw [norm_mul, norm_mul, a5]
      calc _ ≤ Real.exp (3 / 2 * eT w T ^ 2 * T) * (1 / 2 * (3 * eT w T ^ 2)) := by gcongr
        _ = _ := by ring) hσ' hσ
  rwa [Real.norm_eq_abs] at h1

lemma Mm_lip (hL : LinSys (Wr n a b) w X Y) {T : ℝ} (hT : 0 ≤ T) {σ σ' : ℝ} (hσ : σ ∈ Icc 0 T)
    (hσ' : σ' ∈ Icc 0 T) :
    ‖Mm X Y σ - Mm X Y σ'‖ ≤ (w + eT w T ^ 2 * eT w T ^ 2) * |σ - σ'| := by
  have h1 := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Mm X Y)
    (f' := fun s => Wr n a b s - Mm X Y s * Mm X Y s) (C := w + eT w T ^ 2 * eT w T ^ 2)
    (fun s _ => (hL.M_deriv s).hasDerivWithinAt) (fun s hs => by
      have a1 := (XY_le hL hs.1 hs.2).2.2
      have a2 := hL.bd s
      refine (norm_sub_le _ _).trans (add_le_add a2 ((norm_mul_le _ _).trans ?_))
      exact mul_le_mul a1 a1 (norm_nonneg _) (by positivity)) hσ' hσ
  rwa [Real.norm_eq_abs] at h1

end

/-! ## The integral of the model over `x` -/

lemma mdl_x {M0 : Mt} (hs : ∀ i j, M0 i j = M0 j i) {k lam : ℝ} (hk : 0 < k) (hl : 0 < lam)
    (e D : E3) (y : E3) (A0 c0 : ℂ) :
    Integrable (fun x : E3 => A0 * Complex.exp (Complex.I * k * (c0 + mph lam M0 e D (x - y)))) ∧
    ∫ x : E3, A0 * Complex.exp (Complex.I * k * (c0 + mph lam M0 e D (x - y))) =
      A0 * Complex.exp (Complex.I * k * c0) *
        ∫ u : E3, Complex.exp (Complex.I * k * mph lam M0 e D u) := by
  have hi := (mdl_inner hs hk hl e D).1
  have e1 : ∀ x : E3, A0 * Complex.exp (Complex.I * k * (c0 + mph lam M0 e D (x - y))) =
      A0 * Complex.exp (Complex.I * k * c0) *
        Complex.exp (Complex.I * k * mph lam M0 e D (x - y)) := fun x => by
    rw [mul_add, Complex.exp_add]; ring
  simp_rw [e1]
  refine ⟨(hi.comp_sub_right y).const_mul _, ?_⟩
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u : E3 => Complex.exp (Complex.I * k * mph lam M0 e D u)) y]

lemma sqrt_div_k {c k : ℝ} (hc : 0 < c) (hk : 0 < k) :
    Real.sqrt (Real.pi / (c * k)) = Real.sqrt (Real.pi / c) * (Real.sqrt k)⁻¹ := by
  have e1 : Real.pi / (c * k) = Real.pi / c * k⁻¹ := by field_simp
  rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_inv]

lemma line_dist (D p : E3) (hp : ‖p‖ = 1) (s : ℝ) : (s - ⟪D, p⟫) ^ 2 ≤ ‖D - s • p‖ ^ 2 := by
  have h1 : ‖D - s • p‖ ^ 2 = ‖D‖ ^ 2 - 2 * s * ⟪D, p⟫ + s ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, hp, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have h2 : ⟪D, p⟫ ^ 2 ≤ ‖D‖ ^ 2 := by
    have := abs_real_inner_le_norm D p
    rw [hp, mul_one] at this
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [h1]; nlinarith

/-- **The bound after integration over `x` inside the window** -/
theorem win_int {c₂ CA LA LM : ℝ} (hc₂ : 0 < c₂) (hc₂' : c₂ ≤ 1) (hCA : 0 ≤ CA) (hLA : 0 ≤ LA)
    (hLM : 0 ≤ LM) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k → ∀ (lam E0 : ℝ) (M0 Ms : Mt),
    (∀ i j, M0 i j = M0 j i) → ‖M0‖ ≤ E0 → E0 + 1 ≤ lam → 0 ≤ E0 →
    (∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf M0 v).im) →
    (∀ v : E3, c₂ * ‖v‖ ^ 2 ≤ (qf Ms v).im) → ∀ (q y xs ps : E3), ‖ps‖ = 1 → ∀ (Ss s : ℝ)
    (As A0 : ℂ), ‖A0‖ ≤ CA → ‖As‖ ≤ CA → ‖As - A0‖ ≤ LA * |s| → ∀ m₀ : ℝ, 0 ≤ m₀ →
    ‖Ms - M0‖ ≤ LM * |s| + m₀ →
    ‖(∫ x, pk k y q (Nl lam M0) x * (chc (xs + s • ps) x * gp k As (Ss + s) (xs + s • ps) ps Ms x)) -
      A0 * Complex.exp (Complex.I * k * ((Ss : ℂ) + ∑ i, ((ps i : ℝ) : ℂ) * (((y - xs) i : ℝ) : ℂ))) *
        mF k lam M0 (ps + q) (y - xs) ps s‖ ≤
      C * ((Real.sqrt k)⁻¹ + ‖y - xs‖ + m₀) * (k⁻¹ * (Real.sqrt k)⁻¹) *
        Real.exp (-(c₂ / 32 * k * (s - ⟪y - xs, ps⟫) ^ 2)) := by
  obtain ⟨C5, hC5, H5⟩ := win_pt2 hc₂ hc₂' hCA hLA hLM
  refine ⟨C5 * (Real.pi / (c₂ / 16)) ^ ((3 : ℝ) / 2), by positivity, ?_⟩
  intro k hk lam E0 M0 Ms hsym hM0 hl hE0 h0 hs q y xs ps hp Ss s As A0 hA0 hAs hdA m₀ hm₀ hdM
  have hk0 : 0 < k := by linarith
  have hl0 : 0 < lam := by linarith
  have hpt := H5 k hk lam E0 M0 Ms hM0 hl h0 hs q y xs ps hp Ss s As A0 hA0 hAs hdA m₀ hm₀ hdM
  -- the model
  obtain ⟨im, em⟩ := mdl_x hsym hk0 hl0 (ps + q) (y - xs - s • ps) y A0
    ((Ss : ℂ) + ∑ i, ((ps i : ℝ) : ℂ) * (((y - xs) i : ℝ) : ℂ))
  have hpS := pk_Sr k y q (Nl lam M0)
  have hcg : Continuous fun x => chc (xs + s • ps) x * gp k As (Ss + s) (xs + s • ps) ps Ms x :=
    ((chc_smooth _).continuous).mul (gp_smooth _ _ _ _ _ _).continuous
  have iP : Integrable fun x => pk k y q (Nl lam M0) x *
      (chc (xs + s • ps) x * gp k As (Ss + s) (xs + s • ps) ps Ms x) :=
    (hpS.c1.continuous.mul hcg).integrable_of_hasCompactSupport hpS.cs.mul_right
  have hmF : mF k lam M0 (ps + q) (y - xs) ps s =
      ∫ u : E3, Complex.exp (Complex.I * k * mph lam M0 (ps + q) (y - xs - s • ps) u) := rfl
  rw [hmF, ← em, ← integral_sub iP im]
  obtain ⟨ei, eb⟩ := env_int (by positivity : 0 < c₂ / 8 * k) y (xs + s • ps)
  have h3 := norm_integral_le_of_norm_le
    (ei.const_mul (C5 * ((Real.sqrt k)⁻¹ + ‖y - xs‖ + m₀))) (Eventually.of_forall hpt)
  rw [integral_const_mul] at h3
  refine h3.trans ?_
  have e1 : c₂ / 8 * k / 2 = c₂ / 16 * k := by ring
  rw [e1, rpow32 (by positivity) hk0] at eb
  have hD : y - (xs + s • ps) = (y - xs) - s • ps := by abel
  have hline := line_dist (y - xs) ps hp s
  have hexp : Real.exp (-(c₂ / 8 * k / 4 * ‖y - (xs + s • ps)‖ ^ 2)) ≤
      Real.exp (-(c₂ / 32 * k * (s - ⟪y - xs, ps⟫) ^ 2)) := by
    refine Real.exp_le_exp.2 ?_
    rw [hD]
    have := mul_le_mul_of_nonneg_left hline (by positivity : 0 ≤ c₂ / 32 * k)
    linarith
  have hfac : 0 ≤ C5 * ((Real.sqrt k)⁻¹ + ‖y - xs‖ + m₀) := by positivity
  have hP : 0 ≤ (Real.pi / (c₂ / 16)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) := by positivity
  calc _ ≤ C5 * ((Real.sqrt k)⁻¹ + ‖y - xs‖ + m₀) *
        ((Real.pi / (c₂ / 16)) ^ ((3 : ℝ) / 2) * (k⁻¹ * (Real.sqrt k)⁻¹) *
          Real.exp (-(c₂ / 32 * k * (s - ⟪y - xs, ps⟫) ^ 2))) :=
        mul_le_mul_of_nonneg_left (eb.trans (mul_le_mul_of_nonneg_left hexp hP)) hfac
    _ = _ := by ring

end PaperVerify.IM3

#print axioms PaperVerify.IM3.win_free
#print axioms PaperVerify.IM3.AA_lip
#print axioms PaperVerify.IM3.Mm_lip
#print axioms PaperVerify.IM3.win_int
