import PaperVerify.IM3X1P

/-!
# The Born identity (preparation for (a1), (a2))

`sol_pert`: `u′ = sol n′ k F` is also the outgoing solution in the medium `n` with source
`F + (pot n′ − pot n)u′`;
`born`: `PP n′ F G − PP n F G = ∫ (pot n′ − pot n)·u_G[n]·u_F[n′]`,
where `pot n′ − pot n = k²(n′² − n²)`.
-/

open Filter Topology MeasureTheory Metric Set InnerProductSpace Module Laplacian Complex
open PaperVerify.PDE PaperVerify.IM8

set_option linter.unusedSectionVars false

namespace PaperVerify.IM3

section

variable {r₀ μ : ℝ} {n n' : E3 → ℝ}

variable (hμ : 0 < μ) (hn : Med r₀ μ n) (hn' : Med r₀ μ n') {k : ℝ} (hk : 1 ≤ k)
include hμ hn hn' hk

lemma sol_pert {F : E3 → ℂ} (hF : Sr F) :
    Sr (fun x => F x + (pot n' k x - pot n k x) * sol n' k F x) ∧
    sol n' k F = sol n k (fun x => F x + (pot n' k x - pot n k x) * sol n' k F x) := by
  obtain ⟨c2, eq', out'⟩ := sol_spec hμ hn' hk hF
  have hW : Sr (fun x => F x + (pot n' k x - pot n k x) * sol n' k F x) :=
    ⟨hF.c1.add (((hn'.pot_contDiff k).sub (hn.pot_contDiff k)).mul (c2.of_le one_le_two)),
      hF.cs.add (hcs_of_zero (ρ := r₀) fun x hx => by
        show (pot n' k x - pot n k x) * sol n' k F x = 0
        rw [hn'.pot_zero k hx, hn.pot_zero k hx, sub_self, zero_mul])⟩
  refine ⟨hW, ?_⟩
  obtain ⟨d2, eqW, outW⟩ := sol_spec hμ hn hk hW
  refine (outgoing_unique hμ hn hk d2 c2 eqW (fun x => ?_) outW out').symm
  have h := eq' x
  simp only [pot]
  push_cast at h ⊢
  linear_combination h

theorem born {F G : E3 → ℂ} (hF : Sr F) (hG : Sr G) :
    PP n' k F G - PP n k F G =
      ∫ x, (pot n' k x - pot n k x) * (sol n k G x * sol n' k F x) := by
  obtain ⟨hW, e⟩ := sol_pert hμ hn hn' hk hF
  have cG := sol_cont hμ hn hk hG
  have cF' := sol_cont hμ hn' hk hF
  have hV : Continuous fun x => pot n' k x - pot n k x :=
    ((hn'.pot_contDiff k).sub (hn.pot_contDiff k)).continuous
  have hVs : HasCompactSupport fun x => (pot n' k x - pot n k x) * sol n' k F x :=
    hcs_of_zero (ρ := r₀) fun x hx => by
      show (pot n' k x - pot n k x) * sol n' k F x = 0
      rw [hn'.pot_zero k hx, hn.pot_zero k hx, sub_self, zero_mul]
  have h1 : PP n' k F G = PP n k (fun x => F x + (pot n' k x - pot n k x) * sol n' k F x) G := by
    rw [PP, PP, ← e]
  have i1 : Integrable fun x => sol n k G x * F x :=
    (cG.mul hF.c1.continuous).integrable_of_hasCompactSupport hF.cs.mul_left
  have i2 : Integrable fun x => sol n k G x * ((pot n' k x - pot n k x) * sol n' k F x) :=
    (cG.mul (hV.mul cF')).integrable_of_hasCompactSupport hVs.mul_left
  have h2 : PP n k G (fun x => F x + (pot n' k x - pot n k x) * sol n' k F x) =
      PP n k G F + ∫ x, sol n k G x * ((pot n' k x - pot n k x) * sol n' k F x) := by
    rw [PP, PP, ← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [h1, PP_symm hμ hn hk hW hG, h2, PP_symm hμ hn hk hG hF, add_sub_cancel_left]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

end

end PaperVerify.IM3

#print axioms PaperVerify.IM3.sol_pert
#print axioms PaperVerify.IM3.born
