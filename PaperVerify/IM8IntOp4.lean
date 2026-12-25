import PaperVerify.IM8IntOp3

/-!
# Integral operators, part 4: removing the assumption that the Hilbert basis is indexed by ℕ

* `countable_of_orthonormal`: an orthonormal family in a separable inner product space is countable;
* `compact_of_countable_basis`: for a countable Hilbert basis, `∑‖T bᵢ‖² < ∞` implies that `T` is compact (finite and
  infinite cases);
* `Vop_compact_sep`: the integral operator `V` is compact if `L²(μ)` is separable.
-/

open MeasureTheory ENNReal Filter Metric

namespace PaperVerify.IM8

section Abstract

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem countable_of_orthonormal [TopologicalSpace.SeparableSpace H] {ι : Type*} {v : ι → H}
    (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => ball (v i) (1 / 2)) ?_
    (fun _ => isOpen_ball) (fun i => ⟨v i, mem_ball_self (by norm_num)⟩)
  intro i j hij
  apply ball_disjoint_ball
  rw [dist_eq_norm]
  have h2 : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, hv.norm_eq_one, hv.norm_eq_one, hv.inner_eq_zero hij]; norm_num
  nlinarith [norm_nonneg (v i - v j)]

theorem compact_of_finite_basis {ι : Type*} [Finite ι] (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] F) :
    IsCompactOperator T := by
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
  have hcl : IsClosed (Submodule.span ℂ (Set.range b) : Set H) :=
    Submodule.closed_of_finiteDimensional _
  have htop : Submodule.span ℂ (Set.range b) = ⊤ := by
    rw [← b.dense_span]; exact (hcl.submodule_topologicalClosure_eq).symm
  have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := by rw [← htop]; exact hfin
  haveI : FiniteDimensional ℂ H := (Submodule.topEquiv (R := ℂ) (M := H)).finiteDimensional
  haveI : ProperSpace H := FiniteDimensional.proper ℂ H
  refine ⟨T '' closedBall 0 1, (isCompact_closedBall 0 1).image T.continuous, ?_⟩
  exact Filter.mem_of_superset (closedBall_mem_nhds 0 one_pos) (fun x hx => ⟨x, hx, rfl⟩)

theorem compact_of_countable_basis {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H)
    (T : H →L[ℂ] F) (hT : Summable fun i => ‖T (b i)‖ ^ (2 : ℝ)) : IsCompactOperator T := by
  rcases finite_or_infinite ι with hι | hι
  · exact compact_of_finite_basis b T
  · obtain ⟨d⟩ := nonempty_denumerable ι
    set e := Denumerable.eqv ι
    refine hs_basis_compact (b.reindex e) T ?_
    have := (e.symm.summable_iff).mpr hT
    simpa [HilbertBasis.reindex_apply, Function.comp_def] using this

theorem compact_of_hs_sep [TopologicalSpace.SeparableSpace H] (T : H →L[ℂ] F)
    (hT : ∀ (w : Set H) [Countable w] (b : HilbertBasis w ℂ H), Summable fun i => ‖T (b i)‖ ^ (2 : ℝ)) :
    IsCompactOperator T := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  haveI : Countable w := countable_of_orthonormal b.orthonormal
  exact compact_of_countable_basis b T (hT w b)

end Abstract

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] {k : α × α → ℂ}

/-- The Hilbert–Schmidt sum for a Hilbert basis with an arbitrary index set (`IM8IntOp3` treats only ℕ). -/
theorem Vop_hs_summable' (hk : StronglyMeasurable k)
    (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    Summable fun i => ‖Vop μ hk hK (b i)‖ ^ (2 : ℝ) := by
  have hmeas : Measurable fun p : α × α => ‖k p‖ₑ ^ (2 : ℝ) := hk.measurable.enorm.pow_const _
  have hle : ∑' i, ∫⁻ x, ‖Vfun μ k (b i) x‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) := by
    rw [← lintegral_tsum (fun i =>
        ((Vf_stronglyMeasurable μ hk (Lp.stronglyMeasurable (b i))).measurable.enorm.pow_const
          _).aemeasurable),
      lintegral_prod _ hmeas.aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_kx_fin μ hk hK] with x hx
    -- pointwise Bessel inequality (arbitrary index set)
    set hg := memLp_kx μ hk hx
    set g : Lp ℂ 2 μ := hg.toLp _
    have hinner : ∀ i, Vfun μ k (b i) x = inner ℂ g (b i) := by
      intro i
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hg] with z hz
      rw [hz, RCLike.inner_apply']
      simp
    have hnorm : ENNReal.ofReal (‖g‖ ^ 2) = ∫⁻ z, ‖k (x, z)‖ₑ ^ (2 : ℝ) ∂μ := by
      have hm : StronglyMeasurable fun z => (starRingEnd ℂ) (k (x, z)) :=
        Complex.continuous_conj.comp_stronglyMeasurable (hk.comp_measurable measurable_prodMk_left)
      rw [Lp.norm_toLp, eLpNorm_two μ _ hm.aestronglyMeasurable]
      simp only [RCLike.eNorm_conj]
      rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
      simpa using hx.ne
    have hterm : ∀ i, ‖Vfun μ k (b i) x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖inner ℂ (b i) g‖ ^ 2) := by
      intro i; rw [enorm_rpow_two, hinner, norm_inner_symm]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
      (b.orthonormal.inner_products_summable (x := g)), ← hnorm]
    exact ENNReal.ofReal_le_ofReal (b.orthonormal.tsum_inner_products_le g)
  simp_rw [Vop_norm_sq μ hk hK]
  exact ENNReal.summable_toReal (ne_top_of_le_ne_top hK hle)

/-- If `L²(μ)` is separable, an integral operator with a square-integrable kernel is compact. -/
theorem Vop_compact_sep [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)] (hk : StronglyMeasurable k)
    (hK : ∫⁻ p, ‖k p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) ≠ ∞) : IsCompactOperator (Vop μ hk hK) :=
  compact_of_hs_sep _ (fun _ _ b => Vop_hs_summable' μ hk hK b)

end PaperVerify.IM8

#print axioms PaperVerify.IM8.Vop_compact_sep
