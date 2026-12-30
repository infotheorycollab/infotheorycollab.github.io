import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartRealization

/-! Recover the chart coordinates from singleton, pair, and representative
marginals of the reconstructed profile. -/

open Finset Set

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

variable {N r : ℕ} {blk : Fin N → Fin r}

theorem chartSample_blocks (rep : Fin r → Fin N) (hrep : Function.RightInverse rep blk)
    {m : Fin r} (T : ChartBlockSubset blk m) (B : ChartActiveSet m) :
    (chartSample rep T B).image blk = B.val := by
  ext b
  constructor
  · intro hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    rcases mem_union.mp hj with hjT | hjR
    · simpa only [T.property.2 j hjT] using B.property
    · obtain ⟨n, hn, rfl⟩ := mem_image.mp hjR
      simpa only [hrep n] using mem_of_mem_erase hn
  · intro hb
    by_cases hbm : b = m
    · subst b
      obtain ⟨j,hj⟩ := T.property.1
      exact mem_image.mpr ⟨j, mem_union.mpr (Or.inl hj), T.property.2 j hj⟩
    · exact mem_image.mpr ⟨rep b, mem_union.mpr (Or.inr
        (mem_image_of_mem rep (mem_erase.mpr ⟨hbm,hb⟩))), hrep b⟩

theorem chartSample_slice (rep : Fin r → Fin N) (hrep : Function.RightInverse rep blk)
    {i : Fin N} (T : ChartBlockSubset blk (blk i)) (B : ChartActiveSet (blk i)) (hi : i ∈ T.val) :
    chartBlockSlice (blk := blk) (chartSample rep T B) i (mem_union.mpr (Or.inl hi)) = T := by
  apply Subtype.ext
  ext j
  constructor
  · intro hj
    obtain ⟨hjS, hjbl⟩ := mem_filter.mp hj
    rcases mem_union.mp hjS with hjT | hjR
    · exact hjT
    · obtain ⟨n, hn, rfl⟩ := mem_image.mp hjR
      rw [hrep n] at hjbl
      exact False.elim ((ne_of_mem_erase hn) hjbl)
  · intro hjT
    exact mem_filter.mpr ⟨mem_union.mpr (Or.inl hjT), T.property.2 j hjT⟩

theorem chartRead_write (rep : Fin r → Fin N) (hrep : Function.RightInverse rep blk)
    {θ : ChartParameters blk} (hθ : ChartFeasible θ) :
    chartRead rep (chartWrite θ) = θ := by
  funext c
  rcases c with i | ⟨⟨m,n⟩,hmn⟩ | ⟨m,T,B,i⟩
  · change 1 / chartMarginal θ {i} i = chartDiagonal θ i
    exact (div_eq_iff (hθ.positive {i} i (by simp)).ne').mpr
      (chart_diagonal_mul_singleton hθ.regular i).symm
  · let i := rep m
    let j := rep n
    have hij : i ≠ j := fun h => hmn ((hrep m).symm.trans ((congrArg blk h).trans (hrep n)))
    have h := chartProfile_aMat hθ i j
    rw [(chartProfile hθ).aMat_offdiag hij] at h
    change (chartMarginal θ {i} i - chartMarginal θ {i,j} i) /
      (chartMarginal θ {i} i * chartMarginal θ {i,j} j) =
        chartCoupling θ (blk i) (blk j) * chartDiagonal θ j at h
    change ((chartMarginal θ {i} i - chartMarginal θ {i,j} i) * chartMarginal θ {j} j) /
      (chartMarginal θ {i} i * chartMarginal θ {i,j} j) = _
    rw [show ((chartMarginal θ {i} i - chartMarginal θ {i,j} i) * chartMarginal θ {j} j) /
      (chartMarginal θ {i} i * chartMarginal θ {i,j} j) =
        ((chartMarginal θ {i} i - chartMarginal θ {i,j} i) /
          (chartMarginal θ {i} i * chartMarginal θ {i,j} j)) * chartMarginal θ {j} j
        from (div_mul_eq_mul_div _ _ _).symm]
    rw [h, mul_assoc, chart_diagonal_mul_singleton hθ.regular, mul_one]
    simp only [i,j,hrep m,hrep n,chartCoupling,dif_neg hmn]
  · obtain ⟨i, hfree⟩ := i
    have hi : i ∈ T.val := mem_of_mem_erase hfree
    have hm := T.property.2 i hi
    subst m
    let S := chartSample rep T B
    have hs : i ∈ S := mem_union.mpr (Or.inl hi)
    have hB : chartBlocks (blk := blk) S i hs = B := Subtype.ext (chartSample_blocks rep hrep T B)
    change chartMarginal θ S i / chartMarginal θ {i} i = chartFreeWeight θ T B ⟨i,hfree⟩
    rw [chartMarginal, dif_pos hs, chartSample_slice rep hrep T B hi, hB,
      chartWeight, dif_pos hfree, div_div, chart_diagonal_mul_singleton hθ.regular, div_one]

open Lean Elab Command in
run_cmd do
  for n in [``chartSample_blocks, ``chartSample_slice, ``chartRead_write] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
