import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryChartInverse
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.GeometryAndDimension

/-! Every profile in the labeled block stratum is reconstructed from the
same chart coordinates. -/

open Finset Matrix Set

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

variable {N r : ℕ} {blk : Fin N → Fin r} {rep : Fin r → Fin N}

theorem chartRead_profile_diagonal (P : MarginalProfile N) (i : Fin N) :
    chartDiagonal (chartRead (blk := blk) rep (profileCoordinates P)) i = P.aMat i i :=
  (P.aMat_diag i).symm

private theorem chartRead_profile_coupling (hrep : Function.RightInverse rep blk)
    (P : MarginalProfile N) (hA : P.CondA) (hB : P.CondB) (m n : Fin r) :
    chartCoupling (chartRead (blk := blk) rep (profileCoordinates P)) m n =
      P.blockCoupling hA hB (Quotient.mk _ (rep m)) (Quotient.mk _ (rep n)) := by
  by_cases hm : m = n
  · subst n; rw [chartCoupling, dite_eq_left rfl, P.blockCoupling_diag]
  · have hij : rep m ≠ rep n := fun h => hm ((hrep m).symm.trans ((congrArg blk h).trans (hrep n)))
    rw [chartCoupling, dite_eq_right hm]
    change (P.q {rep m} (rep m) - P.q {rep m, rep n} (rep m)) * P.q {rep n} (rep n) /
      (P.q {rep m} (rep m) * P.q {rep m, rep n} (rep n)) =
        P.aMat (rep m) (rep n) / P.aMat (rep n) (rep n)
    rw [P.aMat_offdiag hij, P.aMat_diag]
    field_simp [(P.pos {rep n} (rep n) (by simp)).ne']

private theorem chartRead_profile_aMat (hrep : Function.RightInverse rep blk)
    (P : MarginalProfile N) (hA : P.CondA) (hB : P.CondB)
    (hblk : ∀ i j, P.blockRel i j ↔ blk i = blk j) (i j : Fin N) :
    chartCoupling (chartRead (blk := blk) rep (profileCoordinates P)) (blk i) (blk j) *
      chartDiagonal (chartRead (blk := blk) rep (profileCoordinates P)) j = P.aMat i j := by
  have hi : Quotient.mk (P.blockSetoid hA hB) (rep (blk i)) = Quotient.mk _ i :=
    Quotient.sound ((hblk _ _).mpr (hrep (blk i)))
  have hj : Quotient.mk (P.blockSetoid hA hB) (rep (blk j)) = Quotient.mk _ j :=
    Quotient.sound ((hblk _ _).mpr (hrep (blk j)))
  rw [chartRead_profile_coupling hrep P hA hB, hi, hj, chartRead_profile_diagonal]
  exact (P.aMat_eq_blockCoupling_mul hA hB i j).symm

theorem chartRead_profile_regular (hrep : Function.RightInverse rep blk)
    (P : MarginalProfile N) (hA : P.CondA) (hB : P.CondB)
    (hblk : ∀ i j, P.blockRel i j ↔ blk i = blk j) :
    chartRead (blk := blk) rep (profileCoordinates P) ∈ chartParamRegular := by
  classical
  let θ := chartRead (blk := blk) rep (profileCoordinates P)
  refine ⟨fun i => (chartRead_profile_diagonal (blk := blk) (rep := rep) P i).symm ▸ (P.aMat_diag_pos i).ne', ?_⟩
  intro B
  let tag : Fin r → Quotient (P.blockSetoid hA hB) := fun m => Quotient.mk _ (rep m)
  have htag : Function.Injective tag := by
    intro m n hmn
    simpa only [hrep m, hrep n] using (hblk _ _).mp (Quotient.exact hmn)
  by_cases hBe : B.Nonempty
  · let B' := B.image tag
    let f : B → B' := fun m => ⟨tag m, mem_image_of_mem _ m.property⟩
    have hf : Function.Bijective f := by
      constructor
      · exact fun a b h => Subtype.ext (htag (congrArg Subtype.val h))
      · intro b
        obtain ⟨m, hm, he⟩ := mem_image.mp b.property
        exact ⟨⟨m,hm⟩,Subtype.ext he⟩
    let e := Equiv.ofBijective f hf
    let M : Matrix B' B' ℝ := fun a b => P.blockCoupling hA hB a.val b.val
    have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp
      (Matrix.mulVec_injective_iff_isUnit.mp
        (P.theorem5_part2c_universal_invertibility hA hB B' (hBe.image tag)))).ne_zero
    have heq : chartPrincipal θ B = M.submatrix e e := by
      ext m n
      exact chartRead_profile_coupling hrep P hA hB m.val n.val
    change (chartPrincipal θ B).det ≠ 0
    rwa [heq, Matrix.det_submatrix_equiv_self e]
  · letI : IsEmpty B := ⟨fun b => hBe ⟨b.val,b.property⟩⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero

private theorem chartRead_profile_total (hrep : Function.RightInverse rep blk)
    (P : MarginalProfile N) (hA : P.CondA) (hB : P.CondB)
    (hblk : ∀ i j, P.blockRel i j ↔ blk i = blk j) (S : Finset (Fin N)) (m : S.image blk) :
    chartBlockTotal (chartRead (blk := blk) rep (profileCoordinates P)) (S.image blk) m =
      ∑ i ∈ S.filter (fun i => blk i = m.val), P.aMat i i * P.q S i := by
  let θ := chartRead (blk := blk) rep (profileCoordinates P)
  let B := S.image blk
  let W : B → ℝ := fun b => ∑ i ∈ S.filter (fun i => blk i = b.val), P.aMat i i * P.q S i
  have hdet := (chartRead_profile_regular hrep P hA hB hblk).2 B
  have hW : (chartPrincipal θ B).mulVec W = fun _ => 1 := by
    funext b
    obtain ⟨j,hj,hjb⟩ := mem_image.mp b.property
    have he : P.L j (P.vertex S) = 1 := hA S j hj
    rw [P.L_vertex] at he
    change ∑ a : B, chartCoupling θ b.val a.val *
      (∑ i ∈ S.filter (fun i => blk i = a.val), P.aMat i i * P.q S i) = 1
    rw [← he, Finset.sum_coe_sort B (fun a => chartCoupling θ b.val a *
       ∑ i ∈ S.filter (fun i => blk i = a), P.aMat i i * P.q S i),
      ← Finset.sum_fiberwise_of_maps_to (g := blk)
      (t := B) (fun i hi => mem_image_of_mem blk hi)]
    apply sum_congr rfl
    intro a ha
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hia := (mem_filter.mp hi).2
    have hh := chartRead_profile_aMat hrep P hA hB hblk j i
    rw [chartRead_profile_diagonal] at hh
    rw [← hjb, ← hia, ← mul_assoc, hh]
  exact congrFun ((mulVec_injective_of_det_ne_zero hdet)
    ((chartBlockTotal_solves θ B hdet).trans hW.symm)) m

private theorem chartRead_profile_free (hrep : Function.RightInverse rep blk)
    (P : MarginalProfile N) (hA : P.CondA) (hB : P.CondB)
    (hblk : ∀ i j, P.blockRel i j ↔ blk i = blk j)
    (S : Finset (Fin N)) {i : Fin N} (hi : i ∈ S)
    (j : ChartFreeUser (chartBlockSlice (blk := blk) S i hi)) :
    chartFreeWeight (chartRead (blk := blk) rep (profileCoordinates P))
      (chartBlockSlice (blk := blk) S i hi) (chartBlocks (blk := blk) S i hi) j =
        P.aMat j.val j.val * P.q S j.val := by
  let T := chartBlockSlice (blk := blk) S i hi
  let B := chartBlocks (blk := blk) S i hi
  let S' := chartSample rep T B
  have hjT : j.val ∈ T.val := mem_of_mem_erase j.property
  have hjS' : j.val ∈ S' := mem_union.mpr (Or.inl hjT)
  have hiT : i ∈ T.val := mem_filter.mpr ⟨hi,rfl⟩
  have hSS' : S'.image blk = S.image blk := chartSample_blocks rep hrep T B
  have hjSl := chartSample_slice rep hrep T B hiT
  have hq : P.q S' j.val = P.q S j.val := by
    apply P.theorem5_part2d_block_independence hA hB hjS'
    · intro m
      constructor
      · rintro ⟨k,hk,hm⟩
        have hk' : blk k ∈ S.image blk := hSS' ▸ mem_image_of_mem blk hk
        obtain ⟨l,hl,hlk⟩ := mem_image.mp hk'
        exact ⟨l,hl,(Quotient.sound ((hblk l k).mpr hlk)).trans hm⟩
      · rintro ⟨k,hk,hm⟩
        have hk' : blk k ∈ S'.image blk := hSS'.symm ▸ mem_image_of_mem blk hk
        obtain ⟨l,hl,hlk⟩ := mem_image.mp hk'
        exact ⟨l,hl,(Quotient.sound ((hblk l k).mpr hlk)).trans hm⟩
    · intro k hk
      have hkb : blk k = blk i := ((hblk _ _).mp hk).symm.trans (T.property.2 _ hjT)
      have he : (chartBlockSlice (blk := blk) S' i (mem_union.mpr (Or.inl hiT))).val = T.val :=
        congrArg Subtype.val hjSl
      have hk' : k ∈ (chartBlockSlice (blk := blk) S' i (mem_union.mpr (Or.inl hiT))).val ↔
          k ∈ T.val := iff_of_eq (congrArg (fun A => k ∈ A) he)
      simpa only [chartBlockSlice, T, mem_filter, hkb, and_true] using hk'
  change P.q S' j.val / P.q {j.val} j.val = _
  rw [hq, P.aMat_diag]
  ring

theorem chartRead_reconstructs (hrep : Function.RightInverse rep blk)
    (P : MarginalProfile N) (hA : P.CondA) (hB : P.CondB)
    (hblk : ∀ i j, P.blockRel i j ↔ blk i = blk j) (S : Finset (Fin N)) (i : Fin N) :
    chartMarginal (chartRead (blk := blk) rep (profileCoordinates P)) S i = P.q S i := by
  by_cases hi : i ∈ S
  · let θ := chartRead (blk := blk) rep (profileCoordinates P)
    let T := chartBlockSlice (blk := blk) S i hi
    let B := chartBlocks (blk := blk) S i hi
    have hiT : i ∈ T.val := mem_filter.mpr ⟨hi,rfl⟩
    have hW : chartWeight θ T B i = P.aMat i i * P.q S i := by
      by_cases hfree : i ∈ T.val.erase (T.val.min' T.property.1)
      · rw [chartWeight, dite_eq_left hfree]
        exact chartRead_profile_free hrep P hA hB hblk S hi ⟨i,hfree⟩
      · have hm := eq_of_mem_of_notMem_erase hiT hfree
        rw [chartWeight, dite_eq_right hfree]
        change chartBlockTotal θ (S.image blk) ⟨blk i,mem_image_of_mem blk hi⟩ -
          (∑ j : ChartFreeUser T, chartFreeWeight θ T B j) = _
        rw [chartRead_profile_total hrep P hA hB hblk]
        change (∑ j ∈ T.val, P.aMat j j * P.q S j) -
          (∑ j : ChartFreeUser T, chartFreeWeight θ T B j) = _
        have hs : (∑ j : ChartFreeUser T, chartFreeWeight θ T B j) =
            ∑ j ∈ T.val.erase (T.val.min' T.property.1), P.aMat j j * P.q S j := by
          calc
            (∑ j : ChartFreeUser T, chartFreeWeight θ T B j) =
                ∑ j : ChartFreeUser T, P.aMat j.val j.val * P.q S j.val :=
              sum_congr rfl fun j _ => chartRead_profile_free hrep P hA hB hblk S hi j
            _ = _ := Finset.sum_coe_sort (T.val.erase (T.val.min' T.property.1))
              (fun j : Fin N => P.aMat j j * P.q S j)
        have he : (∑ j : ChartFreeUser T, chartFreeWeight θ T B j) =
            ∑ j ∈ T.val.erase i, P.aMat j j * P.q S j :=
          hs.trans (congrArg (fun k => ∑ j ∈ T.val.erase k, P.aMat j j * P.q S j) hm.symm)
        rw [he, ← Finset.sum_erase_add _ _ hiT]
        ring
    change chartMarginal θ S i = _
    rw [chartMarginal, dite_eq_left hi, hW, chartRead_profile_diagonal]
    exact mul_div_cancel_left₀ _ (P.aMat_diag_pos i).ne'
  · rw [chartMarginal, dite_eq_right hi, P.zero_of_not_mem S i hi]

theorem profileBlockStratum_eq_chart_image (hrep : Function.RightInverse rep blk) :
    profileBlockStratum blk = chartWrite '' {θ : ChartParameters blk | ChartFeasible θ} := by
  ext x
  constructor
  · rintro ⟨P,hA,hB,hblk,rfl⟩
    let θ := chartRead (blk := blk) rep (profileCoordinates P)
    have hq := chartRead_reconstructs hrep P hA hB hblk
    refine ⟨θ, ⟨chartRead_profile_regular hrep P hA hB hblk, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro m n
      rw [show θ = chartRead _ _ from rfl, chartRead_profile_coupling hrep P hA hB]
      by_cases h : Quotient.mk (P.blockSetoid hA hB) (rep m) = Quotient.mk _ (rep n)
      · rw [h, P.blockCoupling_diag]; exact zero_le_one
      · exact (P.blockCoupling_offdiag_lt_one hA hB h).1
    · intro m n hmn
      rw [show θ = chartRead _ _ from rfl, chartRead_profile_coupling hrep P hA hB]
      apply (P.blockCoupling_offdiag_lt_one hA hB ?_).2
      intro he
      exact hmn (by simpa only [hrep m, hrep n] using (hblk _ _).mp (Quotient.exact he))
    · intro S i hi; simpa only [θ,hq S i] using P.pos S i hi
    · intro S i hi; simpa only [θ,hq S i] using P.le_one S i hi
    · intro S S' hS i hi; simpa only [θ,hq S i,hq S' i] using P.mono hS i hi
    · intro S m hm
      have hn : rep m ∉ S := fun h => hm (by simpa only [hrep m] using Finset.mem_image_of_mem blk h)
      have he := hB S (rep m) hn
      rw [P.L_vertex] at he
      change ∑ i ∈ S, chartCoupling θ m (blk i) * (chartDiagonal θ i * chartMarginal θ S i) ≤ 1
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) he
      have hrow := chartRead_profile_aMat hrep P hA hB hblk (rep m) i
      rw [hrep m] at hrow
      rw [← mul_assoc]
      dsimp only [θ]
      rw [hrow, hq S i]
    · funext c
      exact hq c.val.1 c.val.2
  · rintro ⟨θ,hθ,rfl⟩
    exact chartWrite_mem_stratum hθ

open Lean Elab Command in
run_cmd do
  for n in [``chartRead_profile_regular, ``chartRead_reconstructs, ``profileBlockStratum_eq_chart_image] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
