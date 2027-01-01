import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.TwoGraphs

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs
open ConicModel Polynomial
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K : ℕ}

lemma select (b : Bool) {x : Fin K → Fin 3 → F} (ha : avoids x)
    (hx : ∀ i, x i 1 ≠ 0 ∨ x i 2 ≠ 0)
    (hq : K*(K+1)+4 < Fintype.card F) :
    ∃ t : F, t^4-t ≠ 0 ∧ (∀ i, minor (x i) (sample b t) ≠ 0) ∧
      ∀ i j, i ≠ j → (columns (x i) (x j) (sample b t)).det ≠ 0 := by
  let S (i : Fin K) := Finset.univ.filter fun t : F => minor (x i) (sample b t) = 0
  let B (i j : Fin K) := Finset.univ.filter fun t : F =>
    (columns (x i) (x j) (sample b t)).det = 0
  let W (i : Fin K) := S i ∪ (Finset.Iio i).biUnion (B i)
  have hw (i : Fin K) : (W i).card ≤ 2+i.val*2 := by
    apply le_trans (Finset.card_union_le _ _)
    apply Nat.add_le_add (projection_count b (x i) (hx i))
    apply Finset.card_biUnion_le.trans
    have he : ∑ _j ∈ Finset.Iio i, 2 = i.val*2 := by simp
    rw [← he]
    exact Finset.sum_le_sum fun j hj => chord_count _ _ _ (ha i j (Finset.mem_Iio.mp hj).ne')
  have hw' : (Finset.univ.biUnion W).card ≤ K*(K+1) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i _ => hw i).trans_eq (sum_count K))
  let P : F[X] := X^4-X
  have hd : P.natDegree = 4 := by
    rw [show P = X^4-X from rfl,natDegree_sub_eq_left_of_natDegree_lt (by simp)];simp
  have hn : P ≠ 0 := by intro h; simp [h] at hd
  have hp : P.roots.toFinset.card ≤ 4 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq hd)
  have hc : ((Finset.univ.biUnion W) ∪ P.roots.toFinset).card < (Finset.univ : Finset F).card :=
    (Finset.card_union_le _ _).trans_lt ((Nat.add_le_add hw' hp).trans_lt (by simpa using hq))
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hb (i j : Fin K) (hj : j < i) : (columns (x i) (x j) (sample b t)).det ≠ 0 := by
    intro he
    exact ht (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_Iio.mpr hj,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)⟩))
  refine ⟨t,fun h => ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
    ((mem_roots hn).mpr (by simpa [IsRoot,P] using h)))),fun i h => ?_,fun i j hij => ?_⟩
  · exact ht (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩))
  · rcases hij.lt_or_gt with h|h
    · intro he
      apply hb j i h
      simp [columns,Matrix.det_fin_three] at he ⊢
      linear_combination -he
    exact hb i j h

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs
