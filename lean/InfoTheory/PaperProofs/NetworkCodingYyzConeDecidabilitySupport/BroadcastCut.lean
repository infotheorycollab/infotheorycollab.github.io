import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Relay
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GadgetIC
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Dag
namespace IC
variable {n : ℕ} (I : IC n) (c : ℕ)
variable {h : Finset (idx (I.dag c)) → ℝ}

lemma src_union (A : Finset (Fin n)) :
    A.biUnion (I.sourceGroup c) ⊆ (system (I.dag c)).src := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact I.sourceGroup_subset c i hi

/-- Several demands with identical side information give one cut. -/
theorem common_cut (S T : Finset (Fin n)) (hst : Disjoint S T)
    (hd : ∀ i ∈ T, (i,S) ∈ I.demands) {r : ℝ} (hp : IsPolymatroid _ h)
    (hi : (system (I.dag c)).independent h)
    (ht : (system (I.dag c)).deterministic h)
    (hf : (system (I.dag c)).positiveRank h r) :
    (∑ i ∈ T, (I.w i:ℝ)) * r ≤ I.bc := by
  let A := S.biUnion (I.sourceGroup c)
  let B := T.biUnion (I.sourceGroup c)
  let C := I.context c S
  have ha := I.src_union c S
  have hb := I.src_union c T
  have he : h (C ∪ B) = h C := by
    apply add_determined hp
    intro j hj
    obtain ⟨i,hit,hji⟩ := mem_biUnion.mp hj
    have hk := I.sink_poly c hp ht hf.1 ⟨(i,S),hd i hit⟩
    change h (I.context c (insert i S)) = h C at hk
    refine le_antisymm ((hp.2.1 _ _ ?_).trans hk.le) (hp.2.1 _ _ (subset_insert _ _))
    simp only [C,context,biUnion_insert]
    exact insert_subset (mem_union_right _ (mem_union_left _ hji))
      (union_subset_union_right (subset_union_right))
  have hab : Disjoint A B := by
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,his,hij⟩ := mem_biUnion.mp hj
    obtain ⟨k,hkt,hkj⟩ := mem_biUnion.mp hj'
    exact disjoint_left.mp (I.sourceGroup_disjoint c
      (show i ≠ k by rintro rfl;exact disjoint_left.mp hst his hkt)) hij hkj
  have hl := hp.2.1 (A ∪ B) (C ∪ B)
    (union_subset_union (show A ⊆ C from subset_union_right) Subset.rfl)
  rw [he,source_sum hp hi (union_subset ha hb),sum_union hab,
    ← source_sum hp hi ha,← source_sum hp hi hb] at hl
  have hu : h C ≤ h A + I.bc := by
    unfold C context
    rw [union_comm]
    apply (bounded_union hp _ _).trans
    apply add_le_add le_rfl
    apply (sum_le_sum (s:=I.broadcastGroup c)
      (fun j hj => hf.2.2.2 _ (I.broadcastGroup_subset c hj))).trans
    simpa using I.broadcastGroup_card c
  have hc : B.card = ∑ i ∈ T, I.w i := by
    unfold B
    rw [card_biUnion (fun i _ j _ hij => I.sourceGroup_disjoint c hij)]
    simp_rw [I.sourceGroup_card]
  have hs := sum_le_sum (s:=B) (fun i hi => hf.2.2.1 _ (hb hi))
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_sum,← source_sum hp hi hb] at hs
  exact hs.trans (by linarith only [hl,hu])

end IC

open Lean in
run_cmd do
  for n in #[``IC.src_union, ``IC.common_cut] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
