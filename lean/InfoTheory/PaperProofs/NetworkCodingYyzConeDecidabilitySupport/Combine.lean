import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Relay
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.Regroup
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset Dag
namespace IC
variable {n : ℕ} (I : IC n) (c : ℕ)
variable {h : Finset (idx (I.dag c)) → ℝ}

def bundle : Fin (n+1) → Finset (idx (I.dag c)) :=
  Fin.lastCases (I.broadcastGroup c) (I.sourceGroup c)

def grouped (x : Finset (idx (I.dag c)) → ℝ) : Space (n+1) :=
  fun A => x (A.biUnion (I.bundle c))

lemma group_before (A : Finset (Fin n)) :
    before (I.grouped c h) A = h (A.biUnion (I.sourceGroup c)) := by
  apply congrArg h
  ext x
  simp [lift,mem_biUnion,bundle]

lemma group_after (A : Finset (Fin n)) :
    after (I.grouped c h) A = h (I.context c A) - h (I.broadcastGroup c) := by
  have he : (lift A).biUnion (I.bundle c) = A.biUnion (I.sourceGroup c) := by
    ext x
    simp [lift,mem_biUnion,bundle]
  rw [after,contract_apply]
  simp [grouped,biUnion_insert,he,context,bundle]

lemma group_single (i : Fin n) :
    before (I.grouped c h) {i} = h (I.sourceGroup c i) := by simp [group_before]

lemma group_cast : I.grouped c h {Fin.last n} = h (I.broadcastGroup c) := by
  simp [grouped,bundle]

lemma group_mass (hh : h ∈ (system (I.dag c)).outer) {r : ℝ}
    (hs : ∀ i ∈ (system (I.dag c)).src, h {i} = r) (A : Finset (Fin n)) :
    before (I.grouped c h) A = ∑ i ∈ A, (I.w i:ℝ)*r := by
  have hp := (system (I.dag c)).outer_poly hh
  have hu : A.biUnion (I.sourceGroup c) ⊆ (system (I.dag c)).src := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact I.sourceGroup_subset c i hi
  rw [group_before,source_sum hp hh.2.1 hu,sum_biUnion]
  · apply sum_congr rfl
    intro i _
    calc
      _ = ∑ _j ∈ I.sourceGroup c i, r :=
        sum_congr rfl (fun _ hj => hs _ (I.sourceGroup_subset c i hj))
      _ = _ := by rw [sum_const,nsmul_eq_mul,I.sourceGroup_card]
  · exact fun _ _ _ _ hij => I.sourceGroup_disjoint c hij

lemma group_broadcast {r : ℝ} (hh : h ∈ (system (I.dag c)).outer)
    (hf : (system (I.dag c)).positiveRank h r) :
    I.grouped c h {Fin.last n} ≤ I.bc := by
  rw [group_cast]
  apply (sum_bound ((system (I.dag c)).outer_poly hh) _).trans
  calc
    _ ≤ ∑ _j ∈ I.broadcastGroup c, (1:ℝ) :=
      sum_le_sum fun j hj => hf.2.2.2 _ (I.broadcastGroup_subset c hj)
    _ ≤ _ := by simpa using I.broadcastGroup_card c

end IC

open Lean in
run_cmd do
  for n in #[``IC.group_before, ``IC.group_after, ``IC.group_single, ``IC.group_cast, ``IC.group_mass, ``IC.group_broadcast] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
