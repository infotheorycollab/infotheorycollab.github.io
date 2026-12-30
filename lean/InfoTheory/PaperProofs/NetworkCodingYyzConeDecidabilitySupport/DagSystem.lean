import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.DagLabels
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset InfoTheory.Problems.NetworkCodingCapacityDecidability
namespace Dag
variable {V K : ℕ} (N : MultiSourceDAG V K)

def inputs (x : idx N) : Finset (idx N) :=
  Sum.elim (fun _ => ∅) (fun a => view N (tail N a)) ((label N).symm x)

lemma inputs_edge (a : Arc N) : inputs N (e N a) = view N (tail N a) := by
  simp [inputs,e]

def requests : Finset (idx N × Finset (idx N)) :=
  ((univ : Finset (Fin V × Fin K)).filter (fun p => N.dem p.1 p.2 = true)).image
    (fun p => (s N p.2,view N p.1))

def system : System (K + (active N).card) where
  src := sources N
  prev := inputs N
  demands := requests N
  order := by
    intro x hx y hy hy'
    rcases label_cases N x with ⟨i,rfl⟩ | ⟨a,rfl⟩
    · exact (hx (source_label N i)).elim
    rcases label_cases N y with ⟨j,rfl⟩ | ⟨b,rfl⟩
    · exact (hy' (source_label N j)).elim
    rw [inputs_edge,sees_edge] at hy
    exact earlier N a b hy
  source := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := mem_image.mp hp
    exact source_label N q.2

theorem nonlocal_iff (i : Fin K) :
    (system N).nonlocal (s N i) ↔ ∃ v, N.dem v i = true ∧ N.src i ≠ v := by
  constructor
  · rintro ⟨p,hp,he,hn⟩
    change p ∈ requests N at hp
    obtain ⟨⟨v,j⟩,hj,rfl⟩ := mem_image.mp hp
    have hi : j = i := Sum.inl.inj ((label N).injective he)
    subst j
    exact ⟨v,(mem_filter.mp hj).2,fun h => hn ((sees_source N i v).mpr h)⟩
  · rintro ⟨v,hv,hi⟩
    refine ⟨(s N i,view N v),?_,rfl,fun h => hi ((sees_source N i v).mp h)⟩
    change _ ∈ requests N
    exact mem_image.mpr ⟨(v,i),mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

theorem counts :
    (system N).src.card = K ∧ (system N).edges.card = (active N).card := by
  have hs : (system N).src.card = K := by
    change (univ.image (s N)).card = K
    rw [card_image_of_injective _ (show Function.Injective (s N) from
      (label N).injective.comp Sum.inl_injective),card_univ,Fintype.card_fin]
  exact ⟨hs,by simp [System.edges,card_compl,hs]⟩

end Dag

open Lean in
run_cmd do
  for n in #[``Dag.inputs_edge, ``Dag.nonlocal_iff, ``Dag.counts] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
