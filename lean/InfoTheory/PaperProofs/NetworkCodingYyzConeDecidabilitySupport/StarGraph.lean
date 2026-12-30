import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ScreenView
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Dag CertRec Screening Finset StrictLinearIipUndecidability
namespace Star
variable (n : ℕ)


def graph : Graph := (n,[0],(List.range n).map (fun i => (0,i+1)),[(1,0)])
abbrev N := net (graph n)
abbrev L := idx (N n)

lemma prim_graph : Primrec graph := by
  have h : Primrec (fun n => (List.range n).map (fun i => (0,i+1))) :=
    Primrec.list_map Primrec.list_range
      ((Primrec.const 0).pair (Primrec.succ.comp Primrec.snd)).to₂
  exact Primrec.id.pair ((Primrec.const _).pair (h.pair (Primrec.const _)))

lemma demanded (hn : 0 < n) : Cert.Nonlocal (N n) := by
  apply (CertRec.nonlocal_iff (graph n)).mpr
  exact ⟨1,Nat.succ_lt_succ hn,0,Nat.zero_lt_one,by simp [demand,graph],by simp [source,graph]⟩

def branch (i : Fin n) : Arc (N n) :=
  Screening.arc (graph n) (u:=⟨0,Nat.succ_pos _⟩) (v:=⟨i.val+1,Nat.succ_lt_succ i.isLt⟩)
    ⟨Nat.succ_pos _,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩⟩

lemma onto (a : Arc (N n)) : ∃ i, a = branch n i := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp (arc_live (graph n) a).2
  refine ⟨⟨i,List.mem_range.mp hi⟩,Subtype.ext (ofLex.injective (Prod.ext ?_ ?_))⟩
  · exact Fin.ext (congrArg Prod.fst he.symm)
  exact Fin.ext (congrArg Prod.snd he.symm)

def edgeAt (i : Fin n) := e (N n) (branch n i)

lemma position (i : Fin n) :
    slot (graph n) 0 (i.val+1) = (edgeAt n i).val :=
  slot_eq (graph n) (branch n i)

def root := s (N n) ⟨0,Nat.zero_lt_one⟩

lemma one_source : (system (N n)).src = {root n} := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    have he : i = (⟨0,Nat.zero_lt_one⟩ : Fin 1) := Subsingleton.elim (α:=Fin 1) _ _
    rw [he]
    exact mem_singleton_self _
  · intro hj
    rw [mem_singleton] at hj
    subst j
    exact source_label _ _

end Star

open Lean in
run_cmd do
  for n in #[``Star.prim_graph, ``Star.demanded, ``Star.onto, ``Star.position, ``Star.one_source] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
