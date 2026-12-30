import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.System
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ZeroError
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open Finset InfoTheory.Problems.NetworkCodingCapacityDecidability
namespace Dag
variable {V K : ℕ} (N : MultiSourceDAG V K)

def active := (univ : Finset (Fin V ×ₗ Fin V)).filter
  (fun e => (ofLex e).1 < (ofLex e).2 ∧ N.adj (ofLex e).1 (ofLex e).2 = true)

abbrev Arc := ↥(active N)
abbrev idx := Fin (K + (active N).card)
def label : Fin K ⊕ Arc N ≃ idx N :=
  (Equiv.sumCongr (Equiv.refl _) ((active N).orderIsoOfFin rfl).symm.toEquiv).trans
    finSumFinEquiv

def s (i : Fin K) : idx N := label N (.inl i)
def e (a : Arc N) : idx N := label N (.inr a)
def tail (a : Arc N) := (ofLex a.val).1
def tip (a : Arc N) := (ofLex a.val).2
def sources := univ.image (s N)

lemma source_label (i : Fin K) : s N i ∈ sources N := mem_image_of_mem _ (mem_univ _)
lemma edge_label (a : Arc N) : e N a ∉ sources N := by
  rintro ha
  obtain ⟨i,_,hi⟩ := mem_image.mp ha
  cases (label N).injective hi

lemma label_cases (x : idx N) : (∃ i, x = s N i) ∨ (∃ a, x = e N a) := by
  obtain ⟨i,rfl⟩ := (label N).surjective x
  cases i with
  | inl i => exact .inl ⟨i,rfl⟩
  | inr a => exact .inr ⟨a,rfl⟩

lemma earlier (a b : Arc N) (hb : tip N b = tail N a) : e N b < e N a := by
  have ht : tail N b < tip N b := (mem_filter.mp b.property).2.1
  have hba : b < a := Prod.Lex.lt_iff.mpr (.inl (ht.trans_eq hb))
  let f := ((active N).orderIsoOfFin rfl).symm
  change K + (f b).val < K + (f a).val
  have hh : (f b).val < (f a).val := f.strictMono hba
  omega

def view (v : Fin V) : Finset (idx N) :=
  (univ.filter (fun i => N.src i = v)).image (s N) ∪
  (univ.filter (fun a => tip N a = v)).image (e N)

lemma sees_source (i : Fin K) (v : Fin V) : s N i ∈ view N v ↔ N.src i = v := by
  simp [view,s,e,(label N).injective.eq_iff]

lemma sees_edge (a : Arc N) (v : Fin V) : e N a ∈ view N v ↔ tip N a = v := by
  simp [view,s,e,(label N).injective.eq_iff]

end Dag

open Lean in
run_cmd do
  for n in #[``Dag.source_label, ``Dag.edge_label, ``Dag.label_cases, ``Dag.earlier, ``Dag.sees_source, ``Dag.sees_edge] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
