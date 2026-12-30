import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.GraphFamilies
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetIndexMain
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertIsoZero
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.OuterRename
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Real Filter Topology

open StrictLinearIipUndecidability CertGadget CertRec
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped Classical
namespace Algorithm
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open Screening

structure ExactFamily (P : Graph → Prop) (f : Code → Graph) : Prop where
  algorithm : Computable f
  member : ∀ v, promise v → P (f v)
  recognizes : ∀ v, promise v → atOne v (f v)
  operational : ∀ g, P g → zero g = capacity g
  outer_eq : ∀ g, P g → capacity g = value outer g

theorem colocated (l : Literature) : ExactFamily ColClass col := by
  refine ⟨prim_col.to_comp,col_mem,fun v hv => (endpoints l v hv).1,?_,?_⟩
  · intro g h
    rw [capacity,if_pos h.1]
    exact l.coloc _ h.1 h.2
  intro g h
  rw [capacity,value,if_pos h.1,if_pos h.1]
  exact l.region g h

lemma index_exact (l : Literature) (g : Graph) (h : ICClass g) :
    zero g = capacity g ∧ capacity g = value outer g := by
  obtain ⟨n,J,c,hd,hn,_,hc,⟨e⟩⟩ := h
  have h₁ := J.dag_nonlocal c hd
  have h₂ := e.nonlocal_iff.mp h₁
  obtain ⟨hz,ha,ho⟩ := J.dag_exact c hd hn hc (l.dense _ (Nat.succ_pos _)) (l.yyz _ h₁)
  rw [zero,capacity,value,if_pos h₂,if_pos h₂,← e.zero_capacity,← e.capacity,hz,ha]
  change _ ∧ J.outer = sSup (Dag.system (net g)).outerRates
  rw [← e.outer_rates,ho]
  exact ⟨rfl,rfl⟩

theorem indexed (l : Literature) : ExactFamily ICClass idx :=
  ⟨prim_idx.to_comp,idx_mem,fun v hv => (endpoints l v hv).2,
    fun g hg => (index_exact l g hg).1,fun g hg => (index_exact l g hg).2⟩

end Algorithm

open Lean in
run_cmd do
  for n in #[``Algorithm.colocated, ``Algorithm.index_exact, ``Algorithm.indexed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
end
