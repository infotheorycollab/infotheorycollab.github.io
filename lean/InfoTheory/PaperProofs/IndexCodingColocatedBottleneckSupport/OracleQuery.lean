import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.PrimGraph
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Precision
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.WeakQueries
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertGadget CertGadget.Enum CertIso
namespace Render

open Algorithm Precision

/-- Query fields for denominators and precision store their predecessors. -/
abbrev Input := Query Digraph
abbrev Output := Query CertRec.Graph

def design (x : Input) : Design := (x.1,x.2.1,x.2.2.1+1)
def factor (x : Input) := scale (count x.1) (x.2.2.2+1)
def query (x : Input) : Output :=
  (graph (design x),(x.2.2.1+1)*(factor x-1),factor x-1,factor x-1)

theorem p_query : Primrec query := by
  have hp : Primrec (fun x : Input => x.2.1) := Primrec.fst.comp Primrec.snd
  have hq : Primrec (fun x : Input => x.2.2.1+1) :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hk : Primrec (fun x : Input => x.2.2.2+1) :=
    Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hn : Primrec (fun x : Input => count x.1) :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec (fun x : Input => factor x-1) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hn) hk)
      (Primrec.const 1)
  exact (p_graph.comp (Primrec.fst.pair (hp.pair hq))).pair
    ((Primrec.nat_mul.comp hq hd).pair (hd.pair hd))

def answer (f : Output → Bool) (x : Input) :=
  if x.2.1 = 0 then false else f (query x)

theorem computable_answer {f : Output → Bool} (hf : Computable f) :
    Computable (answer f) := by
  have ht : Primrec (fun z : ℕ × Bool => if z.1 = 0 then false else z.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const false) Primrec.snd
  exact ht.to_comp.comp ((Primrec.fst.comp Primrec.snd).to_comp.pair (hf.comp p_query.to_comp))

end Render

open Lean in
run_cmd do
  for n in #[``Render.design, ``Render.factor, ``Render.query, ``Render.p_query, ``Render.answer, ``Render.computable_answer] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
