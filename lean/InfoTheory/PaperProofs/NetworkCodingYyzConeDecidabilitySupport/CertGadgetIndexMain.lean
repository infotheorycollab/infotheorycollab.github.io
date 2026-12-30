import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetIndexIso
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetIndexPrim
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertRec CertIso Gadget
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Problems.LinearInformationInequalityDecidability
open Finset
open scoped Classical
variable {X Y A B : Type}

namespace I
lemma p_live : PrimrecPred live := by
  unfold live
  apply allList (Primrec.optionToList.comp (Primrec.fst.comp Primrec.snd))
  exact member.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)

set_option synthInstance.maxSize 512 in
lemma p_link : PRPair link := by
  unfold PRPair link
  let T := (RationalEntropyCode × Node) × Node
  have v : Primrec (fun z : T => z.1.1) := Primrec.fst.comp Primrec.fst
  have x : Primrec (fun z : T => z.1.2) := Primrec.snd.comp Primrec.fst
  have y : Primrec (fun z : T => z.2) := Primrec.snd
  apply PrimrecPred.or
  · apply exList (p_wires.comp v)
    have a : Primrec (fun z : T × Wire => z.2) := Primrec.snd
    exact (p_live.comp a).and
      (((Primrec.eq.comp (x.comp Primrec.fst) (p_origin.comp (Primrec.fst.comp a))).and
        (Primrec.eq.comp (y.comp Primrec.fst) (p_relay.comp a))).or
       ((Primrec.eq.comp (x.comp Primrec.fst) (p_relay.comp a)).and
        (Primrec.eq.comp (y.comp Primrec.fst) (p_finish.comp a))))
  apply someLt (p_buses.comp v)
  apply PrimrecPred.or ((Primrec.eq.comp (x.comp Primrec.fst) (Primrec.const hub)).and
    (Primrec.eq.comp (y.comp Primrec.fst) (p_bus.comp Primrec.snd)))
  apply PrimrecPred.and (Primrec.eq.comp (x.comp Primrec.fst) (p_bus.comp Primrec.snd))
  apply exList (p_requests.comp (dim.comp (v.comp Primrec.fst)))
  exact Primrec.eq.comp (y.comp (Primrec.fst.comp Primrec.fst)) (p_dest.comp Primrec.snd)

lemma p_ask : PRPair (fun v : RationalEntropyCode => ask v.1.arity) := by
  unfold PRPair ask
  let T := (RationalEntropyCode × Node) × Frag
  have n : Primrec (fun z : T => z.1.1.1.arity) := dim.comp (Primrec.fst.comp Primrec.fst)
  have x : Primrec (fun z : T => z.1.2) := Primrec.snd.comp Primrec.fst
  have i : Primrec (fun z : T => z.2.1) := Primrec.fst.comp Primrec.snd
  apply exList (p_requests.comp n)
  exact (Primrec.eq.comp (x.comp Primrec.fst) (p_dest.comp Primrec.snd)).and
    (Primrec.eq.comp (i.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
end I

theorem prim_idx : Primrec idx :=
  prim_render (prim_levels I.p_nodes (I.p_phase.comp Primrec.snd).to₂)
    (prim_dedup.comp I.p_fragments) (I.p_origin.comp (Primrec.fst.comp Primrec.snd)).to₂
    I.p_link I.p_ask

open Lean in
run_cmd do
  for n in #[``I.p_live, ``I.p_link, ``I.p_ask, ``prim_idx] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
