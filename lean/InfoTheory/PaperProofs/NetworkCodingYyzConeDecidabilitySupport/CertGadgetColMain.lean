import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetColIso
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetColPrim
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

namespace C

lemma p_live : PrimrecRel live := by
  change PrimrecPred (fun z : ℕ × Wire => live z.1 z.2)
  unfold live
  apply allList (Primrec.optionToList.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  exact member.comp (prim_needs.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))

lemma p_link : PRPair link := by
  unfold PRPair link
  apply exList (p_wires.comp (Primrec.fst.comp Primrec.fst))
  let T := ((RationalEntropyCode × Node) × Node) × Wire
  have x : Primrec (fun z : T => z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have y : Primrec (fun z : T => z.1.2) := Primrec.snd.comp Primrec.fst
  have w : Primrec (fun z : T => z.2) := Primrec.snd
  exact (p_live.comp (dim.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) w).and
    (((Primrec.eq.comp x (p_start.comp w)).and (Primrec.eq.comp y (p_relay.comp w))).or
     ((Primrec.eq.comp x (p_relay.comp w)).and (Primrec.eq.comp y (p_finish.comp w))))

lemma p_ask : PRPair (fun v : RationalEntropyCode => ask v.1.arity) := by
  unfold PRPair ask
  let T := (RationalEntropyCode × Node) × Frag
  have n : Primrec (fun z : T => z.1.1.1.arity) := dim.comp (Primrec.fst.comp Primrec.fst)
  have x : Primrec (fun z : T => z.1.2) := Primrec.snd.comp Primrec.fst
  have i : Primrec (fun z : T => z.2.1) := Primrec.fst.comp Primrec.snd
  apply PrimrecPred.or (Primrec.eq.comp x (p_store.comp (prim_sourceTag.comp i)))
  apply exList (prim_sinks.comp n)
  exact (Primrec.eq.comp (x.comp Primrec.fst) (p_gate.comp Primrec.snd)).and
    (Primrec.eq.comp (prim_target.comp (n.comp Primrec.fst) Primrec.snd) (i.comp Primrec.fst))

end C

theorem prim_col : Primrec col :=
  prim_render (prim_levels C.p_nodes (C.p_phase.comp Primrec.snd).to₂)
    (prim_dedup.comp C.p_fragments) (Primrec.const C.home).to₂ C.p_link C.p_ask

theorem col_spec {v : RationalEntropyCode} (hv : promise v) :
    Nonlocal (net (col v)) ∧ dagAsympCapacity (net (col v)) =
      dagAsympCapacity (Col.dag (integerWeights (q v))) :=
  ⟨(C.iso hv).nonlocal_iff.mp (Col.nonlocal _ (integer_pos _ hv.2)),(C.iso hv).capacity.symm⟩

theorem same_source {v : RationalEntropyCode} (hv : promise v) :
    ∀ i j, (net (col v)).src i = (net (col v)).src j :=
  (C.iso hv).colocated (fun _ _ => rfl)

open Lean in
run_cmd do
  for n in #[``C.p_live, ``C.p_link, ``C.p_ask, ``prim_col, ``col_spec, ``same_source] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
