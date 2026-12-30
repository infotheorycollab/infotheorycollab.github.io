import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetIndexData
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
lemma p_tidy [Primcodable A] {n : A → ℕ} {s : A → Tag} {xs : A → List Tag}
    (hn : Primrec n) (hs : Primrec s) (hx : Primrec xs) :
    Primrec (fun z => tidy (n z) (s z) (xs z)) :=
  hs.pair (prim_filter (p:=fun z a => a ∈ xs z) (prim_labels.comp hn)
    (member.comp (hx.comp Primrec.fst) Primrec.snd))

lemma p_requests : Primrec requests := by
  have h : Primrec (fun n => (subs n).map sourceTag) :=
    Primrec.list_map prim_subs (prim_sourceTag.comp Primrec.snd).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_map prim_signals (p_tidy Primrec.fst Primrec.snd (h.comp Primrec.fst)).to₂)
    (Primrec.list_map prim_signals (p_tidy Primrec.fst Primrec.snd
      (prim_needs.comp Primrec.fst Primrec.snd)).to₂))
    (Primrec.list_map prim_sinks (p_tidy Primrec.fst
      (prim_sourceTag.comp (prim_target.comp Primrec.fst Primrec.snd))
      (prim_needs.comp Primrec.fst Primrec.snd)).to₂)

lemma p_origin : Primrec origin := Primrec.sumInl
lemma p_relay : Primrec relay := Primrec.sumInr.comp Primrec.sumInl
lemma p_bus : Primrec bus :=
  Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl))
lemma p_dest : Primrec dest :=
  Primrec.sumInr.comp (Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInr))

lemma p_wires : Primrec wires := by
  have h : Primrec (fun v : RationalEntropyCode => none :: (requests v.1.arity).map some) :=
    Primrec.list_cons.comp (Primrec.const none)
      (Primrec.list_map (p_requests.comp dim) (Primrec.option_some.comp Primrec.snd).to₂)
  exact prim_cross (prim_labels.comp dim) (prim_cross (h.comp Primrec.fst)
    (Primrec.list_range.comp (prim_width.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst))).to₂).to₂

lemma p_buses : Primrec buses :=
  Primrec.list_sum (Primrec.list_map (prim_dedup.comp (prim_signals.comp dim)) prim_width)

lemma p_nodes : Primrec nodes :=
  prim_plus (prim_labels.comp dim) (prim_plus p_wires
    (prim_plus (Primrec.const [()]) (prim_plus (Primrec.list_range.comp p_buses)
      (p_requests.comp dim))))

lemma p_fragments : Primrec fragments :=
  prim_cross (prim_labels.comp dim) (Primrec.list_range.comp
    (prim_width.comp Primrec.fst Primrec.snd)).to₂

lemma p_finish : Primrec finish :=
  Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const hub)
    (p_dest.comp Primrec.snd).to₂

lemma p_phase : Primrec phase :=
  prim_elim (Primrec.const 0) (prim_elim (Primrec.const 1)
    (prim_elim (Primrec.const 2) (prim_elim (Primrec.const 3) (Primrec.const 4))))
end I

open Lean in
run_cmd do
  for n in #[``I.p_tidy, ``I.p_requests, ``I.p_origin, ``I.p_relay, ``I.p_bus, ``I.p_dest, ``I.p_wires, ``I.p_buses, ``I.p_nodes, ``I.p_fragments, ``I.p_finish, ``I.p_phase] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
