import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetLabels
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

lemma prim_sourceTag : Primrec sourceTag :=
  (Primrec.const 0).pair (Primrec.id.pair (Primrec.const 0))

lemma prim_letter : Primrec letter := (Primrec.const 1).pair (p2.pair Primrec.id)

lemma prim_partTag (t : ℕ) : Primrec (partTag t) :=
  (Primrec.const t).pair (Primrec.id.pair (Primrec.const 0))

lemma prim_mark (t : ℕ) : Primrec (mark t) := (Primrec.const t).pair Primrec.id

lemma prim_tagList (t : ℕ) : Primrec (fun n => (pairs n).map (mark t)) :=
  Primrec.list_map prim_pairs ((prim_mark t).comp Primrec.snd).to₂

lemma prim_signals : Primrec signals := by
  have a : Primrec (fun n => (List.range n).map letter) :=
    Primrec.list_map Primrec.list_range (prim_letter.comp Primrec.snd).to₂
  have b : Primrec (fun n => (small n).map (partTag 2)) :=
    Primrec.list_map prim_small ((prim_partTag 2).comp Primrec.snd).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp a b) (prim_tagList 3)) (prim_tagList 4)) (prim_tagList 5)

lemma prim_labels : Primrec labels :=
  Primrec.list_append.comp (Primrec.list_map prim_subs (prim_sourceTag.comp Primrec.snd).to₂)
    prim_signals

lemma prim_sinks : Primrec sinks :=
  Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.const [(6,0,0)]) (Primrec.list_map prim_small ((prim_partTag 7).comp Primrec.snd).to₂))
      (prim_tagList 8)) (prim_tagList 9)

lemma prim_ports : Primrec ports := Primrec.list_append.comp prim_signals prim_sinks

open Lean in
run_cmd do
  for n in #[``prim_sourceTag, ``prim_letter, ``prim_partTag, ``prim_mark, ``prim_tagList, ``prim_signals, ``prim_labels, ``prim_sinks, ``prim_ports] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
