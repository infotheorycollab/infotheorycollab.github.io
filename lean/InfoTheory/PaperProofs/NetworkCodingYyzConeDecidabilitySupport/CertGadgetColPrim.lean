import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetColData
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

section
variable [Primcodable A] [Primcodable B]
lemma exList {xs : A → List B} {p : A → B → Prop} (hx : Primrec xs)
    (hp : PrimrecPred (fun x : A × B => p x.1 x.2)) :
    PrimrecPred (fun a => ∃ b ∈ xs a, p a b) := by
  have k : PrimrecRel (fun b a => p a b) := hp.comp (Primrec.snd.pair Primrec.fst)
  exact k.exists_mem_list.comp hx Primrec.id

lemma allList {xs : A → List B} {p : A → B → Prop} (hx : Primrec xs)
    (hp : PrimrecPred (fun x : A × B => p x.1 x.2)) :
    PrimrecPred (fun a => ∀ b ∈ xs a, p a b) := by
  have k : PrimrecRel (fun b a => p a b) := hp.comp (Primrec.snd.pair Primrec.fst)
  exact k.forall_mem_list.comp hx Primrec.id

lemma prim_elim [Primcodable X] {f : A → X} {g : B → X} (hf : Primrec f) (hg : Primrec g) :
    Primrec (Sum.elim f g) :=
  prim_cases (f := fun _ => f) (g := fun _ => g) Primrec.id
    (hf.comp Primrec.snd).to₂ (hg.comp Primrec.snd).to₂
end

lemma dim : Primrec (fun v : RationalEntropyCode => v.1.arity) :=
  IneqCode.prim_arity.comp Primrec.fst

namespace C
lemma p_store : Primrec store := Primrec.sumInr.comp Primrec.sumInl
lemma p_gate : Primrec gate := Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInl)
lemma p_relay : Primrec relay := Primrec.sumInr.comp (Primrec.sumInr.comp Primrec.sumInr)

lemma p_wires : Primrec wires := by
  have h : Primrec (fun v : RationalEntropyCode => none :: (ports v.1.arity).map some) :=
    Primrec.list_cons.comp (Primrec.const none)
      (Primrec.list_map (prim_ports.comp dim) (Primrec.option_some.comp Primrec.snd).to₂)
  exact prim_cross (prim_labels.comp dim) (prim_cross (h.comp Primrec.fst)
    (Primrec.list_range.comp (prim_width.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst))).to₂).to₂

lemma p_nodes : Primrec nodes :=
  prim_plus (Primrec.const [()]) (prim_plus (prim_labels.comp dim)
    (prim_plus (prim_ports.comp dim) p_wires))

lemma p_fragments : Primrec fragments :=
  prim_cross (prim_subs.comp dim) (Primrec.list_range.comp
    (prim_width.comp Primrec.fst (prim_sourceTag.comp Primrec.snd))).to₂

lemma p_start : Primrec start := by
  have h : Primrec produce :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const home) p_gate
  exact Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (h.comp Primrec.fst)
    (p_store.comp (Primrec.fst.comp Primrec.fst)).to₂

lemma p_finish : Primrec finish :=
  Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (p_store.comp Primrec.fst)
    (p_gate.comp Primrec.snd).to₂

lemma p_depth : Primrec depth :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const 0)
    (Primrec.ite ((Primrec.eq.comp Primrec.fst (Primrec.const 3)).or
       (Primrec.eq.comp Primrec.fst (Primrec.const 5))) (Primrec.const 2) (Primrec.const 1))

lemma p_stage : Primrec stage :=
  Primrec.ite (Primrec.nat_le.comp (Primrec.const 6) Primrec.fst) (Primrec.const 3) p_depth

lemma p_phase : Primrec phase :=
  prim_elim (Primrec.const 0) (prim_elim
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) p_depth) (Primrec.const 2))
    (prim_elim (Primrec.nat_mul.comp (Primrec.const 4) p_stage)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) (p_depth.comp Primrec.fst))
        (Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.const true)) (Primrec.const 3) (Primrec.const 1)))))

end C

open Lean in
run_cmd do
  for n in #[``exList, ``allList, ``prim_elim, ``dim, ``C.p_store, ``C.p_gate, ``C.p_relay, ``C.p_wires, ``C.p_nodes, ``C.p_fragments, ``C.p_start, ``C.p_finish, ``C.p_depth, ``C.p_stage, ``C.p_phase] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
