import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPrimNeed
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.ColGraph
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
open Enum

abbrev Wire := Tag × Option Tag × ℕ
abbrev Node := Unit ⊕ Tag ⊕ Tag ⊕ Wire
abbrev Frag := ℕ × ℕ
def home : Node := .inl ()
def store (z : Tag) : Node := .inr (.inl z)
def gate (z : Tag) : Node := .inr (.inr (.inl z))
def relay (a : Wire) : Node := .inr (.inr (.inr a))

def wires (v : RationalEntropyCode) :=
  cross (labels v.1.arity) (fun z =>
    cross (none :: (ports v.1.arity).map some) (fun _ => List.range (width v z)))
def nodes (v : RationalEntropyCode) :=
  plus [()] (plus (labels v.1.arity) (plus (ports v.1.arity) (wires v)))
def fragments (v : RationalEntropyCode) :=
  cross (subs v.1.arity) (fun a => List.range (width v (sourceTag a)))

def produce (z : Tag) := if z.1 = 0 then home else gate z
def start (a : Wire) : Node := Option.casesOn a.2.1 (produce a.1) (fun _ => store a.1)
def finish (a : Wire) : Node := Option.casesOn a.2.1 (store a.1) gate
def live (n : ℕ) (a : Wire) := ∀ t ∈ a.2.1.toList, a.1 ∈ needs n t
def link (v : RationalEntropyCode) (x y : Node) :=
  ∃ a ∈ wires v, live v.1.arity a ∧
    ((x = start a ∧ y = relay a) ∨ (x = relay a ∧ y = finish a))
def ask (n : ℕ) (x : Node) (i : Frag) :=
  x = store (sourceTag i.1) ∨ ∃ t ∈ sinks n, x = gate t ∧ targetKey n t = i.1

def depth (z : Tag) := if z.1 = 0 then 0 else if z.1 = 3 ∨ z.1 = 5 then 2 else 1
def stage (z : Tag) := if 6 ≤ z.1 then 3 else depth z
def phase : Node → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun z => 4 * depth z + 2)
  (Sum.elim (fun z => 4 * stage z)
    (fun a => 4 * depth a.1 + (if a.2.1.isSome then 3 else 1))))

variable {v : RationalEntropyCode}
abbrev w (v : RationalEntropyCode) := integerWeights (q v)
def wire (a : Col.Wire (w v)) : Wire := (label a.1,a.2.1.map port,a.2.2.val)
def node : Col.Node (w v) → Node :=
  Sum.map id (Sum.map label (Sum.map port wire))
def frag (a : Col.Fragment (w v)) : Frag := (partKey a.1,a.2.val)

lemma wire_enum (hv : promise v) : Enum (wire (v:=v)) (wires v) := by
  apply (enum_labels v.1.arity).sigma
    (Z := fun z => Option (Col.Port v.1.arity) × Fin (w v z))
    (m := fun z p => (p.1.map port,p.2.val))
    (t := fun z => cross (none :: (ports v.1.arity).map some) (fun _ => List.range (width v z)))
  intro z
  rw [width_eq hv]
  exact (enum_ports v.1.arity).option.prod (Enum.range _)

lemma node_enum (hv : promise v) : Enum (node (v:=v)) (nodes v) := by
  have hu : Enum (@id Unit) [()] := ⟨Function.injective_id,by simp⟩
  exact hu.sum ((enum_labels _).sum ((enum_ports _).sum (wire_enum hv)))

lemma frag_enum (hv : promise v) : Enum (frag (v:=v)) (fragments v) := by
  apply (enum_parts v.1.arity).sigma
    (Z := fun A => Fin (w v (src A)))
    (m := fun A k => k.val) (t := fun a => List.range (width v (sourceTag a)))
  intro A
  rw [← label_src,width_eq hv]
  exact Enum.range _

end C

open Lean in
run_cmd do
  for n in #[``C.Wire, ``C.Node, ``C.Frag, ``C.home, ``C.store, ``C.gate, ``C.relay, ``C.wires, ``C.nodes, ``C.fragments, ``C.produce, ``C.start, ``C.finish, ``C.live, ``C.link, ``C.ask, ``C.depth, ``C.stage, ``C.phase, ``C.w, ``C.wire, ``C.node, ``C.frag, ``C.wire_enum, ``C.node_enum, ``C.frag_enum] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
