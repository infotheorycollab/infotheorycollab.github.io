import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetIndexRequest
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

namespace I
open Enum

abbrev Wire := Tag × Option Request × ℕ
abbrev Node := Tag ⊕ Wire ⊕ Unit ⊕ ℕ ⊕ Request
abbrev Frag := Tag × ℕ
def origin (z : Tag) : Node := .inl z
def relay (a : Wire) : Node := .inr (.inl a)
def hub : Node := .inr (.inr (.inl ()))
def bus (i : ℕ) : Node := .inr (.inr (.inr (.inl i)))
def dest (d : Request) : Node := .inr (.inr (.inr (.inr d)))

def wires (v : RationalEntropyCode) :=
  cross (labels v.1.arity) (fun z =>
    cross (none :: (requests v.1.arity).map some) (fun _ => List.range (width v z)))
def buses (v : RationalEntropyCode) := ((signals v.1.arity).dedup.map (width v)).sum
def nodes (v : RationalEntropyCode) :=
  plus (labels v.1.arity) (plus (wires v)
    (plus [()] (plus (List.range (buses v)) (requests v.1.arity))))
def fragments (v : RationalEntropyCode) :=
  cross (labels v.1.arity) (fun z => List.range (width v z))
def phase : Node → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1)
  (Sum.elim (fun _ => 2) (Sum.elim (fun _ => 3) (fun _ => 4))))
def finish (a : Wire) : Node := Option.casesOn a.2.1 hub dest
def live (a : Wire) := ∀ p ∈ a.2.1.toList, a.1 ∈ p.2
def link (v : RationalEntropyCode) (x y : Node) :=
  (∃ a ∈ wires v, live a ∧
    ((x = origin a.1 ∧ y = relay a) ∨ (x = relay a ∧ y = finish a))) ∨
  ∃ j < buses v, (x = hub ∧ y = bus j) ∨
    (x = bus j ∧ ∃ p ∈ requests v.1.arity, y = dest p)
def ask (n : ℕ) (x : Node) (i : Frag) :=
  ∃ p ∈ requests n, x = dest p ∧ i.1 = p.1

variable {v : RationalEntropyCode}
abbrev model (hv : promise v) := ic (integerWeights (q v)) (integer_pos _ hv.2)
def req (hv : promise v) (d : (model hv).demands) := represent v.1.arity d.val
def wire (hv : promise v) (a : (model hv).Relay 1) : Wire :=
  (key a.1,a.2.1.map (req hv),a.2.2.val)
def node (hv : promise v) : (model hv).Node 1 → Node :=
  Sum.map key (Sum.map (wire hv) (Sum.map id (Sum.map Fin.val (req hv))))
def frag (hv : promise v) (a : (model hv).Fragment) : Frag := (key a.1,a.2.val)

lemma req_enum (hv : promise v) : Enum (req hv) (requests v.1.arity) :=
  enum_req _ (integer_pos _ hv.2)

lemma width_key (hv : promise v) (i : Index v.1.arity) :
    width v (key i) = (model hv).w i := width_eq hv _

lemma buses_eq (hv : promise v) : buses v = (model hv).bc := by
  have e : (signals v.1.arity).dedup.toFinset = univ.image (@signal v.1.arity) := by
    ext a
    simp [(enum_signals v.1.arity).mem]
  rw [buses,← List.sum_toFinset _ (List.nodup_dedup _),e,
    sum_image (enum_signals v.1.arity).inj.injOn]
  change _ = ∑ x, integerWeights (q v) (sig x)
  exact sum_congr rfl fun x _ => width_eq hv (sig x)

set_option maxHeartbeats 600000 in
lemma wire_enum (hv : promise v) : Enum (wire hv) (wires v) := by
  apply (key_enum v.1.arity).sigma
    (Z := fun i => Option ↥(model hv).demands × Fin ((model hv).w i * 1))
    (m := fun i p => (p.1.map (req hv),p.2.val))
    (t := fun z => cross (none :: (requests v.1.arity).map some) (fun _ => List.range (width v z)))
  intro i
  have he : width v (key i) = (model hv).w i * 1 := by rw [width_key hv,Nat.mul_one]
  rw [he]
  exact (req_enum hv).option.prod (Enum.range _)

lemma node_enum (hv : promise v) : Enum (node hv) (nodes v) := by
  have hu : Enum (@id Unit) [()] := ⟨Function.injective_id,by simp⟩
  unfold nodes
  rw [buses_eq hv]
  exact (key_enum _).sum ((wire_enum hv).sum (hu.sum ((Enum.range _).sum (req_enum hv))))

lemma frag_enum (hv : promise v) : Enum (frag hv) (fragments v) := by
  apply (key_enum v.1.arity).sigma (Z := fun i => Fin ((model hv).w i))
    (m := fun i k => k.val) (t := fun z => List.range (width v z))
  intro i
  rw [width_key hv]
  exact Enum.range _

end I

open Lean in
run_cmd do
  for n in #[``I.Wire, ``I.Node, ``I.Frag, ``I.origin, ``I.relay, ``I.hub, ``I.bus, ``I.dest, ``I.wires, ``I.buses, ``I.nodes, ``I.fragments, ``I.phase, ``I.finish, ``I.live, ``I.link, ``I.ask, ``I.model, ``I.req, ``I.wire, ``I.node, ``I.frag, ``I.req_enum, ``I.width_key, ``I.buses_eq, ``I.wire_enum, ``I.node_enum, ``I.frag_enum] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertGadget
end
