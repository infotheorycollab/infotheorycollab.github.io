import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Wiring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Lifted
namespace Relay
variable {n : ℕ} [NeZero n]

/-- Exact relay labels for the edges absent from the compressed graph.
Each incidence has its own copy, except a direct edge e or prime. -/
def relayed : Label n → Prop
  | .inr (.e _) | .inr (.prime _) => False
  | _ => True

def indirect : Sig n → Prop
  | .w _ | .helper _ => True
  | _ => False

abbrev Inlet (n : ℕ) [NeZero n] :=
  {p : Sig n × Label n // indirect p.1 ∧ p.2 ∈ inputs p.1}
abbrev Outlet (n : ℕ) [NeZero n] :=
  {p : Sink n × Label n // relayed p.2 ∧ p.2 ∈ side p.1}

inductive Port where
  | prev | localR | outL | nextInput | outR | key
  deriving DecidableEq

instance : Fintype Port := ⟨{.prev, .localR, .outL, .nextInput, .outR, .key}, by
  intro i
  cases i <;> simp⟩

abbrev Edge (n : ℕ) [NeZero n] := Wire n ⊕ Inlet n ⊕ Outlet n ⊕ (Stage n × Port)

def kept (i : Wire n) : Edge n := .inl i
def extra (A : Part n) (i : Fin (steps A)) (p : Port) : Edge n :=
  .inr (.inr (.inr (⟨A,i⟩,p)))

def length (w : Label n → ℕ) : Edge n → ℕ
  | .inl i => width w i
  | .inr (.inl p) => w p.val.2
  | .inr (.inr (.inl p)) => w p.val.2
  | .inr (.inr (.inr (j,_))) => w (src j.1)

def inlet (x : Sig n) (l : Label n) : Edge n :=
  if h : indirect x ∧ l ∈ inputs x then .inr (.inl ⟨(x,l),h⟩) else kept (old l)

def outlet (p : Sink n) (l : Label n) : Edge n :=
  if h : relayed l ∧ l ∈ side p then .inr (.inr (.inl ⟨(p,l),h⟩)) else kept (old l)

def hear (p : Sink n) := (side p).image (outlet p)

def feed (A : Part n) : Fin (steps A + 1) → Finset (Edge n) :=
  Fin.cases (hear (visit A 0)) (fun i => {extra A i .outR,extra A i .key})

def portInputs (A : Part n) (i : Fin (steps A)) : Port → Finset (Edge n)
  | .prev => feed A i.castSucc
  | .nextInput => hear (visit A i.succ)
  | .localR | .key => {kept (fresh A i)}
  | .outL | .outR => {kept (bottleneck A i)}

def adj : Edge n → Finset (Edge n)
  | .inl (.inl (.inl A)) => feed A (Fin.last _)
  | .inl (.inl (.inr x)) => (inputs x).image (inlet x)
  | .inl (.inr (.inl ⟨A,i⟩)) => {extra A i .outL,extra A i .nextInput}
  | .inl (.inr (.inr ⟨A,i⟩)) => {extra A i .localR,extra A i .prev}
  | .inr (.inl p) => {kept (old p.val.2)}
  | .inr (.inr (.inl p)) => {kept (old p.val.2)}
  | .inr (.inr (.inr (⟨A,i⟩,r))) => portInputs A i r

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.relayed, ``Relay.indirect, ``Relay.length, ``Relay.inlet, ``Relay.outlet, ``Relay.hear, ``Relay.feed, ``Relay.portInputs, ``Relay.adj] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
