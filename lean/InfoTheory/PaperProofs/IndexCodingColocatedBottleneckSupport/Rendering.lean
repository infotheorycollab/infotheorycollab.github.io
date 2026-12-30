import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Pipe
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetPrimitive
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertGadget CertGadget.Enum CertIso
namespace Render

abbrev Digraph := ℕ × List (ℕ × ℕ)
abbrev Design := Digraph × ℕ × ℕ
abbrev Port := Option ℕ
abbrev WireId := Port × ℕ
abbrev Receiver := Bool × ℕ
abbrev Out := WireId × Receiver
abbrev Tag := Unit ⊕ WireId ⊕ Port ⊕ Out ⊕ Receiver

def count (g : Digraph) := g.1+1

def inst (g : Digraph) : IndexCodingInstance (count g) :=
  ⟨fun i j => i ≠ j ∧ (i.val,j.val) ∈ g.2,fun _ h => h.1 rfl⟩

def origin : Tag := .inl ()
def relay (l : WireId) : Tag := .inr (.inl l)
def middle (j : Port) : Tag := .inr (.inr (.inl j))
def fork (z : Out) : Tag := .inr (.inr (.inr (.inl z)))
def dest (r : Receiver) : Tag := .inr (.inr (.inr (.inr r)))

def phase : Tag → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1)
  (Sum.elim (fun _ => 2) (Sum.elim (fun _ => 3) (fun _ => 4))))

def indices (g : Digraph) := List.range (count g)
def ports (g : Digraph) := none :: (indices g).map some
def width (d : Design) (i : Port) := if i = none then d.2.1 else d.2.2
def lanes (d : Design) := cross (ports d.1) fun i => List.range (width d i)
def receivers (g : Digraph) := cross [false,true] (fun _ => indices g)

def hears (g : Digraph) (z : Out) : Prop :=
  let j := z.1.1
  let i := z.2.2
  (z.2.1 = false ∧ j = some i) ∨ (z.2.1 = true ∧
    (j = none ∨ (j ≠ some i ∧ (i,j.getD 0) ∈ g.2)))

def outputs (d : Design) :=
  (cross (lanes d) (fun _ => receivers d.1)).filter (fun z => decide (hears d.1 z))

def tags (d : Design) :=
  plus [()] (plus (lanes d) (plus (ports d.1) (plus (outputs d) (receivers d.1))))

def links (d : Design) :=
  (lanes d).map (fun l => (origin,relay l)) ++
  (lanes d).map (fun l => (relay l,middle l.1)) ++
  (outputs d).map (fun z => (middle z.1.1,fork z)) ++
  (outputs d).map (fun z => (fork z,dest z.2))

def requests (d : Design) := (receivers d.1).map fun r => (dest r,r.2)

def graph (d : Design) := render (levels (tags d) phase) (indices d.1)
  (fun _ => origin) (fun x y => (x,y) ∈ links d) (fun x y => (x,y) ∈ requests d)

end Render

open Lean in
run_cmd do
  for n in #[``Render.count, ``Render.inst, ``Render.phase, ``Render.width, ``Render.lanes, ``Render.receivers, ``Render.hears, ``Render.outputs, ``Render.tags, ``Render.links, ``Render.requests, ``Render.graph] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
