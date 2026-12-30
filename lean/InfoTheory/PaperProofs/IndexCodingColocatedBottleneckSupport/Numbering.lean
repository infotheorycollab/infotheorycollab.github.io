import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Rendering
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.Problems.NetworkCodingCapacityDecidability
open CertGadget CertGadget.Enum CertIso
namespace Render

variable (d : Design)
abbrev G := inst d.1
abbrev N := count d.1
abbrev L := Pipe.Lane (N d) d.2.1 d.2.2
abbrev O := Pipe.Output (G d) d.2.1 d.2.2
abbrev V := Pipe.Node (G d) d.2.1 d.2.2
abbrev T := Pipe.Terminal (N d)

def port : Pipe.Hub (N d) → Port := Option.map Fin.val
def lane (l : L d) : WireId := (port d l.1,l.2.val)
def recvr : T d → Receiver := Prod.map id Fin.val
def output (z : O d) : Out := (lane d z.val.1,recvr d z.val.2)
def tag : V d → Tag := Sum.map id (Sum.map (lane d)
  (Sum.map (port d) (Sum.map (output d) (recvr d))))

theorem receivers_enum : Enum (recvr d) (receivers d.1) := by
  have he : Enum (id : Bool → Bool) [false,true] :=
    ⟨Function.injective_id,fun b => by cases b <;> simp⟩
  exact he.prod (Enum.range _)

theorem lanes_enum : Enum (lane d) (lanes d) := by
  apply ((Enum.range (N d)).option).sigma (Z := fun i => Fin (Pipe.width d.2.1 d.2.2 i))
    (m := fun _ => Fin.val) (t := fun i => List.range (width d i))
  rintro (_|i)
  · exact Enum.range d.2.1
  exact Enum.range d.2.2

theorem hears_iff (l : L d) (r : T d) :
    hears d.1 (lane d l,recvr d r) ↔ Pipe.listens (G d) r l.1 := by
  rcases r with ⟨(_|_),i⟩ <;> rcases l with ⟨(_|j),k⟩ <;>
    simp [hears,lane,recvr,port,Pipe.listens,G,inst,Fin.val_inj,ne_comm]

theorem outputs_enum : Enum (output d) (outputs d) :=
  ((lanes_enum d).prod (receivers_enum d)).cut
    (p := fun z => Pipe.listens (G d) z.2 z.1.1) (hears d.1) (fun z => hears_iff d z.1 z.2)

theorem tags_enum : Enum (tag d) (tags d) := by
  have hu : Enum (id : Unit → Unit) [()] :=
    ⟨Function.injective_id,fun x => by cases x; simp⟩
  exact hu.sum ((lanes_enum d).sum ((Enum.range _).option.sum
    ((outputs_enum d).sum (receivers_enum d))))

theorem phase_bound (x : Tag) : phase x < 16 := by
  rcases x with _|_|_|_|_ <;> norm_num [phase]

end Render

open Lean in
run_cmd do
  for n in #[``Render.port, ``Render.lane, ``Render.recvr, ``Render.output, ``Render.tag, ``Render.receivers_enum, ``Render.lanes_enum, ``Render.hears_iff, ``Render.outputs_enum, ``Render.tags_enum, ``Render.phase_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
