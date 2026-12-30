import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Numbering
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
abbrev arc := Pipe.Link (G d) d.2.1 d.2.2
abbrev ask := Pipe.Request (G d) d.2.1 d.2.2
abbrev source := Pipe.root (G d) d.2.1 d.2.2
abbrev input := Pipe.entry (G d) d.2.1 d.2.2
abbrev center := Pipe.hub (G d) d.2.1 d.2.2
abbrev leaf := Pipe.branch (G d) d.2.1 d.2.2
abbrev endpt := Pipe.sink (G d) d.2.1 d.2.2

theorem link_forward {x y : V d} (h : arc d x y) :
    (tag d x,tag d y) ∈ links d := by
  simp only [links,List.mem_append,List.mem_map]
  cases h with
  | start l => exact .inl (.inl (.inl ⟨_,(lanes_enum d).at_mem l,rfl⟩))
  | collect l => exact .inl (.inl (.inr ⟨_,(lanes_enum d).at_mem l,rfl⟩))
  | emit z => exact .inl (.inr ⟨_,(outputs_enum d).at_mem z,rfl⟩)
  | deliver z => exact .inr ⟨_,(outputs_enum d).at_mem z,rfl⟩

theorem pull {x y a b : V d} (h : arc d a b)
    (he : (tag d a,tag d b) = (tag d x,tag d y)) : arc d x y := by
  have hi := (tags_enum d).inj
  rw [← hi (Prod.mk.inj he).1,← hi (Prod.mk.inj he).2]
  exact h

theorem link_back {x y : V d} (h : (tag d x,tag d y) ∈ links d) :
    arc d x y := by
  simp only [links,List.mem_append,List.mem_map] at h
  rcases h with ((⟨l,hl,e⟩|⟨l,hl,e⟩)|⟨z,hz,e⟩)|⟨z,hz,e⟩
  · obtain ⟨u,rfl⟩ := ((lanes_enum d).mem l).mp hl
    exact pull d (.start u) e
  · obtain ⟨u,rfl⟩ := ((lanes_enum d).mem l).mp hl
    exact pull d (.collect u) e
  · obtain ⟨u,rfl⟩ := ((outputs_enum d).mem z).mp hz
    exact pull d (.emit u) e
  obtain ⟨u,rfl⟩ := ((outputs_enum d).mem z).mp hz
  exact pull d (.deliver u) e

theorem ask_iff (x : V d) (i : Fin (N d)) :
    ask d x i ↔ (tag d x,i.val) ∈ requests d := by
  constructor
  · intro h
    cases h with
    | ask r => exact List.mem_map.mpr ⟨_,(receivers_enum d).at_mem r,rfl⟩
  intro h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  obtain ⟨u,rfl⟩ := ((receivers_enum d).mem r).mp hr
  have e : (tag d (endpt d u),u.2.val) = (tag d x,i.val) := he
  rw [← (tags_enum d).inj (Prod.mk.inj e).1,← Fin.ext (Prod.mk.inj e).2]
  exact .ask u

theorem phase_lt {x y : V d} (h : arc d x y) : phase (tag d x) < phase (tag d y) := by
  cases h <;> norm_num [tag,phase,Pipe.root,Pipe.entry,Pipe.hub,Pipe.branch,Pipe.sink]

abbrev network := Pipe.dag (G d) d.2.1 d.2.2

def iso : Iso (network d) (CertRec.net (graph d)) := by
  have hx := levels_enum (tags_enum d) phase (fun _ => phase_bound _)
  apply CertGadget.compile (home := fun _ : ℕ => origin)
    (r := fun x y => (x,y) ∈ links d) (req := fun x y => (x,y) ∈ requests d)
    (network d) (Pipe.number (G d) d.2.1 d.2.2) (Equiv.refl _)
    hx (Enum.range (N d)) (List.nodup_dedup _) List.nodup_range
  · exact List.length_pos_of_mem (hx.at_mem (source d))
  · intro x z
    rw [network,Pipe.adj]
    exact ⟨fun h => link_forward d h.2,fun h =>
      ⟨Pipe.forward _ _ _ (link_back d h),link_back d h⟩⟩
  · intro x z h
    exact earlier (hx.at_mem x) (hx.at_mem z) (phase_lt d (link_back d h))
  · intro i
    simp [network,Pipe.dag,Pipe.root,tag,origin]
  intro x i
  rw [network,Pipe.dem]
  exact ask_iff d x i

end Render

open Lean in
run_cmd do
  for n in #[``Render.link_forward, ``Render.pull, ``Render.link_back, ``Render.ask_iff, ``Render.phase_lt, ``Render.iso] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
