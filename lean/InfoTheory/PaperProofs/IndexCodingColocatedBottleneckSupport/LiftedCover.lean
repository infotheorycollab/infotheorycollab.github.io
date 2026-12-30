import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedJoint
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget
namespace Lifted
variable {n : ℕ} [NeZero n]

open Fragment Chain
variable (w : Label n → ℕ)


def rest (A : Part n) := sources w \ (originals w ∪ univ.biUnion (R w A))

theorem split (A : Part n) :
    sources w = originals w ∪ (univ.biUnion (R w A) ∪ rest w A) ∧
    (sources w).card = (originals w).card + (∑ j, (R w A j).card) + (rest w A).card := by
  have hsub : originals w ∪ univ.biUnion (R w A) ⊆ sources w :=
    union_subset subset_union_left (stage_sources w A)
  have hs : rest w A ∪ (originals w ∪ univ.biUnion (R w A)) = sources w :=
    sdiff_union_of_subset hsub
  constructor
  · rw [← union_assoc,union_comm,hs]
  rw [← card_biUnion (stage_disjoint w A),← card_union_of_disjoint (independent_sources w A),
    add_comm]
  exact (card_sdiff_add_card_eq_card hsub).symm

theorem sink_chain (p : Sink n) :
    ∃ P us, Network (graph w) (S w (target p)) P us
      (univ.biUnion (R w (target p))) (∑ j, (R w (target p) j).card) ∧
      heard w p ∈ P::us ∧
      ∀ U ∈ P::us, Derive (graph w) (originals w) (U ∪ S w (target p)) := by
  obtain ⟨us,hc,hm⟩ := paths w (target p)
  refine ⟨_,us,hc,?_,?_⟩
  · obtain ⟨i,hi⟩ := covers p
    cases i using Fin.cases with
    | zero => exact List.mem_cons.mpr (.inl (congrArg (heard w) hi.symm))
    | succ i => exact List.mem_cons_of_mem _ ((hm _).mpr ⟨i,congrArg (heard w) hi⟩)
  intro U hU
  refine .pair ?_ (.subset (know w _))
  rcases List.mem_cons.mp hU with rfl|h
  · exact know_sink w _
  obtain ⟨i,rfl⟩ := (hm _).mp h
  exact know_sink w _

end Lifted

open Lean in
run_cmd do
  for n in #[``Lifted.rest, ``Lifted.split, ``Lifted.sink_chain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
