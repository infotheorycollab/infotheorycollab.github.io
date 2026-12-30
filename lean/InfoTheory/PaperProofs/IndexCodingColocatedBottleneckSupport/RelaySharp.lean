import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelaySources
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.ChainSharp
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Lifted
namespace Relay
variable {n : ℕ} [NeZero n]

open Chain Fragment
variable (w : Label n → ℕ)

open InfoTheory.Known.Certificates.IndexCodingSingleLetter

theorem cut (A : Part n) :
    liftSet w (sources w) = liftSet w (originals w) ∪
      (univ.biUnion (key w A) ∪ liftSet w (rest w A)) ∧
    (sources w).card = (liftSet w (originals w)).card +
      (∑ j, (key w A j).card) + (liftSet w (rest w A)).card := by
  obtain ⟨he,hs⟩ := Lifted.split w A
  constructor
  · rw [he,← stageImage]; simp only [liftSet,image_union]

  rw [hs]; unfold liftSet; rw [card_image_of_injective _ (point_inj w),
    card_image_of_injective _ (point_inj w)]
  simp only [key,unit,R,block,one_size,length,kept]

theorem sharp_converse {t : ℕ} (I : Finset (TupleOf (count w) t)) [Nonempty I]
    (hs : Stable (expanded w) I) (ht : 0 < t) (D : ℕ)
    (ε : ℝ) (hi : log2 I.card = (t:ℝ)*(((sources w).card:ℝ)-ε)) (p : Sink n) :
    let H := normalized I D
    (∑ i, (((group w i).card:ℝ)/D - H (group w i))) +
      ((∑ i, H (group w i)) - H (univ.biUnion (group w))) = ε/D ∧
    H (received w p ∪ original w (target p)) - H (received w p) ≤ ε/D := by
  obtain ⟨us,hc,hm⟩ := stages_for w (target p)
  obtain ⟨he,hb⟩ := cut w (target p)
  have hI := hi
  rw [hb,Nat.cast_add,Nat.cast_add] at hI
  have hr := Chain.sharp I hs ht D hc (liftSet w (originals w))
    (liftSet w (rest w (target p))) (by
      intro U hU
      refine .pair ?_ ?_
      · rcases List.mem_cons.mp hU with rfl|h
        · exact know_input w _
        obtain ⟨j,rfl⟩ := (hm _).mp h
        exact know_input w _
      rw [show original w (target p) = liftSet w (S w (target p)) from (liftBlock w _).symm]
      exact .subset (image_mono (point w) (know w _)))
    (he ▸ everything w) (group w) univ ((groupSize w).trans hb)
    ((groupJoint w).trans he) ε hI
  refine ⟨hr.1,hr.2 _ ?_⟩
  obtain ⟨i,h⟩ := covers p
  cases i using Fin.cases with
  | zero => exact List.mem_cons.mpr (.inl (congrArg (received w) h.symm))
  | succ i => exact List.mem_cons_of_mem _ ((hm _).mpr ⟨i,congrArg (received w) h⟩)

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.cut, ``Relay.sharp_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
