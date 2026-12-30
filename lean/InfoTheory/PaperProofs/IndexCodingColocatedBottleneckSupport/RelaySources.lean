import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelayStages
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedCount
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

def group : Part n ⊕ Stage n → Block (count w)
  | .inl A => original w A
  | .inr ⟨A,i⟩ => key w A i

theorem groupSize : ∑ i, (group w i).card = (sources w).card := by
  rw [Fintype.sum_sum_type,sourceSize]
  unfold Stage
  rw [Fintype.sum_sigma]
  simp [group,original,key,unit,one_size,length,kept,old,width,fresh]

theorem stageImage (A : Part n) :
    liftSet w (univ.biUnion (R w A)) = univ.biUnion (key w A) := by
  rw [liftSet,biUnion_image]
  congr 1
  exact funext fun i => liftBlock w (fresh A i)

set_option maxHeartbeats 600000 in
theorem groupJoint :
    univ.biUnion (group w) = liftSet w (sources w) := by
  have ho : liftSet w (originals w) = univ.biUnion (original w) := by
    rw [liftSet,originals,biUnion_image]
    exact congrArg (fun f : Part n → Block (count w) => univ.biUnion f)
      (funext fun A => liftBlock w (old (src A)))
  have ha : liftSet w (auxiliary w) = univ.biUnion (fun A => univ.biUnion (key w A)) := by
    rw [liftSet,auxiliary,biUnion_image]
    exact congrArg (fun f : Part n → Block (count w) => univ.biUnion f) (funext (stageImage w))
  rw [show liftSet w (sources w) = liftSet w (originals w) ∪ liftSet w (auxiliary w) from
    image_union (originals w) (auxiliary w),ho,ha]
  ext x
  simp only [mem_biUnion,mem_univ,true_and,mem_union]
  constructor
  · rintro ⟨A|⟨A,i⟩,h⟩
    · exact .inl ⟨A,h⟩
    exact .inr ⟨A,i,h⟩
  rintro (⟨A,h⟩|⟨A,i,h⟩)
  · exact ⟨.inl A,h⟩
  exact ⟨.inr ⟨A,i⟩,h⟩

theorem everything : Derive (expanded w) (liftSet w (sources w)) univ := by
  refine .trans (liftRule w (Lifted.joint w)) ?_
  have he : bundle w univ = univ := by ext; simp [bundle]
  have he' : bunch w univ = univ := by ext; simp [bunch]
  rw [liftSet,← he,pointImage,← he']
  exact combine w fun i _ => all w i

theorem know_input (p : Sink n) :
    Derive (expanded w) (liftSet w (originals w)) (received w p) := by
  refine .trans (liftRule w (know_sink w p)) ?_
  rw [liftSet,heard,pointImage]
  exact observation w p (Subset.refl _)

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.groupSize, ``Relay.stageImage, ``Relay.groupJoint, ``Relay.everything, ``Relay.know_input] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
