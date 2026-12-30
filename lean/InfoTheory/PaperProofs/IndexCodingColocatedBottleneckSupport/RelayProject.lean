import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelayRead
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

set_option maxHeartbeats 600000 in
theorem transmit (x : Wire n) :
    Derive (expanded w) (saved w (see x)) (unit w (kept x)) := by
  rcases x with ((A|x)|(⟨A,i⟩|⟨A,i⟩))
  · exact .trans (carryRead w A (Fin.last _) (Subset.refl _)) (rule w (kept (.inl (.inl A))))
  · apply transfer
    intro y hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp (show y ∈ (inputs x).image (inlet x) from hy)
    exact forwardIn w x l (mem_image_of_mem old hl)
  · apply transfer
    intro y hy
    simp only [kept,adj,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact portCopy w A i .outL (bottleneck A i) rfl (mem_insert_self _ _)
    exact .trans (observation w (visit A i.succ) (subset_insert _ _)) (rule w (extra A i .nextInput))
  apply transfer
  intro y hy
  simp only [kept,adj,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl
  · exact portCopy w A i .localR (fresh A i) rfl (mem_insert_self _ _)
  exact .trans (carryRead w A i.castSucc (subset_insert _ _)) (rule w (extra A i .prev))

theorem all (x : Edge n) :
    Derive (expanded w) (saved w univ) (unit w x) := by
  rcases x with i|(p|(p|⟨⟨A,i⟩,r⟩))
  · exact keep w (mem_univ _)
  · apply transfer
    intro y hy
    simp only [adj,mem_singleton] at hy
    subst y
    exact keep w (mem_univ _)
  · apply transfer
    intro y hy
    simp only [adj,mem_singleton] at hy
    subst y
    exact keep w (mem_univ _)
  change Derive _ _ (unit w (extra A i r))
  cases r with
  | prev => exact .trans (carryRead w A i.castSucc (subset_univ _)) (rule w (extra A i .prev))
  | nextInput => exact .trans (observation w (visit A i.succ) (subset_univ _)) (rule w (extra A i .nextInput))
  | localR | key => exact portCopy w A i _ (fresh A i) rfl (mem_univ _)
  | outL | outR => exact portCopy w A i _ (bottleneck A i) rfl (mem_univ _)

theorem no_gain (t : ℕ) : alpha (expanded w) t ≤ alpha (Lifted.graph w) t := by
  apply Chain.project_stable (point w)
  · have he : bundle w univ = univ := by ext; simp [bundle]
    have he' : bunch w univ = univ := by ext; simp [bunch]
    rw [← he,pointImage,← he']
    exact combine w fun i _ => all w i
  intro x
  have he : univ.filter ((Lifted.graph w).sideInfo x) =
      bundle w (see (owner (width w) x)) := by
    ext i
    rw [mem_filter,mem_many]
    exact and_iff_right (mem_univ i)
  rw [he,pointImage]
  refine .trans (transmit w _) (.subset (singleton_subset_iff.mpr ?_))
  simp [unit,point,owner]

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.transmit, ``Relay.all, ``Relay.no_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
