import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.RelayBundle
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

variable {T : Finset (Wire n)}

theorem forwardIn (x : Sig n) (l : Label n) (h : old l ∈ T) :
    Derive (expanded w) (saved w T) (unit w (inlet x l)) := by
  unfold inlet
  split
  · apply transfer
    intro y hy
    simp only [adj,mem_singleton] at hy
    subst y
    exact keep w h
  exact keep w h

theorem forwardOut (p : Sink n) (l : Label n) (h : old l ∈ T) :
    Derive (expanded w) (saved w T) (unit w (outlet p l)) := by
  unfold outlet
  split
  · apply transfer
    intro y hy
    simp only [adj,mem_singleton] at hy
    subst y
    exact keep w h
  exact keep w h

theorem observation (p : Sink n) (h : observed p ⊆ T) :
    Derive (expanded w) (saved w T) (bunch w (hear p)) := by
  apply combine
  intro y hy
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
  exact forwardOut w p l (h (mem_image_of_mem old hl))

theorem portCopy (A : Part n) (i : Fin (steps A)) (r : Port) (x : Wire n)
    (hr : portInputs A i r = {kept x}) (hx : x ∈ T) :
    Derive (expanded w) (saved w T) (unit w (extra A i r)) := by
  apply transfer
  intro y hy
  change y ∈ portInputs A i r at hy
  rw [hr,mem_singleton] at hy
  subst y
  exact keep w hx

theorem carryRead (A : Part n) (j : Fin (steps A+1)) (h : carry A j ⊆ T) :
    Derive (expanded w) (saved w T) (bunch w (feed A j)) := by
  cases j using Fin.cases with
  | zero => exact observation w (visit A 0) h
  | succ i =>
    apply combine
    intro y hy
    simp only [feed,Fin.cases_succ,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact portCopy w A i .outR (bottleneck A i) rfl (h (by simp [carry]))
    exact portCopy w A i .key (fresh A i) rfl (h (by simp [carry]))

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.forwardIn, ``Relay.forwardOut, ``Relay.observation, ``Relay.portCopy, ``Relay.carryRead] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
