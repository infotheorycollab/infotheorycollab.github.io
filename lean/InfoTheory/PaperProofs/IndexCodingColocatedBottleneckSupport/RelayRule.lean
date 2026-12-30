import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Relay
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open Gadget Lifted
namespace Relay
variable {n : ℕ} [NeZero n]

theorem outlet_source (p : Sink n) :
    kept (old (src (target p))) ∉ hear p := by
  intro h
  obtain ⟨l,hl,e⟩ := mem_image.mp h
  unfold outlet at e
  split at e
  · cases e
  have he : l = src (target p) := Sum.inl.inj (Sum.inl.inj e)
  exact target_hidden p (he ▸ hl)

theorem feed_source (A : Part n) (j : Fin (steps A+1)) :
    kept (old (src A)) ∉ feed A j := by
  cases j using Fin.cases with
  | zero =>
    have h := outlet_source (visit A 0)
    rw [visit_target] at h
    exact h
  | succ i => simp [feed,kept,extra]

theorem signal_hidden (x : Sig n) :
    kept (old (sig x)) ∉ (inputs x).image (inlet x) := by
  intro h
  obtain ⟨l,hl,e⟩ := mem_image.mp h
  unfold inlet at e
  split at e
  · cases e
  have he : l = sig x := Sum.inl.inj (Sum.inl.inj e)
  exact input_hidden x (he ▸ hl)

theorem absent (A : Part n) (i : Fin (steps A)) (p : Sink n) (r : Port) :
    extra A i r ∉ hear p := by
  intro h
  obtain ⟨l,_,e⟩ := mem_image.mp h
  unfold outlet at e
  split at e <;> cases e

theorem port_hidden (A : Part n) (i : Fin (steps A)) (r : Port) :
    extra A i r ∉ portInputs A i r := by
  cases r with
  | prev =>
    suffices ∀ j, extra A i .prev ∉ feed A j from this _
    intro j
    cases j using Fin.cases with
    | zero => exact absent _ _ _ _
    | succ j => simp [feed,extra]
  | nextInput => exact absent _ _ _ _
  | _ => simp [portInputs,extra,kept]

def rules (n : ℕ) [NeZero n] : Fragment.Rules (Edge n) where
  see := adj
  loop := by
    rintro (((A|x)|(⟨A,i⟩|⟨A,i⟩))|(p|(p|⟨⟨A,i⟩,r⟩)))
    · exact feed_source A _
    · exact signal_hidden x
    · simp [adj,extra]
    · simp [adj,extra]
    · simp [adj,kept]
    · simp [adj,kept]
    exact port_hidden A i r

end Relay

open Lean in
run_cmd do
  for n in #[``Relay.outlet_source, ``Relay.feed_source, ``Relay.signal_hidden, ``Relay.absent, ``Relay.port_hidden, ``Relay.rules] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
