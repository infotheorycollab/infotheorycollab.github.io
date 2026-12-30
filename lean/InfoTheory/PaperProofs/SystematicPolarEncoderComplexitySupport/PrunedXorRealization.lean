import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorConstruction
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PrunedCircuit
import Mathlib.Order.Lattice.Nat

/-! The pruned butterfly is an ordinary fan-in-two XOR circuit with its stated gate count. -/

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private def headSignalMix {I : Type*} {m : ℕ} (f : Bool × Word m → (I → ZMod 2) → ZMod 2)
    (w : Bool × Word m) (x : I → ZMod 2) : ZMod 2 := headMix (fun i => f i x) w

private theorem headSignalMix_trace {I : Type*} {m : ℕ} (S : Set ((I → ZMod 2) → ZMod 2))
    (f : Bool × Word m → (I → ZMod 2) → ZMod 2) (hf : ∀ w, f w ∈ S) :
    ∃ T, XorSignalSteps S (headGateCount m) T ∧ ∀ w, headSignalMix f w ∈ T := by
  classical
  obtain ⟨T, hT, hsum⟩ := xorSignal_batch S (Finset.univ : Finset (Word m))
    (fun w => f (false,w)) (fun w => f (true,w)) (fun w _ => hf _) (fun w _ => hf _)
  refine ⟨T, by simpa [headGateCount] using hT, ?_⟩
  rintro ⟨b,w⟩
  cases b
  · exact hsum w (Finset.mem_univ _)
  · exact hT.available (hf (true,w))

private theorem pruned_signal_trace {I : Type*} {m : ℕ} (c : PrunedCircuit m)
    (S : Set ((I → ZMod 2) → ZMod 2)) (hzero : 0 ∈ S)
    (f : Word m → (I → ZMod 2) → ZMod 2) (hf : ∀ w, f w ∈ S) :
    ∃ T, XorSignalSteps S c.gates T ∧ ∀ w, (fun x => c.eval (fun v => f v x) w) ∈ T := by
  induction c generalizing S with
  | zero =>
    exact ⟨S, .none, fun _ => hzero⟩
  | wires =>
    exact ⟨S, .none, hf⟩
  | @mixed m l r ihL ihR =>
    let head := headSignalMix (fun w => f (headWords m w))
    obtain ⟨S₁, hi, hhead⟩ := headSignalMix_trace S _ (fun w => hf (headWords m w))
    obtain ⟨S₂, hl, hlout⟩ := ihL S₁ (hi.available hzero) (fun w => head (false,w)) (fun w => hhead _)
    obtain ⟨S₃, hr, hrout⟩ := ihR S₂ (hl.available (hi.available hzero))
      (fun w => head (true,w)) (fun w => hl.available (hhead _))
    let children (w : Bool × Word m) (x : I → ZMod 2) :=
      if w.1 then r.eval (fun v => head (true,v) x) w.2
      else l.eval (fun v => head (false,v) x) w.2
    have hchildren (w : Bool × Word m) : children w ∈ S₃ := by
      rcases w with ⟨b,w⟩
      cases b
      · exact hr.available (hlout w)
      · exact hrout w
    obtain ⟨T, ho, hout⟩ := headSignalMix_trace S₃ children hchildren
    refine ⟨T, ?_, ?_⟩
    · simpa only [PrunedCircuit.gates, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ((hi.append hl).append hr).append ho
    · intro w
      exact hout ((headWords m).symm w)

/-- Reading and discarding any subset of wires is free. The implemented
parity map therefore uses at most the counted gates of the pruned encoder. -/
theorem xorGateComplexity_pruned_eval_le {I O : Type*} {m : ℕ} (c : PrunedCircuit m)
    (f : Word m → (I → ZMod 2) → ZMod 2) (hf : ∀ w, f w ∈ inputSignals I) (out : O → Word m) :
    xorGateComplexity (fun x j => c.eval (fun w => f w x) (out j)) ≤ c.gates := by
  have hzero : 0 ∈ inputSignals I := Set.mem_insert _ _
  obtain ⟨T, hT, hout⟩ := pruned_signal_trace c (inputSignals I) hzero f hf
  apply Nat.sInf_le
  exact xorSignalSteps_realize hT _ (fun j => hout (out j))

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
