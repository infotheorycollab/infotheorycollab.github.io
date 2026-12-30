import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.LinearXorTrace
import Mathlib.Order.Lattice.Nat

/-! Minimum XOR complexity of a direct sum of independent parity maps. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Independent finite fibers can run their own minimum circuits on disjoint wires. -/
theorem xorGateComplexity_fiber_le {B : Type*} [Fintype B] {I O : B → Type*}
    (f : ∀ b, (I b → ZMod 2) → O b → ZMod 2)
    (realizable : ∀ b, ∃ n, ∃ c : LinearXorCircuit (I b) (O b) n, ∀ x, c.evaluate x = f b x) :
    xorGateComplexity (fun (x : (Σ b, I b) → ZMod 2) (j : Σ b, O b) =>
      f j.1 (fun i => x ⟨j.1,i⟩) j.2) ≤ ∑ b, xorGateComplexity (f b) := by
  classical
  let cost (b : B) := xorGateComplexity (f b)
  have hMin (b : B) : ∃ c : LinearXorCircuit (I b) (O b) (cost b), ∀ x, c.evaluate x = f b x :=
    Nat.sInf_mem (s := {n | ∃ c : LinearXorCircuit (I b) (O b) n, ∀ x, c.evaluate x = f b x})
      (realizable b)
  choose circ hcirc using hMin
  let starts := inputSignals (Σ b, I b)
  have hzero : 0 ∈ starts := Set.mem_insert _ _
  have hinput (b : B) (i : I b) : (fun x : (Σ b, I b) → ZMod 2 => x ⟨b,i⟩) ∈ starts :=
    Set.mem_insert_of_mem _ ⟨⟨b,i⟩,rfl⟩
  have hRun (s : Finset B) :
      ∃ T, XorSignalSteps starts (∑ b ∈ s, cost b) T ∧
        ∀ b ∈ s, ∀ j : O b, (fun x => f b (fun i => x ⟨b,i⟩) j) ∈ T := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨starts, ?_, by simp⟩
      simpa only [Finset.sum_empty] using
        (XorSignalSteps.none : XorSignalSteps starts 0 starts)
    | @insert b s hb ih =>
      obtain ⟨T, hT, hPrev⟩ := ih
      obtain ⟨U, hU, hCurrent⟩ := (circ b).realize_as_signalSteps T
        (hT.available hzero) (fun i x => x ⟨b,i⟩) (fun i => hT.available (hinput b i))
      refine ⟨U, ?_, ?_⟩
      · simpa [Finset.sum_insert hb, add_comm] using hT.append hU
      · intro a ha j
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simpa only [hcirc] using hCurrent j
        · exact hU.available (hPrev a ha j)
  obtain ⟨T, hT, hEval⟩ := hRun (Finset.univ : Finset B)
  unfold xorGateComplexity
  apply Nat.sInf_le
  exact xorSignalSteps_realize hT _ (fun j => hEval j.1 (Finset.mem_univ _) j.2)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
