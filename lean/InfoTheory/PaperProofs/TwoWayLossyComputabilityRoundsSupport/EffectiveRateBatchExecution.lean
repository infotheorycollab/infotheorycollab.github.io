import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateRequestList
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBatchExecution

/-! # Timed machine execution of the exact ordered Bernstein LP requests -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Turing
open scoped BigOperators
namespace RationalTwoWayInput

theorem solverRequests_feasible (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hk : 0 < I.k) (hl : 0 < I.l) (hdim : 1 ≤ (I.k - 1) + (I.l - 1))
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    ∀ P ∈ I.solverRequests, (∃ x, P.feasible x) ∧ P.objectiveBoundedBelow := by
  intro P hP
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hP
  obtain ⟨hF, hB, _⟩ := I.programAt_correct solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1
    g (solverRequestPoints_mem.mp hg)
  exact ⟨hF, hB⟩

def solverCalls (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (h : ∀ P ∈ I.solverRequests, (∃ x, P.feasible x) ∧ P.objectiveBoundedBelow) :
    List (LPBatchMachine.Call solver.machine) :=
  I.solverRequests.attach.map fun ⟨P, hP⟩ => solver.batchCall P (h P hP).1 (h P hP).2

theorem solverCalls_requests (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (h : ∀ P ∈ I.solverRequests, (∃ x, P.feasible x) ∧ P.objectiveBoundedBelow) :
    (I.solverCalls solver h).map LPBatchMachine.Call.request = I.solverRequests.map EncodedRationalLP.encode := by
  rw [solverCalls, List.map_map]
  exact List.attach_map_val (l := I.solverRequests) (f := EncodedRationalLP.encode)

theorem solverCalls_replies (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (h : ∀ P ∈ I.solverRequests, (∃ x, P.feasible x) ∧ P.objectiveBoundedBelow) :
    (I.solverCalls solver h).map LPBatchMachine.Call.reply =
      I.solverRequests.map (fun P => encodeRational (solver.solve P)) := by
  rw [solverCalls, List.map_map]
  exact List.attach_map_val (l := I.solverRequests) (f := fun P => encodeRational (solver.solve P))

/-- The dispatcher produces the exact ordered rational replies within a polynomial
number of label steps, including reading and writing all message frames. -/
theorem GridMeshBound.framed_dispatch_steps {I : RationalTwoWayInput} {S : ℕ}
    (h : I.GridMeshBound S) (solver : KhachiyanBinarySolver)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hk : 0 < I.k) (hl : 0 < I.l) (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance)
    (hRequests : ∀ P ∈ I.solverRequests, (∃ x, P.feasible x) ∧ P.objectiveBoundedBelow) :
    let T := I.gridSolverStepCap solver S
    let L := I.gridInputTapeCap S
    let R := I.gridReplyHeightCap solver S
    ∃ t ≤ 2 + (S ^ 2 + 1) * (2 * L + T + 2 * R + 4),
      Nonempty (TM2OutputsInTime (LPBatchMachine.machine solver.machine)
        (frameLPBitLists (I.solverRequests.map EncodedRationalLP.encode))
        (some (frameLPBitLists (I.solverRequests.map (fun P => encodeRational (solver.solve P))))) t) := by
  let calls := I.solverCalls solver hRequests
  have hCalls : ∀ c ∈ calls, c.request.length ≤ I.gridInputTapeCap S ∧ c.fuel ≤ I.gridSolverStepCap solver S := by
    intro c hc
    obtain ⟨⟨P, hP⟩, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hP
    have hg := solverRequestPoints_mem.mp hg
    exact ⟨h.input_tape_length hγ hg, h.solver_step_bound solver hγ hg⟩
  have hLength : calls.length ≤ S ^ 2 + 1 := by
    simp only [calls, solverCalls, List.length_map, List.length_attach]
    exact (h.request_list_size hk hl hD hγ).1
  have hCost := (LPBatchMachine.callListTime_le calls hCalls).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLength) 2)
  have hRun := LPBatchMachine.outputsInTime solver.machine calls
  refine ⟨LPBatchMachine.callListTime calls, hCost, ⟨?_⟩⟩
  simpa only [calls, I.solverCalls_requests, I.solverCalls_replies] using hRun

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
