import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateFramedPipeline
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateOutputEncoding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReplyDecodeWork

/-! # The exact ordered reply fold and its output, arithmetic and operand bounds -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
open InfoTheory
open scoped BigOperators
namespace RationalTwoWayInput

private theorem dualPostprocess_congr (I : RationalTwoWayInput) {f g : ℚ × ℚ → ℚ}
    (h : ∀ x ∈ I.penaltyGrid, f x = g x) :
    rationalDualPostprocess (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
        I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget f =
      rationalDualPostprocess (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
        I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget g := by
  have hzero : (0, 0) ∈ I.penaltyGrid :=
    solverRequestPoints_mem.mp (by simp [solverRequestPoints])
  have hlist :
      rationalDualReplyList I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget f =
        rationalDualReplyList I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget g := by
    unfold rationalDualReplyList
    apply List.map_congr_left
    intro x hx
    have hx' : x ∈ I.solverRequestPoints := List.mem_cons_of_mem (0, 0) hx
    rw [h x (solverRequestPoints_mem.mp hx')]
  unfold rationalDualPostprocess
  rw [h _ hzero, hlist]

/-- The complete ordered reply tape gives precisely the arithmetic trace of the
executable estimator, including the separate seed and all later grid candidates. -/
theorem foldFramedMachineReplies_exact (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hk : 0 < I.k) (hl : 0 < I.l) (hdim : 1 ≤ (I.k - 1) + (I.l - 1))
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    let tape := frameLPBitLists (I.solverRequests.map (fun P => encodeRational (solver.solve P)))
    let optimum := fun x => (solver.execute (I.programAt x)).getD 0
    I.foldFramedReplies tape =
      some (rationalDualPostprocess (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
        I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget optimum) := by
  have heq : ∀ x ∈ I.penaltyGrid, solver.solve (I.programAt x) =
      (solver.execute (I.programAt x)).getD 0 := by
    intro x hx
    obtain ⟨hF, hB, _⟩ := I.programAt_correct solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1 x hx
    simp [solver.execute_eq _ hF hB]
  have h0 := I.foldFramedReplies_exact (fun g => solver.solve (I.programAt g))
  simp only [solverRequests, List.map_map, Function.comp_def]
  exact h0.trans (congrArg some (I.dualPostprocess_congr heq))

theorem GridMeshBound.framed_fold_budget {I : RationalTwoWayInput} {S : ℕ} (h : I.GridMeshBound S)
    (solver : KhachiyanBinarySolver) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hk : 0 < I.k) (hl : 0 < I.l) (hdim : 1 ≤ (I.k - 1) + (I.l - 1))
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    let tape := frameLPBitLists (I.solverRequests.map (fun P => encodeRational (solver.solve P)))
    let B := I.gridFoldOperandHeight solver S
    ∃ out : RationalPostResult, I.foldFramedReplies tape = some out ∧
      out.value = I.solveByMachine solver ∧
      reduceRateReplyTape I.binaryEncoding tape = some (encodeRational out.value) ∧
      (encodeRational out.value).length ≤ 4 * (7 * B + 3) + 7 ∧
      (∀ s ∈ out.steps, s.heightBound (7 * B + 3)) ∧
      (∀ s ∈ out.steps, (encodeRational s.lhs).length ≤ 4 * (7 * B + 3) + 7 ∧
        (encodeRational s.rhs).length ≤ 4 * (7 * B + 3) + 7 ∧
        (encodeRational s.value).length ≤ 4 * (7 * B + 3) + 7) ∧
      out.steps.length ≤ 6 + 7 * S ^ 2 ∧
      ∀ prefactor degree : ℕ,
        (out.steps.map (RationalPostStep.bitCharge prefactor degree)).sum ≤
          (6 + 7 * S ^ 2) * (prefactor * (4 * (7 * B + 3) + 8) ^ degree) := by
  have hExact := I.foldFramedMachineReplies_exact solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1
  obtain ⟨hValue, hWidth, hCount, hCharge⟩ := h.fold_budget solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1
  refine ⟨_, hExact, ?_, ?_, ?_, hWidth, ?_, hCount, hCharge⟩
  · have hsingle : ¬(I.k = 1 ∧ I.l = 1) := by omega
    simp only [RationalTwoWayInput.solveByMachine, dite_eq_left hk, dite_eq_left hl, ite_eq_right hsingle]
  · rw [reduceRateReplyTape_encoding I hdim, readRateFromFramedReplies, hExact]
    rfl
  · rw [encodeRational_length]
    exact hValue.bitLength_le
  · intro s hs
    obtain ⟨ha, hb, hv⟩ := hWidth s hs
    simp only [encodeRational_length]
    exact ⟨ha.bitLength_le, hb.bitLength_le, hv.bitLength_le⟩


set_option maxHeartbeats 500000 in
/-- Decode the ordered rational replies with bounded scans and arithmetic.
The first output is the reply for the zero seed. -/
theorem GridMeshBound.framed_reply_parsing_budget {I : RationalTwoWayInput} {S : ℕ}
    (h : I.GridMeshBound S) (solver : KhachiyanBinarySolver) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hk : 0 < I.k) (hl : 0 < I.l) (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance)
    (hRequests : ∀ P ∈ I.solverRequests, (∃ x, P.feasible x) ∧ P.objectiveBoundedBelow) :
    let values := I.solverRequests.map solver.solve
    let tape := frameLPBitLists (values.map encodeRational)
    let work := ArithmeticWork.framedRationalReplies I.solverRequestPoints.length tape
    work.result = some (values, []) ∧ work.steps ≤ 5 * ((S ^ 2 + 1) * (I.gridReplyHeightCap solver S + 1)) := by
  let values := I.solverRequests.map solver.solve
  let tape := frameLPBitLists (values.map encodeRational)
  have hCount : values.length = I.solverRequestPoints.length := by simp [values, solverRequests]
  have hTapeEq : tape = frameLPBitLists (I.solverRequests.map fun P => encodeRational (solver.solve P)) := by
    simp only [tape, values, List.map_map, Function.comp_def]
  have hSize := h.retained_reply_tape_size solver hk hl hD hγ hRequests
  dsimp only at hSize
  rw [← hTapeEq] at hSize
  simp only [List.length_append, List.length_map] at hSize
  have hTape : tape.length ≤ (S ^ 2 + 1) * (I.gridReplyHeightCap solver S + 1) :=
    Nat.le_of_add_le_add_left hSize
  obtain ⟨hRead, hWork⟩ := ArithmeticWork.framedRationalReplies_encoding values []
  simp only [List.append_nil, hCount] at hRead hWork
  exact ⟨hRead, hWork.trans (Nat.mul_le_mul_left 5 hTape)⟩


/-- Under the cited unrestricted-round characterization, the encoded result
approximates the operational sum-rate in the manuscript. -/
theorem framedOperationalRate_error (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver)
    (kaspi : KaspiFixedRoundInput) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (hk : 0 < I.k) (hl : 0 < I.l) (hdim : 1 ≤ (I.k - 1) + (I.l - 1))
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    let tape := frameLPBitLists (I.solverRequests.map (fun P => encodeRational (solver.solve P)))
    let P := probDistOfRationals I.p hP0 hP1
    let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
    let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
    ∃ q : ℚ, reduceRateReplyTape I.binaryEncoding tape = some (encodeRational q) ∧
      |(q : ℝ) - kaspi.opRSumStar P d₁ d₂ ((I.D.1 : ℝ), (I.D.2 : ℝ))| ≤ (I.tolerance : ℝ) := by
  let P := probDistOfRationals I.p hP0 hP1
  let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
  let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
  let D : ℝ × ℝ := ((I.D.1 : ℝ), (I.D.2 : ℝ))
  have hop := kaspi.unrestricted_eq P d₁ d₂ (fun x x' => Rat.cast_nonneg.mpr (hd₁ x x'))
    (fun y y' => Rat.cast_nonneg.mpr (hd₂ y y')) D
    ⟨Rat.cast_nonneg.mpr hD.1, Rat.cast_nonneg.mpr hD.2⟩
  obtain ⟨q, hq, herr⟩ := I.readRateFromMachineReplies_error solver hk hl hdim
    hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1
  refine ⟨q, ?_, ?_⟩
  · rw [reduceRateReplyTape_encoding I hdim, hq]
    rfl
  · change |(q : ℝ) - kaspi.opRSumStar P d₁ d₂ D| ≤ _
    rw [hop]
    exact herr

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
