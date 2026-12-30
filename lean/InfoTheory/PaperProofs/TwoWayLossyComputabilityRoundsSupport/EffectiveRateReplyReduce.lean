import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyDelivery
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerSeededMachine

/-! # The prepared reducer computes the estimator on the exact delivered grid replies -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyReduce

open StateTransition Turing RationalRegisters
open RateReducerController RateReplyClient

variable (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
variable [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]

abbrev multiplier : ℚ := ((I.k * I.l : ℕ) : ℚ)
abbrev cutSet : ℚ := cutSetApproximation I.tolerance I.p

/-- One common height bound applies to the retained scalars, the penalties,
and each exact LP optimum from the certified grid. -/
structure Height (H : ℕ) : Prop where
  multiplier : BernsteinRatHeight (multiplier I) H
  cutSet : BernsteinRatHeight (cutSet I) H
  firstTarget : BernsteinRatHeight I.interiorBudget.1 H
  secondTarget : BernsteinRatHeight I.interiorBudget.2 H
  visit : ∀ p ∈ I.solverRequestPoints, BernsteinRatHeight p.1 H ∧
    BernsteinRatHeight p.2 H ∧ BernsteinRatHeight (solver.solve (I.programAt p)) H

theorem Height.words {H : ℕ} (h : Height solver I H) :
    ∀ p ∈ (RatePenaltyProducer.Grid.forInput I).points,
      (encodeRational p.1).length ≤ 4 * H + 7 ∧
      (encodeRational p.2).length ≤ 4 * H + 7 ∧
      (encodeRational (solver.solve (I.programAt p))).length ≤ 4 * H + 7 := by
  intro p hp
  rw [RatePenaltyProducer.Grid.forInput_points] at hp
  obtain ⟨h₁, h₂, hq⟩ := h.visit p hp
  exact ⟨by simpa only [encodeRational_length, bernsteinRatBitLength] using h₁.bitLength_le,
    by simpa only [encodeRational_length, bernsteinRatBitLength] using h₂.bitLength_le,
    by simpa only [encodeRational_length, bernsteinRatBitLength] using hq.bitLength_le⟩

def routine : Routine (RateReducerController.Alphabet solver) :=
  let m := seededMachine solver
  letI := m.ΛFin
  letI := m.σFin
  { Label := m.Λ, State := m.σ, entry := m.main, initialState := m.initialState,
    finalState := m.initialState, code := m.m }

def start : ∀ t, List (RateReducerController.Alphabet solver t) :=
  (initial false solver (preparedWords (multiplier I) (cutSet I) I.interiorBudget)
    (RateReducerFieldLoader.inputStreams (reducerBuffers solver I).metadata (reducerBuffers solver I).replies)).stk

def finish : ∀ t, List (RateReducerController.Alphabet solver t) :=
  (haltList (seededMachine solver) (encodeRational (I.solve solver))).stk

def time (count H : ℕ) : ℕ :=
  let B := 4 * (7 * H + 3) + 7
  let call := solver.prefactor * (B + 13) ^ solver.degree
  (232 * B + 284 + call) + (count * (232 * B + 285 + call) + (7 * (B + 1) + 2))

/-- The traversal includes the separate zero seed followed by the unchanged
Cartesian product already used by the estimator. -/
theorem visits_eq :
    visits solver I = ((0, 0), solver.solve (I.programAt (0, 0))) ::
      rationalDualReplyList I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget
        (fun p => solver.solve (I.programAt p)) := rfl

private theorem solve_eq_fold (hk : 0 < I.k) (hl : 0 < I.l) (hd : 1 ≤ (I.k - 1) + (I.l - 1)) :
    ((I.solverRequestPoints.tail.map (fun p => (p, solver.solve (I.programAt p)))).foldl
      nextVisit (seed (multiplier I) (cutSet I) I.interiorBudget
        (solver.solve (I.programAt (0, 0))))).update = I.solve solver := by
  change ((rationalDualReplyList I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget
    (fun p => solver.solve (I.programAt p))).foldl nextVisit _).update = _
  rw [seededUpdate_eq_postprocess (multiplier I) (cutSet I) I.penaltyCutoff I.Dmax I.tolerance
    I.interiorBudget (fun p => solver.solve (I.programAt p)), rationalDualPostprocess_value]
  have hdim : ¬ (I.k = 1 ∧ I.l = 1) := by rintro ⟨h₁, h₂⟩; omega
  simp [RationalTwoWayInput.solve, hk, hl, hdim, multiplier, cutSet]

/-- Consume exactly the grid's two prepared streams and halt with the canonical
value of the already verified estimator. -/
def run (hk : 0 < I.k) (hl : 0 < I.l) (hd : 1 ≤ (I.k - 1) + (I.l - 1))
    {H : ℕ} (h : Height solver I H) :
    @Routine.Runs (Track solver) _ (seededMachine solver).kDecidableEq (routine solver)
      (start solver I) (finish solver I) (time solver I.solverRequestPoints.tail.length H) := by
  let q := fun p => solver.solve (I.programAt p)
  let replies := I.solverRequestPoints.tail.map (fun p => (p, q p))
  have zeroMem : ((0, 0) : ℚ × ℚ) ∈ I.solverRequestPoints := List.mem_cons_self
  have tailHeights (r : RationalDualReply) (hr : r ∈ replies) :
      BernsteinRatHeight r.1.1 H ∧ BernsteinRatHeight r.1.2 H ∧ BernsteinRatHeight r.2 H := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact h.visit p (List.mem_of_mem_tail hp)
  have actual := seededReducerInTime solver (multiplier I) (cutSet I) I.interiorBudget (q (0, 0))
    replies H h.multiplier h.cutSet h.firstTarget h.secondTarget (h.visit (0, 0) zeroMem).2.2 tailHeights
  have exactValue : (replies.foldl nextVisit
      (seed (multiplier I) (cutSet I) I.interiorBudget (q (0, 0)))).update = I.solve solver :=
    solve_eq_fold solver I hk hl hd
  have frames : ((0, 0), q (0, 0)) :: replies = visits solver I := rfl
  dsimp only at actual
  rw [exactValue, frames] at actual
  have hStart : SharedTapeCall.firstConfig (some (suffixMachine solver).main) (suffixMachine solver).initialState
      (initial false solver (preparedWords (multiplier I) (cutSet I) I.interiorBudget)
        (RateReducerFieldLoader.inputStreams (metadataFrames (visits solver I)) (replyFrames (visits solver I)))) =
      (⟨some (seededMachine solver).main, (seededMachine solver).initialState, start solver I⟩ :
        (seededMachine solver).Cfg) := rfl
  erw [hStart] at actual
  change EvalsToInTime (seededMachine solver).step
    ⟨some (seededMachine solver).main, (seededMachine solver).initialState, start solver I⟩
    (some (haltList (seededMachine solver) (encodeRational (I.solve solver))))
    (time solver I.solverRequestPoints.tail.length H)
  simpa only [time, List.length_map, replies] using actual

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyReduce
