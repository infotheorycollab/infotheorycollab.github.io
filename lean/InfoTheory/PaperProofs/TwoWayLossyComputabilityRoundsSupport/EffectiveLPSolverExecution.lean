import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryInput

/-! # Execute the cited binary LP solver with its verified finite fuel -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Turing

/-- A label transition, retaining the halting configuration if there is no next label. -/
private def retainTM2Step (tm : FinTM2) (cfg : tm.Cfg) : tm.Cfg :=
  (tm.step cfg).getD cfg

private theorem retainTM2Step_iterate_eq_of_some (tm : FinTM2) (steps : ℕ)
    {initial final : tm.Cfg}
    (h : (flip bind tm.step)^[steps] (some initial) = some final) :
    (retainTM2Step tm)^[steps] initial = final := by
  induction steps generalizing final with
  | zero => exact Option.some.inj h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    cases hMid : (flip bind tm.step)^[n] (some initial) with
    | none =>
      rw [hMid] at h
      contradiction
    | some middle =>
      rw [hMid] at h
      change tm.step middle = some final at h
      rw [ih hMid]
      unfold retainTM2Step
      rw [h]
      rfl

private theorem retainTM2Step_iterate_halt (tm : FinTM2)
    (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁)) (time : ℕ)
    (run : TM2OutputsInTime tm input (some output) time) :
    (retainTM2Step tm)^[time] (initList tm input) = haltList tm output := by
  have hRun : (flip bind tm.step)^[run.steps] (some (initList tm input)) =
      some (haltList tm output) := run.evals_in_steps
  have hExact := retainTM2Step_iterate_eq_of_some tm run.steps hRun
  have hFixed : retainTM2Step tm (haltList tm output) = haltList tm output := rfl
  rw [← Nat.sub_add_cancel run.steps_le_m, Function.iterate_add_apply, hExact,
    Function.iterate_fixed hFixed]

/-- Run the supplied binary machine for the given number of label transitions. Only a
halting configuration yields an output. -/
def runLPBinaryMachine (machine : TM2ComputableAux Bool Bool) (time : ℕ)
    (bits : List Bool) : Option (List Bool) :=
  let input := initList machine.tm (bits.map machine.inputAlphabet.symm)
  let result := (retainTM2Step machine.tm)^[time] input
  if result.l.isNone then
    some ((result.stk machine.tm.k₁).map machine.outputAlphabet)
  else none

/-- The execution wrapper reads the exact bits certified by the input/output run. -/
theorem runLPBinaryMachine_eq_of_time (machine : TM2ComputableAux Bool Bool) (time : ℕ)
    (input output : List Bool)
    (run : TM2OutputsInTime machine.tm (input.map machine.inputAlphabet.symm)
      (some (output.map machine.outputAlphabet.symm)) time) :
    runLPBinaryMachine machine time input = some output := by
  unfold runLPBinaryMachine
  dsimp only
  rw [retainTM2Step_iterate_halt _ _ _ _ run]
  simp [haltList, List.map_map, Function.comp_def]

/-- Execute the supplied binary machine using the certified polynomial fuel, then decode
its complete rational reply from the output stack. -/
def KhachiyanBinarySolver.execute (solver : KhachiyanBinarySolver) (program : EncodedRationalLP) : Option ℚ := do
  let fuel := solver.prefactor * (program.numVariables + program.numConstraints + program.maxBitLength + 1) ^
    solver.degree
  let bits ← runLPBinaryMachine solver.machine fuel program.encode
  match decodeRational bits with
  | some (reply, []) => some reply
  | _ => none

/-- The executable adapter returns the exact optimal rational reply on each feasible
program with bounded objective. -/
theorem KhachiyanBinarySolver.execute_eq (solver : KhachiyanBinarySolver) (program : EncodedRationalLP)
    (hFeasible : ∃ x, program.feasible x) (hBounded : program.objectiveBoundedBelow) :
    solver.execute program = some (solver.solve program) := by
  unfold KhachiyanBinarySolver.execute
  dsimp only
  rw [runLPBinaryMachine_eq_of_time _ _ _ _ (solver.outputsInTime program hFeasible hBounded)]
  have hDecode := decodeRational_encode (solver.solve program) []
  simp only [List.append_nil] at hDecode
  simp [hDecode]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
