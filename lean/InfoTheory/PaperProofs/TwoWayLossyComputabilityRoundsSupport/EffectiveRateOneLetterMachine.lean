import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalLP
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTimedRoutineHalt

/-! # Direct binary output of zero for two singleton source alphabets -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein

open Turing TimedTransducer RationalRegisters

private abbrev BitTapes : Bool → Type := fun _ => Bool

private def zeroCode : List Bool → TM2.Stmt BitTapes Unit Unit
  | [] => .halt
  | b :: bits => .push true (fun _ => b) (zeroCode bits)

private theorem zeroCode_effect (bits : List Bool) (t : ∀ b, List (BitTapes b)) :
    TM2.stepAux (zeroCode bits) () t =
      ⟨none, (), Function.update t true (bits.reverse ++ t true)⟩ := by
  induction bits generalizing t with
  | nil =>
    simp [zeroCode, TM2.stepAux, Function.update_eq_self]
  | cons b bits ih =>
    simp [zeroCode, TM2.stepAux.eq_1, ih, Function.update_idem, List.reverse_cons, List.append_assoc]

private def zeroRoutine : Routine BitTapes where
  Label := Unit
  State := Unit
  entry := ()
  initialState := ()
  finalState := ()
  code _ := zeroCode (encodeRational (0 : ℚ)).reverse

noncomputable def oneLetterMachine : FinTM2 :=
  TimedRoutineHalt.machine zeroRoutine false true

noncomputable def oneLetterTimeOffset : ℕ :=
  tm2PushBound (zeroRoutine.machine false true) + 4

/-- The singleton instance outputs canonical zero in a linear number of
transitions, including the standard clearing of the original input tape. -/
noncomputable def oneLetterOutputsInTime (input : List Bool) :
    TM2OutputsInTime oneLetterMachine input (some (encodeRational (0 : ℚ))) (input.length + oneLetterTimeOffset) := by
  let start : ∀ t, List (BitTapes t) := fun t => if t then [] else input
  let finish := Function.update start true (encodeRational (0 : ℚ))
  have step : TM2.step zeroRoutine.code (zeroRoutine.initial start) = some (zeroRoutine.final finish) := by
    simp [zeroRoutine, Routine.initial, Routine.final, TM2.step, zeroCode_effect, start, finish]
  have run := TimedRoutineHalt.outputsInTime zeroRoutine false true input (encodeRational (0 : ℚ))
    (rfl : start false = input) (by
      intro t h
      cases t
      · exact (h rfl).elim
      · rfl)
    (Function.update_self _ _ _) (oneStep step)
  have count : (TimedRoutineHalt.keys true).length = 1 := by
    simp [TimedRoutineHalt.keys, Finset.card_erase_of_mem (Finset.mem_univ true)]
  have time : TimedRoutineHalt.time zeroRoutine false true input.length 1 = input.length + oneLetterTimeOffset := by
    simp only [TimedRoutineHalt.time, TimedRoutineHalt.stackCap, count, oneLetterTimeOffset, Nat.one_mul]
    omega
  rw [time] at run
  exact run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyBernstein
