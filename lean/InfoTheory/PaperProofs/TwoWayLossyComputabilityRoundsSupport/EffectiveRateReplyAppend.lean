import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBatchExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRoutineTapeEmbedding

/-! # Append one canonical word to a reversed tagged reducer stream -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyAppend

open StateTransition Turing TimedTransducer RationalRegisters

inductive Tape where
  | word | scratch | stream
  deriving DecidableEq

abbrev Alphabet : Tape → Type
  | .word | .scratch => Bool
  | .stream => Option Bool

inductive Phase where
  | read | restore
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.read, .restore}, by intro p; cases p <;> simp⟩

def tapes (word scratch : List Bool) (stream : List (Option Bool)) : ∀ t, List (Alphabet t)
  | .word => word
  | .scratch => scratch
  | .stream => stream

private abbrev Command := TM2.Stmt Alphabet Phase (Option Bool)

private def jump (phase : Phase) : Command := .load (fun _ => none) (.goto (fun _ => phase))

/-- Grid coordinates are restored. The reply tape may instead be consumed
because the next solver visit will reuse that tape. -/
private def command (preserve : Bool) : Phase → Command
  | .read => .pop .word (fun _ bit => bit)
    (.branch Option.isNone (.push .stream (fun _ => none) (jump .restore))
      (let emit := .push .stream id (jump .read)
       if preserve then .push .scratch (fun bit => bit.getD false) emit else emit))
  | .restore => .pop .scratch (fun _ bit => bit)
    (.branch Option.isNone (.load (fun _ => none) .halt)
      (.push .word (fun bit => bit.getD false) (jump .restore)))

def routine (preserve : Bool) : Routine Alphabet where
  Label := Phase
  State := Option Bool
  entry := .read
  initialState := none
  finalState := none
  code := command preserve

private def config (phase : Option Phase) (word scratch : List Bool) (stream : List (Option Bool)) :
    TM2.Cfg Alphabet Phase (Option Bool) :=
  ⟨phase, none, tapes word scratch stream⟩

private theorem read_bit (preserve b : Bool) (word scratch : List Bool) (stream : List (Option Bool)) :
    TM2.step (command preserve) (config (some .read) (b :: word) scratch stream) =
      some (config (some .read) word (if preserve then b :: scratch else scratch) (some b :: stream)) := by
  cases preserve <;> simp [command, config, TM2.step, TM2.stepAux, jump, tapes]
  all_goals
    funext t
    cases t <;> rfl

private theorem read_end (preserve : Bool) (scratch : List Bool) (stream : List (Option Bool)) :
    TM2.step (command preserve) (config (some .read) [] scratch stream) =
      some (config (some .restore) [] scratch (none :: stream)) := by
  cases preserve <;> simp [command, config, TM2.step, TM2.stepAux, jump, tapes]
  all_goals
    funext t
    cases t <;> rfl

private theorem restore_bit (preserve b : Bool) (word scratch : List Bool) (stream : List (Option Bool)) :
    TM2.step (command preserve) (config (some .restore) word (b :: scratch) stream) =
      some (config (some .restore) (b :: word) scratch stream) := by
  simp [command, config, TM2.step, TM2.stepAux, jump, tapes]
  funext t
  cases t <;> rfl

private theorem restore_end (preserve : Bool) (word : List Bool) (stream : List (Option Bool)) :
    TM2.step (command preserve) (config (some .restore) word [] stream) =
      some (config none word [] stream) := by
  simp [command, config, TM2.step, TM2.stepAux, tapes]

def pushFrame (word : List Bool) (stream : List (Option Bool)) : List (Option Bool) :=
  none :: (word.reverse.map some ++ stream)

theorem pushFrame_eq (word : List Bool) (stream : List (Option Bool)) :
    pushFrame word stream = (frameLPBitLists [word]).reverse ++ stream := by
  simp [pushFrame, frameLPBitLists, List.reverse_append, List.map_reverse]

private def readInTime (preserve : Bool) (word scratch : List Bool) (stream : List (Option Bool)) :
    EvalsToInTime (TM2.step (command preserve)) (config (some .read) word scratch stream)
      (some (config (some .restore) [] (if preserve then word.reverse ++ scratch else scratch)
        (pushFrame word stream))) (word.length + 1) := by
  induction word generalizing scratch stream with
  | nil => cases preserve <;> exact oneStep (read_end _ scratch stream)
  | cons b word ih =>
    cases preserve <;>
      simpa [pushFrame, List.reverse_cons, List.append_assoc, Nat.add_comm 1 (word.length + 1)] using
        thenRun (oneStep (read_bit _ b word scratch stream)) (ih _ (some b :: stream))

private def restoreInTime (preserve : Bool) (word scratch : List Bool) (stream : List (Option Bool)) :
    EvalsToInTime (TM2.step (command preserve)) (config (some .restore) word scratch stream)
      (some (config none (scratch.reverse ++ word) [] stream)) (scratch.length + 1) := by
  induction scratch generalizing word with
  | nil => exact oneStep (restore_end preserve word stream)
  | cons b scratch ih =>
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1 (scratch.length + 1)] using
      thenRun (oneStep (restore_bit preserve b word scratch stream)) (ih (b :: word))

/-- Each visit places a delimiter at the front of the reversed frame.
Its time depends only on the current word, with no scan of the existing stream. -/
def inTime (preserve : Bool) (word : List Bool) (stream : List (Option Bool)) :
    (routine preserve).Runs (tapes word [] stream)
      (tapes (if preserve then word else []) [] (pushFrame word stream)) (2 * word.length + 2) := by
  let scratch := if preserve then word.reverse else []
  have hRead : EvalsToInTime (TM2.step (command preserve)) (config (some .read) word [] stream)
      (some (config (some .restore) [] scratch (pushFrame word stream))) (word.length + 1) := by
    simpa only [scratch, List.append_nil] using readInTime preserve word [] stream
  have hFinish := thenRun hRead (restoreInTime preserve [] scratch (pushFrame word stream))
  have hLen : scratch.length ≤ word.length := by cases preserve <;> simp [scratch]
  have hEnd : scratch.reverse ++ [] = if preserve then word else [] := by cases preserve <;> simp [scratch]
  rw [hEnd] at hFinish
  exact enlargeTime hFinish (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyAppend
