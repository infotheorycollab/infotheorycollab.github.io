import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamAppend

/-! # Prepend a canonical field to tagged reducer metadata while preserving the field -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerMetadataFrame

open StateTransition Turing TimedTransducer RationalRegisters

inductive Tape where
  | word | reversed | scratch | framed
  deriving DecidableEq

instance : Fintype Tape := ⟨{.word, .reversed, .scratch, .framed}, by intro t; cases t <;> simp⟩

def Alphabet : Tape → Type
  | .word | .reversed | .scratch => Bool
  | .framed => Option Bool

/-- The first stage is the already verified preserving reverse-copy routine. -/
private def appendLayout : SolverResultTransfer.Layout Alphabet where
  source := .word
  destination := .reversed
  scratch := .scratch
  source_ne_destination := by decide
  source_ne_scratch := by decide
  destination_ne_scratch := by decide
  sourceAlphabet := Equiv.refl Bool
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

def tapes (word reversed : List Bool) (framed : List (Option Bool)) : ∀ t, List (Alphabet t)
  | .word => word
  | .reversed => reversed
  | .scratch => []
  | .framed => framed

private def append : Routine Alphabet :=
  let m := LPStreamAppend.machine appendLayout
  letI := m.ΛFin
  letI := m.σFin
  {Label := m.Λ, State := m.σ, entry := m.main, initialState := m.initialState,
    finalState := none, code := m.m}

private theorem appendTapes (word reversed : List Bool) (framed : List (Option Bool)) :
    SolverResultTransfer.tapes appendLayout (tapes word [] framed) word reversed [] = tapes word reversed framed := by
  funext k
  cases k <;> simp [SolverResultTransfer.tapes, appendLayout, tapes, Function.update] <;>
    first | exact List.map_id _ | rfl

private def appendInTime (word : List Bool) (framed : List (Option Bool)) :
    append.Runs (tapes word [] framed) (tapes word word.reverse framed) (2 * word.length + 2) := by
  have h := LPStreamAppend.appendReversedInTime appendLayout (tapes word [] framed) word []
  simp only [List.append_nil] at h
  change EvalsToInTime (TM2.step append.code)
    ⟨some append.entry, append.initialState, SolverResultTransfer.tapes appendLayout (tapes word [] framed) word [] []⟩
    (some ⟨none, append.finalState, SolverResultTransfer.tapes appendLayout (tapes word [] framed) word word.reverse []⟩)
    (2 * word.length + 2) at h
  rw [appendTapes, appendTapes] at h
  exact h

inductive Phase where
  | delimiter | transfer
  deriving DecidableEq

instance : Fintype Phase := ⟨{.delimiter, .transfer}, by intro p; cases p <;> simp⟩

private def transferCode : Phase → TM2.Stmt Alphabet Phase (Option Bool)
  | .delimiter => .push .framed (fun _ => none) (.goto fun _ => .transfer)
  | .transfer => .pop .reversed (fun _ bit => bit)
    (.branch Option.isNone .halt (.push .framed (fun bit => bit) (.load (fun _ => none) (.goto fun _ => .transfer))))

private def transfer : Routine Alphabet where
  Label := Phase
  State := Option Bool
  entry := .delimiter
  initialState := none
  finalState := none
  code := transferCode

private def config (p : Option Phase) (word reversed : List Bool) (framed : List (Option Bool)) :
    TM2.Cfg Alphabet Phase (Option Bool) := ⟨p, none, tapes word reversed framed⟩

private theorem delimiterStep (word reversed : List Bool) (framed : List (Option Bool)) :
    TM2.step transferCode (config (some .delimiter) word reversed framed) =
      some (config (some .transfer) word reversed (none :: framed)) := by
  simp [transferCode, config, TM2.step, TM2.stepAux, tapes, Alphabet]
  congr 1
  funext t
  cases t <;> rfl

private theorem transferStep (b : Bool) (word reversed : List Bool) (framed : List (Option Bool)) :
    TM2.step transferCode (config (some .transfer) word (b :: reversed) framed) =
      some (config (some .transfer) word reversed (some b :: framed)) := by
  simp [transferCode, config, TM2.step, TM2.stepAux, tapes, Alphabet, List.head?]
  congr 1
  funext t
  cases t <;> rfl

private theorem transferEnd (word : List Bool) (framed : List (Option Bool)) :
    TM2.step transferCode (config (some .transfer) word [] framed) = some (config none word [] framed) := by
  simp [transferCode, config, TM2.step, TM2.stepAux, tapes, Alphabet, List.head?]
  congr 1
  exact Function.update_eq_self Tape.reversed (tapes word [] framed)

private def reverseOntoInTime (word reversed : List Bool) (framed : List (Option Bool)) :
    EvalsToInTime (TM2.step transferCode) (config (some .transfer) word reversed framed)
      (some (config none word [] (reversed.reverse.map some ++ framed))) (reversed.length + 1) := by
  induction reversed generalizing framed with
  | nil => exact oneStep (transferEnd word framed)
  | cons b tail ih =>
    simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.singleton_append,
      List.append_assoc, List.length_cons, Nat.add_comm 1 (tail.length + 1)] using
      thenRun (oneStep (transferStep b word tail framed)) (ih (some b :: framed))

/-- Prefix the framed canonical word in its original order. The input word
and all tapes outside this routine remain available to the following stages. -/
def frameRoutine : Routine Alphabet := append.followedBy transfer

def frameInTime (word : List Bool) (framed : List (Option Bool)) :
    frameRoutine.Runs (tapes word [] framed) (tapes word [] (word.map some ++ (none :: framed)))
      (3 * word.length + 4) := by
  have h := thenRun (oneStep (delimiterStep word word.reverse framed))
    (reverseOntoInTime word word.reverse (none :: framed))
  simp only [List.reverse_reverse, List.length_reverse] at h
  exact enlargeTime (Routine.followedByInTime _ _ (appendInTime word framed) h) (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerMetadataFrame
