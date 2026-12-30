import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSourceLoad
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceSlopeTape
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTimedRoutineHalt

/-! # Emit the exact slope LP from the retained raw Bernstein source fields -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open Turing TimedTransducer LPFieldProducer
open SourceRationalTemplate (RawField words)

private abbrev EmitterTrack (k l : ℕ) := TapeTemplate.Track (RawField k l)

private def slopeInitialTapes (I : RationalTwoWayInput) : EmitterTrack I.k I.l → List Bool :=
  (TapeTemplate.initial (SourceSlopeLP.requestTemplate I.k I.l) (words I)).stk

private def slopeEmitterTapes (I : RationalTwoWayInput) : EmitterTrack I.k I.l → List Bool :=
  (TapeTemplate.finished (SourceSlopeLP.requestTemplate I.k I.l) (words I) (SourceSlopeLP.program I).encode).stk

private def slopeTrack (solver : KhachiyanBinarySolver) (k l : ℕ) : EmitterTrack k l → SourceTrack solver k l
  | .inl j => .inl (.inl (SourceCanonicalParsing.rawTape j))
  | .inr (.inl b) => .inr (.inr b)
  | .inr (.inr ()) => .inr (solverInput solver)

private theorem slopeTrack_injective (solver : KhachiyanBinarySolver) (k l : ℕ) :
    Function.Injective (slopeTrack solver k l) := by
  rintro (a | (b | ⟨⟩)) (c | (d | ⟨⟩)) h <;> cases h <;> rfl

private def slopeWiring (solver : KhachiyanBinarySolver) (k l : ℕ) :
    RoutineTapeEmbedding.Layout (fun _ : EmitterTrack k l => Bool) (SourceAlphabet solver k l) where
  tape := ⟨slopeTrack solver k l, slopeTrack_injective solver k l⟩
  alphabet
    | .inl _ => Equiv.refl Bool
    | .inr (.inl _) => Equiv.refl Bool
    | .inr (.inr _) => solver.machine.inputAlphabet

private def slopeEmitter (k l : ℕ) : Routine (fun _ : EmitterTrack k l => Bool) :=
  let m := TapeTemplate.machine (SourceSlopeLP.requestTemplate k l)
  letI := m.ΛFin
  letI := m.σFin
  { Label := m.Λ, State := m.σ, entry := m.main, initialState := m.initialState,
    finalState := m.initialState, code := m.m }

def slopeEmitRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (SourceAlphabet solver k l) :=
  RoutineTapeEmbedding.routine (slopeWiring solver k l) (slopeEmitter k l)

private theorem sourceLoadFinish_stream_empty (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (b : Bool) :
    sourceLoadFinish solver I (.inr (.inr b)) = [] := by
  apply RoutineTapeEmbedding.tapes_other
  rintro ⟨i, h⟩
  rcases i with (i | (i | (i | ⟨⟩))) | (i | (i | ⟨⟩)) <;> cases h

private theorem sourceLoadFinish_solver_empty (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (index : solver.machine.tm.K) : sourceLoadFinish solver I (.inr (solverTrack solver index)) = [] := by
  apply RoutineTapeEmbedding.tapes_other
  rintro ⟨i, h⟩
  rcases i with (i | (i | (i | ⟨⟩))) | (i | (i | ⟨⟩)) <;> cases h

private theorem slopeEmitStart_eq (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    RoutineTapeEmbedding.tapes (slopeWiring solver I.k I.l) (sourceLoadFinish solver I)
      (slopeInitialTapes I) = sourceLoadFinish solver I := by
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  rintro (j | (b | u))
  · change sourceLoadFinish solver I (.inl (.inl (SourceCanonicalParsing.rawTape j))) = (words I j).map id
    rw [sourceLoadFinish_raw, List.map_id]
  · cases b <;> apply sourceLoadFinish_stream_empty
  · cases u
    exact sourceLoadFinish_solver_empty solver I solver.machine.tm.k₀

noncomputable def slopeEmitFinish (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) : SourceTapes solver I.k I.l :=
  RoutineTapeEmbedding.tapes (slopeWiring solver I.k I.l) (sourceLoadFinish solver I) (slopeEmitterTapes I)

noncomputable def slopeEmitInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    (slopeEmitRoutine solver I.k I.l).Runs (sourceLoadFinish solver I) (slopeEmitFinish solver I)
      (TapeTemplate.stepBound (SourceSlopeLP.requestTemplate I.k I.l) (words I)) := by
  have emit := TapeTemplate.outputsInTime (SourceSlopeLP.requestTemplate I.k I.l) (words I)
  rw [SourceSlopeLP.requestTemplate_output] at emit
  have localRun : (slopeEmitter I.k I.l).Runs (slopeInitialTapes I) (slopeEmitterTapes I)
      (TapeTemplate.stepBound (SourceSlopeLP.requestTemplate I.k I.l) (words I)) := emit
  have run := RoutineTapeEmbedding.inTime (slopeWiring solver I.k I.l) (slopeEmitter I.k I.l)
    (sourceLoadFinish solver I) localRun
  rw [slopeEmitStart_eq] at run
  exact run

@[simp] theorem slopeEmitFinish_input (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    slopeEmitFinish solver I (.inr (solverInput solver)) = (SourceSlopeLP.program I).encode.map solver.machine.inputAlphabet.symm :=
  RoutineTapeEmbedding.tapes_at (slopeWiring solver I.k I.l) (sourceLoadFinish solver I)
    (slopeEmitterTapes I) TapeTemplate.outputTape

@[simp] theorem slopeEmitFinish_solver_other (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (i : solver.machine.tm.K) (h : i ≠ solver.machine.tm.k₀) : slopeEmitFinish solver I (.inr (solverTrack solver i)) = [] := by
  unfold slopeEmitFinish
  rw [RoutineTapeEmbedding.tapes_other]
  · exact sourceLoadFinish_solver_empty solver I i
  · rintro ⟨j | (b | ⟨⟩), eq⟩
    · cases eq
    · cases eq
    · exact h ((Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj eq))))) : _).symm

private def slopeSolverWiring (solver : KhachiyanBinarySolver) (k l : ℕ) :
    RoutineTapeEmbedding.Layout solver.machine.tm.Γ (SourceAlphabet solver k l) where
  tape := ⟨fun i => .inr (solverTrack solver i), fun _ _ eq =>
    Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj eq))))⟩
  alphabet _ := Equiv.refl _

def slopeSolverRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (SourceAlphabet solver k l) :=
  RoutineTapeEmbedding.routine (slopeSolverWiring solver k l) (solverCallee solver)

noncomputable def slopeSolvedFinish (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : SourceTapes solver I.k I.l :=
  RoutineTapeEmbedding.tapes (slopeSolverWiring solver I.k I.l) (slopeEmitFinish solver I)
    (haltList solver.machine.tm
      ((encodeRational (SourceSlopeLP.slope I hk hl)).map solver.machine.outputAlphabet.symm)).stk

noncomputable def slopeSolveInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (hlam : 0 ≤ I.D) :
    (slopeSolverRoutine solver I.k I.l).Runs (slopeEmitFinish solver I) (slopeSolvedFinish solver I hk hl)
      (solverTime solver (SourceSlopeLP.program I)) := by
  letI := solver.machine.tm.kDecidableEq
  let lp := SourceSlopeLP.program I
  let initial := initList solver.machine.tm (lp.encode.map solver.machine.inputAlphabet.symm)
  let final := haltList solver.machine.tm ((encodeRational (SourceSlopeLP.slope I hk hl)).map solver.machine.outputAlphabet.symm)
  have actual : (solverCallee solver).Runs initial.stk final.stk (solverTime solver lp) := by
    have run := solver.outputsInTime lp (SourceSlopeLP.program_feasible I hk hl hlam) (SourceSlopeLP.program_bounded I hk hl hlam)
    rw [show solver.solve lp = SourceSlopeLP.slope I hk hl from SourceSlopeLP.solve_eq solver I hk hl hlam] at run
    exact run
  have compatible : RoutineTapeEmbedding.tapes (slopeSolverWiring solver I.k I.l)
      (slopeEmitFinish solver I) initial.stk = slopeEmitFinish solver I := by
    apply RoutineTapeEmbedding.tapes_eq_of_compatible
    intro i
    change slopeEmitFinish solver I (.inr (solverTrack solver i)) = (initial.stk i).map id
    rw [List.map_id, init_stacks]
    by_cases h : i = solver.machine.tm.k₀
    · subst i
      rw [isolatedStack_at]
      exact slopeEmitFinish_input solver I
    · rw [isolatedStack, Function.update_of_ne h]
      exact slopeEmitFinish_solver_other solver I i h
  have run := RoutineTapeEmbedding.inTime (slopeSolverWiring solver I.k I.l) (solverCallee solver)
    (slopeEmitFinish solver I) actual
  rw [compatible] at run
  exact run

@[simp] theorem slopeSolvedFinish_word (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : slopeSolvedFinish solver I hk hl (.inr (solverTrack solver solver.machine.tm.k₁)) =
      (encodeRational (SourceSlopeLP.slope I hk hl)).map solver.machine.outputAlphabet.symm := by
  have h := RoutineTapeEmbedding.tapes_at (slopeSolverWiring solver I.k I.l) (slopeEmitFinish solver I)
    (haltList solver.machine.tm
      ((encodeRational (SourceSlopeLP.slope I hk hl)).map solver.machine.outputAlphabet.symm)).stk solver.machine.tm.k₁
  change slopeSolvedFinish solver I hk hl (.inr (solverTrack solver solver.machine.tm.k₁)) = ((haltList solver.machine.tm
    ((encodeRational (SourceSlopeLP.slope I hk hl)).map solver.machine.outputAlphabet.symm)).stk _).map id at h
  simpa only [List.map_id, halt_stacks, isolatedStack_at] using h

@[simp] theorem slopeSolvedFinish_solver_other (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (j : solver.machine.tm.K) (hj : j ≠ solver.machine.tm.k₁) :
    slopeSolvedFinish solver I hk hl (.inr (solverTrack solver j)) = [] := by
  have h := RoutineTapeEmbedding.tapes_at (slopeSolverWiring solver I.k I.l) (slopeEmitFinish solver I)
    (haltList solver.machine.tm
      ((encodeRational (SourceSlopeLP.slope I hk hl)).map solver.machine.outputAlphabet.symm)).stk j
  change slopeSolvedFinish solver I hk hl (.inr (solverTrack solver j)) = ((haltList solver.machine.tm
    ((encodeRational (SourceSlopeLP.slope I hk hl)).map solver.machine.outputAlphabet.symm)).stk _).map id at h
  simpa [halt_stacks, isolatedStack, hj] using h

/-- Non-solver, non-stream tapes are read-only during the slope preamble. -/
theorem slopeSolvedFinish_preserves (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (x : SourceTrack solver I.k I.l)
    (outsideSolver : ∀ i, x ≠ .inr (solverTrack solver i)) (outsideStream : ∀ b, x ≠ .inr (.inr b)) :
    slopeSolvedFinish solver I hk hl x = sourceLoadFinish solver I x := by
  unfold slopeSolvedFinish slopeEmitFinish
  rw [RoutineTapeEmbedding.tapes_other (slopeSolverWiring solver I.k I.l) _ _
    (fun ⟨i, he⟩ => outsideSolver i he.symm)]
  by_cases h : ∃ j, (slopeWiring solver I.k I.l).tape (.inl j) = x
  · obtain ⟨j, rfl⟩ := h
    rw [RoutineTapeEmbedding.tapes_at]
    change (words I j).map id = sourceLoadFinish solver I (.inl (.inl (SourceCanonicalParsing.rawTape j)))
    rw [List.map_id, sourceLoadFinish_raw]
  · apply RoutineTapeEmbedding.tapes_other
    rintro ⟨j | (b | ⟨⟩), eq⟩
    · exact h ⟨j, eq⟩
    · exact outsideStream b eq.symm
    · exact outsideSolver solver.machine.tm.k₀ eq.symm

theorem slopeSolvedFinish_stream (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (b : Bool) :
    slopeSolvedFinish solver I hk hl (.inr (.inr b)) = [] := by
  unfold slopeSolvedFinish slopeEmitFinish
  rw [RoutineTapeEmbedding.tapes_other (slopeSolverWiring solver I.k I.l) _ _
    (fun ⟨i, he⟩ => Sum.inl_ne_inr (Sum.inr.inj he))]
  have h := RoutineTapeEmbedding.tapes_at (slopeWiring solver I.k I.l) (sourceLoadFinish solver I)
    (slopeEmitterTapes I) (.inr (.inl b))
  cases b <;> exact h

def slopeSlot (k l : ℕ) : PhysicalBank k l :=
  BernsteinFieldBank.persistent (core (physicalFields k l)) .slope

private def slopeCopyLayout (solver : KhachiyanBinarySolver) (k l : ℕ) :
    SolverResultTransfer.Layout (SourceAlphabet solver k l) where
  source := .inr (solverTrack solver solver.machine.tm.k₁)
  destination := .inr (.inl (slot (slopeSlot k l)))
  scratch := .inr (.inr true)
  source_ne_destination := by rintro ⟨⟩
  source_ne_scratch := by rintro ⟨⟩
  destination_ne_scratch := by rintro ⟨⟩
  sourceAlphabet := solver.machine.outputAlphabet
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

private theorem slopeSolved_unused (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : slopeSolvedFinish solver I hk hl (.inr (.inl (slot (slopeSlot I.k I.l)))) = [] := by
  rw [slopeSolvedFinish_preserves solver I hk hl]
  · apply sourceLoadFinish_unused
    · exact fun i => (slope_outside_sourceAddress I.k I.l i).symm
    · exact Sum.inl_ne_inr
  · rintro i eq
    cases eq
  · rintro b eq
    cases eq

private theorem slopeCopyStart_eq (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) :
    SolverResultTransfer.tapes (slopeCopyLayout solver I.k I.l) (slopeSolvedFinish solver I hk hl)
      (encodeRational (SourceSlopeLP.slope I hk hl)) [] [] = slopeSolvedFinish solver I hk hl := by
  let a := slopeCopyLayout solver I.k I.l
  have hSource := slopeSolvedFinish_word solver I hk hl
  have hDest := slopeSolved_unused solver I hk hl
  have hScratch := slopeSolvedFinish_stream solver I hk hl true
  funext t
  by_cases hs : t = a.source
  · subst t
    exact (SolverResultTransfer.tapes_source a _ _ _ _).trans hSource.symm
  by_cases hd : t = a.destination
  · subst t
    have empty : SolverResultTransfer.tapes a (slopeSolvedFinish solver I hk hl)
        (encodeRational (SourceSlopeLP.slope I hk hl)) [] [] a.destination = [] :=
      (SolverResultTransfer.tapes_destination a _ _ _ _).trans List.map_nil
    exact empty.trans hDest.symm
  by_cases hw : t = a.scratch
  · subst t
    have empty : SolverResultTransfer.tapes a (slopeSolvedFinish solver I hk hl)
        (encodeRational (SourceSlopeLP.slope I hk hl)) [] [] a.scratch = [] :=
      (SolverResultTransfer.tapes_scratch a _ _ _ _).trans List.map_nil
    exact empty.trans hScratch.symm
  exact SolverResultTransfer.tapes_other a _ _ _ _ hs hd hw

private noncomputable def slopeCopied (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : SourceTapes solver I.k I.l :=
  let word := encodeRational (SourceSlopeLP.slope I hk hl)
  SolverResultTransfer.tapes (slopeCopyLayout solver I.k I.l) (slopeSolvedFinish solver I hk hl) word word []

private def clearSlopeReply (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (SourceAlphabet solver k l) :=
  TimedRoutineHalt.clearRoutine [(slopeCopyLayout solver k l).source]

def slopeFinishRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (SourceAlphabet solver k l) :=
  (copyRoutine (slopeCopyLayout solver k l)).followedBy (clearSlopeReply solver k l)

noncomputable def slopePreparedFinish (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : SourceTapes solver I.k I.l :=
  ReducerCleanup.clearTapes [(slopeCopyLayout solver I.k I.l).source] (slopeCopied solver I hk hl)

/-- Install the exact slope in its retained register and clear the solver's
reply tape before the same solver is reused for the much larger matrix. -/
noncomputable def slopeFinishInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) :
    (slopeFinishRoutine solver I.k I.l).Runs (slopeSolvedFinish solver I hk hl) (slopePreparedFinish solver I hk hl)
      (3 * (encodeRational (SourceSlopeLP.slope I hk hl)).length + 5) := by
  let a := slopeCopyLayout solver I.k I.l
  let word := encodeRational (SourceSlopeLP.slope I hk hl)
  have copied := copyInTime a (slopeSolvedFinish solver I hk hl) word []
  rw [slopeCopyStart_eq] at copied
  have width (t : SourceTrack solver I.k I.l) (h : t ∈ [a.source]) : (slopeCopied solver I hk hl t).length ≤ word.length := by
    simp only [List.mem_singleton] at h
    subst t
    simp [slopeCopied, a, word]
  have run : (clearSlopeReply solver I.k I.l).Runs (slopeCopied solver I hk hl) (slopePreparedFinish solver I hk hl)
      (word.length + 2) := by
    change (TimedRoutineHalt.clearRoutine [a.source]).Runs (slopeCopied solver I hk hl)
      (ReducerCleanup.clearTapes [a.source] (slopeCopied solver I hk hl)) (word.length + 2)
    have cleared := TimedRoutineHalt.clearInTime [a.source] (slopeCopied solver I hk hl) width
    simpa only [List.length_singleton, Nat.one_mul, Nat.add_assoc] using cleared
  have full := Routine.followedByInTime _ _ copied run
  apply enlargeTime full
  simp [word]
  omega

@[simp] theorem slopePreparedFinish_slope (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : slopePreparedFinish solver I hk hl (.inr (.inl (slot (slopeSlot I.k I.l)))) =
      encodeRational (SourceSlopeLP.slope I hk hl) := by
  let a := slopeCopyLayout solver I.k I.l
  have other : a.destination ∉ [a.source] := by simpa using a.source_ne_destination.symm
  change ReducerCleanup.clearTapes [a.source] (slopeCopied solver I hk hl) a.destination = _
  rw [ReducerCleanup.clearTapes_apply, ite_eq_right other]
  unfold slopeCopied
  exact (SolverResultTransfer.tapes_destination a _ _ _ _).trans (List.map_id _)

@[simp] theorem slopePreparedFinish_tracks (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (i : solver.machine.tm.K) :
    slopePreparedFinish solver I hk hl (.inr (solverTrack solver i)) = [] := by
  let a := slopeCopyLayout solver I.k I.l
  by_cases ho : i = solver.machine.tm.k₁
  · subst i
    change ReducerCleanup.clearTapes [a.source] (slopeCopied solver I hk hl) a.source = _
    simp [ReducerCleanup.clearTapes_apply]
    rfl
  · rw [slopePreparedFinish, ReducerCleanup.clearTapes_apply, ite_eq_right]
    · unfold slopeCopied
      rw [SolverResultTransfer.tapes_other]
      · exact slopeSolvedFinish_solver_other solver I hk hl i ho
      · intro h
        exact ho (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj h)))))
      · rintro ⟨⟩
      · rintro ⟨⟩
    · rintro hit
      exact ho (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj (List.mem_singleton.mp hit))))))

theorem slopePreparedFinish_preserves (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (x : SourceTrack solver I.k I.l)
    (outsideSolver : ∀ i, x ≠ .inr (solverTrack solver i)) (outsideStream : ∀ b, x ≠ .inr (.inr b))
    (outsideSlope : x ≠ .inr (.inl (slot (slopeSlot I.k I.l)))) :
    slopePreparedFinish solver I hk hl x = sourceLoadFinish solver I x := by
  rw [slopePreparedFinish, ReducerCleanup.clearTapes_apply]
  have out : x ∉ [(slopeCopyLayout solver I.k I.l).source] := fun h =>
    outsideSolver _ (List.mem_singleton.mp h)
  rw [ite_eq_right out]
  unfold slopeCopied
  rw [SolverResultTransfer.tapes_other]
  · exact slopeSolvedFinish_preserves solver I hk hl x outsideSolver outsideStream
  · exact outsideSolver _
  · exact outsideSlope
  · exact outsideStream _

theorem slopePreparedFinish_stream (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (b : Bool) : slopePreparedFinish solver I hk hl (.inr (.inr b)) = [] := by
  rw [slopePreparedFinish, ReducerCleanup.clearTapes_apply, ite_eq_right]
  · cases b
    · unfold slopeCopied
      rw [SolverResultTransfer.tapes_other]
      · exact slopeSolvedFinish_stream solver I hk hl false
      · rintro ⟨⟩
      · rintro ⟨⟩
      · rintro ⟨⟩
    · unfold slopeCopied
      exact SolverResultTransfer.tapes_scratch _ _ _ _ _
  · rintro h
    have eq := List.mem_singleton.mp h
    cases eq

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
