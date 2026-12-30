import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerAccumulator
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerFields
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTapeLayout

/-! # Shared tape positions for the frame loader and the exact reducer visit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerController

open StateTransition Turing RateReducerVisit

abbrev AuxiliaryTrack (solver : KhachiyanBinarySolver) := solver.machine.tm.K ⊕ Unit
abbrev AuxiliaryAlphabet (solver : KhachiyanBinarySolver) :=
  TimedTransducer.Pair.ExtraAlphabet solver.machine.tm Bool

abbrev Track (solver : KhachiyanBinarySolver) := RateReducerFieldLoader.Track ⊕ AuxiliaryTrack solver

abbrev Alphabet (solver : KhachiyanBinarySolver) :=
  LPCallMachine.Alphabet RateReducerFieldLoader.Alphabet (AuxiliaryAlphabet solver)

private def loaderLayout (solver : KhachiyanBinarySolver) :
    TapeLayout.Mapping RateReducerFieldLoader.Alphabet (Alphabet solver) :=
  ⟨Sum.inl, fun k => Equiv.refl (RateReducerFieldLoader.Alphabet k)⟩

private def placeLoader (solver : KhachiyanBinarySolver) (extra : ∀ k, List (AuxiliaryAlphabet solver k))
    (t : ∀ k, List (RateReducerFieldLoader.Alphabet k)) : ∀ k, List (Alphabet solver k) :=
  LPCallMachine.joinTapes t extra

private theorem loaderLayout_read (solver : KhachiyanBinarySolver)
    (extra : ∀ k, List (AuxiliaryAlphabet solver k)) (t : ∀ k, List (RateReducerFieldLoader.Alphabet k))
    (k : RateReducerFieldLoader.Track) :
    placeLoader solver extra t ((loaderLayout solver).index k) = (t k).map ((loaderLayout solver).alphabet k) := by
  change t k = (t k).map id
  rw [List.map_id]

private theorem loaderLayout_write (solver : KhachiyanBinarySolver)
    (extra : ∀ k, List (AuxiliaryAlphabet solver k)) (t : ∀ k, List (RateReducerFieldLoader.Alphabet k))
    (k : RateReducerFieldLoader.Track) (word : List (RateReducerFieldLoader.Alphabet k)) :
    placeLoader solver extra (Function.update t k word) =
      Function.update (placeLoader solver extra t) ((loaderLayout solver).index k)
        (word.map ((loaderLayout solver).alphabet k)) := by
  change LPCallMachine.joinTapes (Function.update t k word) extra =
    Function.update (LPCallMachine.joinTapes t extra) (.inl k) (word.map id)
  rw [List.map_id, LPCallMachine.update_inner]

private def visitLayout (hasPrevious : Bool) (solver : KhachiyanBinarySolver) :
    TapeLayout.Mapping (visitMachine hasPrevious solver).Γ (Alphabet solver) where
  index
    | .inl field => .inl (.inl field)
    | .inr k => .inr k
  alphabet
    | .inl _ => Equiv.refl Bool
    | .inr k => Equiv.refl (AuxiliaryAlphabet solver k)

private def placeVisit (hasPrevious : Bool) (solver : KhachiyanBinarySolver)
    (streams : Bool → List (Option Bool)) (t : ∀ k, List ((visitMachine hasPrevious solver).Γ k)) :
    ∀ k, List (Alphabet solver k)
  | .inl (.inl field) => t (.inl field)
  | .inl (.inr s) => streams s
  | .inr extra => t (.inr extra)

private theorem visitLayout_read (hasPrevious : Bool) (solver : KhachiyanBinarySolver)
    (streams : Bool → List (Option Bool)) (t : ∀ k, List ((visitMachine hasPrevious solver).Γ k))
    (k : (visitMachine hasPrevious solver).K) :
    placeVisit hasPrevious solver streams t ((visitLayout hasPrevious solver).index k) =
      (t k).map ((visitLayout hasPrevious solver).alphabet k) := by
  change TapeTemplate.Track RateVisitField ⊕ AuxiliaryTrack solver at k
  cases k with
  | inl slot =>
    change t (.inl slot) = (t (.inl slot)).map id
    erw [List.map_id]
  | inr extra =>
    change t (.inr extra) = (t (.inr extra)).map id
    erw [List.map_id]

private theorem visitLayout_write (hasPrevious : Bool) (solver : KhachiyanBinarySolver)
    (streams : Bool → List (Option Bool)) (t : ∀ k, List ((visitMachine hasPrevious solver).Γ k))
    (k : (visitMachine hasPrevious solver).K) (word : List ((visitMachine hasPrevious solver).Γ k)) :
    placeVisit hasPrevious solver streams (Function.update t k word) =
      Function.update (placeVisit hasPrevious solver streams t) ((visitLayout hasPrevious solver).index k)
        (word.map ((visitLayout hasPrevious solver).alphabet k)) := by
  change TapeTemplate.Track RateVisitField ⊕ AuxiliaryTrack solver at k
  funext target
  rcases k with slot | extra <;> rcases target with (slot' | stream) | extra'
  · by_cases h : slot' = slot
    · subst slot'
      simp [placeVisit, visitLayout]
      exact (Function.update_self (Sum.inl slot) word t).trans (List.map_id word).symm
    · have hs : (Sum.inl slot' : TapeTemplate.Track RateVisitField ⊕ AuxiliaryTrack solver) ≠
          .inl slot := fun a => h (Sum.inl.inj a)
      simp [placeVisit, visitLayout, Function.update, h]
      exact dite_eq_right hs
  · simp [placeVisit, visitLayout, Function.update]
  · simp [placeVisit, visitLayout, Function.update]
    rfl
  · simp [placeVisit, visitLayout, Function.update]
    rfl
  · simp [placeVisit, visitLayout, Function.update]
  · by_cases h : extra' = extra
    · subst extra'
      simp [placeVisit, visitLayout]
      exact (Function.update_self (Sum.inr extra) word t).trans (List.map_id word).symm
    · have hs : (Sum.inr extra' : TapeTemplate.Track RateVisitField ⊕ AuxiliaryTrack solver) ≠
          .inr extra := fun a => h (Sum.inr.inj a)
      simp [placeVisit, visitLayout, Function.update, h]
      exact dite_eq_right hs


private theorem loadHandoff_tapes (v : RateReducerVisit) (solver : KhachiyanBinarySolver)
    (streams : Bool → List (Option Bool)) :
    placeLoader solver (fun _ => []) (RateReducerFieldLoader.configuration none v.encodedFields streams []).stk =
      placeVisit v.previous.isSome solver streams (v.visitInitial solver).stk := by
  funext k
  rcases k with (((field | (b | ⟨⟩)) | s) | (solverTrack | ⟨⟩))
  all_goals first | rfl | cases b <;> rfl

abbrev VisitLabel (hasPrevious : Bool) (solver : KhachiyanBinarySolver) :=
  (visitMachine hasPrevious solver).Λ ⊕ (accumulatorMove hasPrevious solver).Λ

abbrev VisitLocal (hasPrevious : Bool) (solver : KhachiyanBinarySolver) :=
  (visitMachine hasPrevious solver).σ × (accumulatorMove hasPrevious solver).σ

abbrev Label (hasPrevious : Bool) (solver : KhachiyanBinarySolver) :=
  RateReducerFieldLoader.Label ⊕ VisitLabel hasPrevious solver

abbrev Local (hasPrevious : Bool) (solver : KhachiyanBinarySolver) :=
  RateReducerFieldLoader.Local × VisitLocal hasPrevious solver

private def afterVisit : Bool → Option RateReducerFieldLoader.Label
  | false => none
  | true => some (.penaltyOne, .clear)

def program (hasPrevious : Bool) (solver : KhachiyanBinarySolver) (resume : Bool) :
    Label hasPrevious solver → TM2.Stmt (Alphabet solver) (Label hasPrevious solver) (Local hasPrevious solver) :=
  SharedTapeCall.program
    (TapeLayout.statement (loaderLayout solver) ∘ RateReducerFieldLoader.machine.m)
    (TapeLayout.statement (visitLayout hasPrevious solver) ∘ accumulatesProgram hasPrevious solver)
    (some (.inl (visitMachine hasPrevious solver).main)) (afterVisit resume)

private def initialVisitState (hasPrevious : Bool) (solver : KhachiyanBinarySolver) :
    VisitLocal hasPrevious solver :=
  ((visitMachine hasPrevious solver).initialState, none)

def initial (hasPrevious : Bool) (solver : KhachiyanBinarySolver)
    (words : RateVisitField → List Bool) (streams : Bool → List (Option Bool)) :
    TM2.Cfg (Alphabet solver) (Label hasPrevious solver) (Local hasPrevious solver) :=
  SharedTapeCall.firstConfig (some (.inl (visitMachine hasPrevious solver).main))
    (initialVisitState hasPrevious solver)
    (TapeLayout.configuration (placeLoader solver (fun _ => []))
      (RateReducerFieldLoader.configuration (some (.penaltyOne, .clear)) words streams []))

def finished (v : RateReducerVisit) (solver : KhachiyanBinarySolver)
    (streams : Bool → List (Option Bool)) (resume : Bool) :
    TM2.Cfg (Alphabet solver) (Label v.previous.isSome solver) (Local v.previous.isSome solver) :=
  SharedTapeCall.secondConfig (afterVisit resume) (none : RateReducerFieldLoader.Local)
    (TapeLayout.configuration (placeVisit v.previous.isSome solver streams)
      (SharedTapeCall.secondConfig none (v.visitFinal solver).var (v.savedConfiguration solver)))

def nextWords (v : RateReducerVisit) : RateVisitField → List Bool :=
  Function.update v.encodedFields .previous (encodeRational v.update)

/-- Returning from a visit re-enters the loader on the remaining frames, with
the updated maximum and the original fixed input fields in place. -/
theorem nextInitial (v : RateReducerVisit) (solver : KhachiyanBinarySolver)
    (streams : Bool → List (Option Bool)) :
    finished v solver streams true = initial v.previous.isSome solver (nextWords v) streams := by
  have hv : (v.visitFinal solver).var = (visitMachine v.previous.isSome solver).initialState := rfl
  change (⟨some (.inl (.penaltyOne, .clear)), (none, (v.visitFinal solver).var, none),
    placeVisit v.previous.isSome solver streams (v.savedConfiguration solver).stk⟩ :
    TM2.Cfg (Alphabet solver) (Label v.previous.isSome solver) (Local v.previous.isSome solver)) =
      ⟨some (.inl (.penaltyOne, .clear)), (none, (visitMachine v.previous.isSome solver).initialState, none),
        placeLoader solver (fun _ => [])
          (RateReducerFieldLoader.configuration (some (.penaltyOne, .clear)) (nextWords v) streams []).stk⟩
  rw [hv]
  congr 1
  funext k
  rcases k with (((field | (b | ⟨⟩)) | s) | (solverTrack | ⟨⟩))
  · by_cases hf : field = .previous
    · subst field
      change (v.savedConfiguration solver).stk (.inl (.inl .previous)) = nextWords v .previous
      rw [v.savedConfiguration_value solver, nextWords, Function.update_self]
    · change (v.savedConfiguration solver).stk (.inl (.inl field)) = nextWords v field
      rw [v.savedConfiguration_field solver field hf, nextWords, Function.update_of_ne hf]
  · cases b <;> rfl
  · rfl
  · rfl
  · exact v.savedConfiguration_solver_empty solver solverTrack
  · rfl

/-- Stage the next framed penalty pair and LP reply, execute the tiny LP, and
leave its updated canonical maximum in the previous-score register. -/
def loadAndVisitInTime (v : RateReducerVisit) (solver : KhachiyanBinarySolver) (resume : Bool)
    (words : RateVisitField → List Bool) (metadataTail replyTail : List (Option Bool)) (B : ℕ) (hB : 7 ≤ B)
    (hOld : ∀ f, (words f).length ≤ B) (h : ∀ f, (v.encodedFields f).length ≤ B)
    (hResult : (encodeRational v.update).length ≤ B)
    (hFields : RateReducerFieldLoader.loadVisitWords words (v.encodedFields .penaltyOne)
      (v.encodedFields .penaltyTwo) (v.encodedFields .reply) = v.encodedFields) :
    let streams := RateReducerFieldLoader.inputStreams
      ((v.encodedFields .penaltyOne).map some ++ none ::
        ((v.encodedFields .penaltyTwo).map some ++ none :: metadataTail))
      ((v.encodedFields .reply).map some ++ none :: replyTail)
    letI := solver.machine.tm.kDecidableEq
    EvalsToInTime (TM2.step (program v.previous.isSome solver resume))
      (initial v.previous.isSome solver words streams)
      (some (finished v solver (RateReducerFieldLoader.inputStreams metadataTail replyTail) resume))
      (232 * B + 284 + solver.prefactor * (B + 13) ^ solver.degree) := by
  letI := solver.machine.tm.kDecidableEq
  let streams := RateReducerFieldLoader.inputStreams metadataTail replyTail
  let loaderTapes := placeLoader solver (fun _ => [])
  let visitTapes := placeVisit v.previous.isSome solver streams
  let entry : VisitLabel v.previous.isSome solver := .inl (visitMachine v.previous.isSome solver).main
  let loader := RateReducerFieldLoader.machine.m
  let visit := accumulatesProgram v.previous.isSome solver
  let loaded := TapeLayout.configuration loaderTapes
    (RateReducerFieldLoader.configuration none v.encodedFields streams [])
  have load := RateReducerFieldLoader.loadVisitInTime words (v.encodedFields .penaltyOne)
    (v.encodedFields .penaltyTwo) (v.encodedFields .reply) metadataTail replyTail
  rw [hFields] at load
  have loadRun := TapeLayout.moveRun (loaderLayout solver) loaderTapes
    (loaderLayout_read solver (fun _ => [])) (loaderLayout_write solver (fun _ => [])) loader load
  have visitRun := TapeLayout.moveRun (visitLayout v.previous.isSome solver) visitTapes
    (visitLayout_read v.previous.isSome solver streams) (visitLayout_write v.previous.isSome solver streams)
    visit (v.visitAndSaveInTime solver B hB h hResult)
  have startVisit :
      TapeLayout.configuration visitTapes
        (SharedTapeCall.firstConfig (some .clear) (none : Option Bool) (v.visitInitial solver)) =
      ⟨some entry, initialVisitState v.previous.isSome solver, loaded.stk⟩ := by
    have hTapes := loadHandoff_tapes v solver streams
    change (⟨some entry, initialVisitState v.previous.isSome solver, visitTapes (v.visitInitial solver).stk⟩ :
      TM2.Cfg (Alphabet solver) (VisitLabel v.previous.isSome solver) (VisitLocal v.previous.isSome solver)) =
      ⟨some entry, initialVisitState v.previous.isSome solver, loaded.stk⟩
    congr 1
    exact hTapes.symm
  erw [startVisit] at visitRun
  have run := SharedTapeCall.thenSharedInTime (TapeLayout.statement (loaderLayout solver) ∘ loader)
    (TapeLayout.statement (visitLayout v.previous.isSome solver) ∘ visit) entry (afterVisit resume)
      (initialVisitState v.previous.isSome solver) (rfl : loaded.l = none) loadRun visitRun
  have h₁ := hOld .penaltyOne
  have h₂ := hOld .penaltyTwo
  have h₃ := hOld .reply
  have h₄ := h .penaltyOne
  have h₅ := h .penaltyTwo
  have h₆ := h .reply
  exact TimedTransducer.enlargeTime run (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerController
