import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyReduce
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerRouting
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerMetadata

/-! # Load the checked scalar frame into the actual reducer registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyScalarLoad

open StateTransition Turing TimedTransducer RationalRegisters RateReducerController

abbrev Track (solver : KhachiyanBinarySolver) := RateReducerController.Track solver ⊕ RateReducerMachine.Track

abbrev Alphabet (solver : KhachiyanBinarySolver) :=
  LPCallMachine.Alphabet (RateReducerController.Alphabet solver) RateReducerMachine.Alphabet

instance (solver : KhachiyanBinarySolver) : DecidableEq (Track solver) :=
  @instDecidableEqSum _ _ (seededMachine solver).kDecidableEq inferInstance

abbrev fieldTape (solver : KhachiyanBinarySolver) (f : RateVisitField) : Track solver :=
  .inl (.inl (.inl (.inl f)))

abbrev scalarTape (solver : KhachiyanBinarySolver) : Track solver := .inr .replies

abbrev streamTape (solver : KhachiyanBinarySolver) (b : Bool) : Track solver := .inl (.inl (.inr b))

abbrev outputTape (solver : KhachiyanBinarySolver) : Track solver := .inl (seededMachine solver).k₁

def localMemory (solver : KhachiyanBinarySolver) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) : ∀ t, List (RateReducerController.Alphabet solver t)
  | .inl (.inl (.inl f)) => words f
  | .inl (.inr b) => streams b
  | _ => []

def memory (solver : KhachiyanBinarySolver) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scalars : List (Option Bool)) : ∀ t, List (Alphabet solver t) :=
  LPCallMachine.joinTapes (localMemory solver words streams)
    (fun t => match t with | .replies => scalars | _ => [])

theorem localMemory_eq (solver : KhachiyanBinarySolver) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) :
    localMemory solver words streams = (initial false solver words streams).stk := by
  funext j
  rcases j with ((f | (b | ⟨⟩)) | b) | t
  · rfl
  · cases b <;> rfl
  · rfl
  · rfl
  · rfl

private def routingTape (solver : KhachiyanBinarySolver) (f : RateVisitField) : RateReducerMachine.Track → Track solver
  | .word => fieldTape solver f
  | t => .inr t

private def routingWire (solver : KhachiyanBinarySolver) (f : RateVisitField) :
    RoutineTapeEmbedding.Layout RateReducerMachine.Alphabet (Alphabet solver) where
  tape := ⟨routingTape solver f, by intro x y h; cases x <;> cases y <;> first | rfl | cases h⟩
  alphabet t := by cases t <;> exact Equiv.refl _

private def readRoutine : Routine RateReducerMachine.Alphabet where
  Label := RateReducerMachine.Phase
  State := RateReducerMachine.Local
  entry := .readFrame
  initialState := none
  finalState := none
  code := RateReducerMachine.program

private def readMemory (frame : List (Option Bool)) (word : List Bool) :
    ∀ t, List (RateReducerMachine.Alphabet t)
  | .replies => frame
  | .word => word
  | _ => []

private def readInTime (word : List Bool) (tail : List (Option Bool)) :
    readRoutine.Runs (readMemory (word.map some ++ none :: tail) []) (readMemory tail word)
      (2 * word.length + 3) := by
  let ready := RateReducerMachine.configuration .wordReady [] [] [] tail [] word
  let first := RateReducerMachine.configuration .readFrame [] [] [] (word.map some ++ none :: tail) [] []
  have startTapes : first.stk = readMemory (word.map some ++ none :: tail) [] := by
    funext t
    cases t <;> rfl
  have finishTapes : ready.stk = readMemory tail word := by
    funext t
    cases t <;> rfl
  have startEq : first = readRoutine.initial (readMemory (word.map some ++ none :: tail) []) :=
    congrArg (fun s => (⟨some .readFrame, none, s⟩ : RateReducerMachine.machine.Cfg)) startTapes
  have lastStep : RateReducerMachine.machine.step ready =
      some (⟨none, none, ready.stk⟩ : RateReducerMachine.machine.Cfg) := rfl
  have endEq : (⟨none, none, ready.stk⟩ : RateReducerMachine.machine.Cfg) =
      readRoutine.final (readMemory tail word) :=
    congrArg (fun s => (⟨none, none, s⟩ : RateReducerMachine.machine.Cfg)) finishTapes
  have openRun : EvalsToInTime RateReducerMachine.machine.step first (some ready) (2 * word.length + 2) :=
    RateReducerMachine.readReplyWordInTime [] word tail
  have complete := thenRun openRun (oneStep lastStep)
  rw [startEq, endEq] at complete
  exact complete

private theorem readStart (solver : KhachiyanBinarySolver) (f : RateVisitField)
    (words : RateVisitField → List Bool) (streams : Bool → List (Option Bool)) (input : List (Option Bool))
    (empty : words f = []) :
    RoutineTapeEmbedding.tapes (routingWire solver f) (memory solver words streams input)
      (readMemory input []) = memory solver words streams input := by
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  intro t
  cases t <;> first | exact (List.map_id _).symm | exact empty

private theorem readFinish (solver : KhachiyanBinarySolver) (f : RateVisitField)
    (words : RateVisitField → List Bool) (streams : Bool → List (Option Bool)) (input tail : List (Option Bool))
    (word : List Bool) :
    RoutineTapeEmbedding.tapes (routingWire solver f) (memory solver words streams input)
      (readMemory tail word) = memory solver (Function.update words f word) streams tail := by
  funext j
  by_cases inside : ∃ t, (routingWire solver f).tape t = j
  · obtain ⟨t, rfl⟩ := inside
    rw [RoutineTapeEmbedding.tapes_at]
    cases t <;> first | exact List.map_id _ | exact (List.map_id _).trans (Function.update_self f word words).symm
  · rw [RoutineTapeEmbedding.tapes_other _ _ _ inside]
    rcases j with (((g | p) | b) | t) | t
    · have h : g ≠ f := by
        intro h
        subst g
        exact inside ⟨.word, rfl⟩
      exact (Function.update_of_ne h word words).symm
    · rfl
    · rfl
    · rfl
    · cases t <;> first | rfl | exact (inside ⟨.replies, rfl⟩).elim

private def readField (solver : KhachiyanBinarySolver) (f : RateVisitField) : Routine (Alphabet solver) :=
  RoutineTapeEmbedding.routine (routingWire solver f) readRoutine

private noncomputable def readFieldInTime (solver : KhachiyanBinarySolver) (f : RateVisitField)
    (words : RateVisitField → List Bool) (streams : Bool → List (Option Bool)) (word : List Bool)
    (tail : List (Option Bool)) (empty : words f = []) :
    (readField solver f).Runs (memory solver words streams (word.map some ++ none :: tail))
      (memory solver (Function.update words f word) streams tail) (2 * word.length + 3) := by
  have h := RoutineTapeEmbedding.inTime (routingWire solver f) readRoutine
    (memory solver words streams (word.map some ++ none :: tail)) (readInTime word tail)
  rw [readStart _ _ _ _ _ empty, readFinish] at h
  exact h

private def zeroFields : List RateVisitField := [.penaltyOne, .penaltyTwo, .reply, .previous]

private def zeroWords (f : RateVisitField) : List Bool := if f ∈ zeroFields then encodeRational 0 else []

private abbrev Literal (solver : KhachiyanBinarySolver) := TM2.Stmt (Alphabet solver) Unit Unit

private def pushWord (solver : KhachiyanBinarySolver) (f : RateVisitField) :
    List Bool → Literal solver → Literal solver
  | [], tail => tail
  | bit :: word, tail => pushWord solver f word (.push (fieldTape solver f) (fun _ => bit) tail)

private theorem pushWord_effect (solver : KhachiyanBinarySolver) (f : RateVisitField) (word : List Bool)
    (tail : Literal solver) (base : ∀ t, List (Alphabet solver t)) :
    TM2.stepAux (pushWord solver f word tail) () base =
      TM2.stepAux tail () (Function.update base (fieldTape solver f) (word ++ base (fieldTape solver f))) := by
  induction word generalizing tail with
  | nil => rw [pushWord, List.nil_append, Function.update_eq_self]
  | cons b tailWord ih =>
    rw [pushWord, ih]
    simp only [TM2.stepAux.eq_1, Function.update_self, Function.update_idem, List.cons_append]

private theorem memory_update (solver : KhachiyanBinarySolver) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (frame : List (Option Bool)) (f : RateVisitField)
    (bits : List Bool) :
    Function.update (memory solver words streams frame) (fieldTape solver f) bits =
      memory solver (Function.update words f bits) streams frame := by
  funext j
  rcases j with (((g | x) | b) | t) | t
  · by_cases eq : g = f
    · subst g
      simp [memory, localMemory, LPCallMachine.joinTapes]
    · have h : (.inl (.inl (.inl (.inl g))) : Track solver) ≠ fieldTape solver f :=
        fun h => eq (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h))))
      rw [Function.update_of_ne h]
      exact (Function.update_of_ne eq bits words).symm
  · rw [Function.update_of_ne (by intro h; cases h)]
    rfl
  · rw [Function.update_of_ne (by intro h; cases h)]
    rfl
  · rw [Function.update_of_ne (by intro h; cases h)]
    rfl
  · rw [Function.update_of_ne Sum.inr_ne_inl]
    rfl

private def zeroRoutine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver) where
  Label := Unit
  State := Unit
  entry := ()
  initialState := ()
  finalState := ()
  code _ := zeroFields.foldr (fun f tail => pushWord solver f (encodeRational 0) tail) .halt

private def zeroInTime (solver : KhachiyanBinarySolver) (streams : Bool → List (Option Bool))
    (frame : List (Option Bool)) :
    (zeroRoutine solver).Runs (memory solver (fun _ => []) streams frame) (memory solver zeroWords streams frame) 1 := by
  apply oneStep
  change some (TM2.stepAux ((zeroRoutine solver).code ()) () (memory solver (fun _ => []) streams frame)) =
    some ((zeroRoutine solver).final (memory solver zeroWords streams frame))
  simp only [zeroRoutine, zeroFields, List.foldr_cons, List.foldr_nil, pushWord_effect, memory_update,
    TM2.stepAux.eq_7, Routine.final]
  apply congrArg some
  apply congrArg (fun storage => (⟨none, (), storage⟩ : TM2.Cfg (Alphabet solver) Unit Unit))
  apply congrArg (fun words => memory solver words streams frame)
  funext f
  cases f <;> rfl

private def scalarFields : List RateVisitField := [.multiplier, .cutSet, .targetOne, .targetTwo]

private noncomputable def scheduleInTime (solver : KhachiyanBinarySolver) (fs : List RateVisitField)
    (values words : RateVisitField → List Bool) (streams : Bool → List (Option Bool))
    (different : fs.Nodup) (empty : ∀ f ∈ fs, words f = []) :
    (Routine.sequence (readField solver) fs).Runs
      (memory solver words streams (frameLPBitLists (fs.map values)))
      (memory solver (fs.foldl (fun w f => Function.update w f (values f)) words) streams [])
      ((fs.map (fun f => 2 * (values f).length + 3)).sum + 1) := by
  induction fs generalizing words with
  | nil => exact Routine.idleInTime _
  | cons f tail ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp different
    have freshTail : ∀ g ∈ tail, Function.update words f (values f) g = [] := by
      intro g hg
      have hgf : g ≠ f := by
        intro eq
        subst g
        exact fresh hg
      rw [Function.update_of_ne hgf]
      exact empty g (List.mem_cons_of_mem _ hg)
    have first := readFieldInTime solver f words streams (values f) (frameLPBitLists (tail.map values))
      (empty f List.mem_cons_self)
    have rest := ih (Function.update words f (values f)) distinct freshTail
    simpa only [Routine.sequence, List.foldl_cons, List.map_cons, List.sum_cons, Nat.add_assoc,
      frameLPBitLists, List.flatMap_cons, List.append_assoc, List.singleton_append] using
      Routine.followedByInTime _ _ first rest

abbrev words (I : RationalTwoWayInput) :=
  preparedWords (RateReplyReduce.multiplier I) (RateReplyReduce.cutSet I) I.interiorBudget

def scalarLoadRoutine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver) :=
  (zeroRoutine solver).followedBy (Routine.sequence (readField solver) scalarFields)

def time (I : RationalTwoWayInput) : ℕ := 1 + ((scalarFields.map (fun f => 2 * (words I f).length + 3)).sum + 1)

theorem time_le (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] {H : ℕ} (h : RateReplyReduce.Height solver I H) :
    time I ≤ 8 * (4 * H + 7) + 14 := by
  have width {q : ℚ} (hq : BernsteinRatHeight q H) : (encodeRational q).length ≤ 4 * H + 7 := by
    simpa only [encodeRational_length, bernsteinRatBitLength] using hq.bitLength_le
  have hK := width h.multiplier
  have hCP := width h.cutSet
  have hD₁ := width h.firstTarget
  have hD₂ := width h.secondTarget
  simp only [time, scalarFields, words, preparedWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

noncomputable def loadInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (streams : Bool → List (Option Bool)) :
    (scalarLoadRoutine solver).Runs (memory solver (fun _ => []) streams I.reducerScalarFrame)
      (memory solver (words I) streams []) (time I) := by
  have hEmpty : ∀ f ∈ scalarFields, zeroWords f = [] := by
    intro f hf
    cases f <;> simp_all [scalarFields, zeroWords, zeroFields]
  have hSource : frameLPBitLists (scalarFields.map (words I)) = I.reducerScalarFrame := by
    change _ = frameLPBitLists I.reducerScalarWords
    rw [I.reducerScalarWords_exact]
    rfl
  have hResult : scalarFields.foldl (fun w f => Function.update w f (words I f)) zeroWords = words I := by
    funext f
    cases f <;> rfl
  have h := scheduleInTime solver scalarFields (words I) zeroWords streams (by decide) hEmpty
  rw [hSource, hResult] at h
  exact Routine.followedByInTime _ _ (zeroInTime solver streams I.reducerScalarFrame) h

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyScalarLoad
