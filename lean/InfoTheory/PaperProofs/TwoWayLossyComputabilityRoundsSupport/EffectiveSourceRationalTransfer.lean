import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceRationalTemplateWords
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTapeTemplate

/-! # Timed encoding directly from the installed source tapes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceRationalTemplate

open StateTransition Turing TimedTransducer

private abbrev Source := SourceFixedStorage.machine
private abbrev Temp := Bool ⊕ Unit

/-- The template's raw fields are aliases for the original source stacks. -/
abbrev sourceIndex {k l : ℕ} (slot : RawField k l) : (Source k l).K :=
  .inr (.inl (.inl slot))

private abbrev DriverCode {k l : ℕ} (t : List (TapeTemplate.Piece (RawField k l))) :=
  LPCallMachine.Statement (Source k l) (fun _ : Temp => Bool)
    (TapeTemplate.Label t.length) TapeTemplate.Local

private def liftCode {k l : ℕ} (t : List (TapeTemplate.Piece (RawField k l))) :
    TapeTemplate.Code (RawField k l) t.length → DriverCode t
  | .push (.inl field) f next => .push (.inl (sourceIndex field)) (fun s => f s.2) (liftCode t next)
  | .push (.inr temp) f next => .push (.inr temp) (fun s => f s.2) (liftCode t next)
  | .peek (.inl field) f next => .peek (.inl (sourceIndex field))
      (fun s x => (s.1, f s.2 x)) (liftCode t next)
  | .peek (.inr temp) f next => .peek (.inr temp) (fun s x => (s.1, f s.2 x)) (liftCode t next)
  | .pop (.inl field) f next => .pop (.inl (sourceIndex field))
      (fun s x => (s.1, f s.2 x)) (liftCode t next)
  | .pop (.inr temp) f next => .pop (.inr temp) (fun s x => (s.1, f s.2 x)) (liftCode t next)
  | .load f next => .load (fun s => (s.1, f s.2)) (liftCode t next)
  | .branch f left right => .branch (fun s => f s.2) (liftCode t left) (liftCode t right)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .halt

private def driver {k l : ℕ} (t : List (TapeTemplate.Piece (RawField k l)))
    (label : TapeTemplate.Label t.length) : DriverCode t :=
  liftCode t ((TapeTemplate.machine t).m label)

/-- Read the original binary input and run the template in place on its
installed source tapes. Its three working tapes are disjoint from the source. -/
def machine {k l : ℕ} (t : List (TapeTemplate.Piece (RawField k l))) : FinTM2 :=
  let src := Source k l
  let emit := TapeTemplate.machine t
  letI := src.kFin
  letI := src.ΛFin
  letI := src.σFin
  letI := src.Γk₀Fin
  letI := emit.ΛFin
  letI := emit.σFin
  { K := src.K ⊕ Temp
    k₀ := .inl src.k₀
    k₁ := .inr (.inr ())
    Γ := LPCallMachine.Alphabet src.Γ (fun _ => Bool)
    Λ := src.Λ ⊕ TapeTemplate.Label t.length
    main := .inl src.main
    σ := src.σ × TapeTemplate.Local
    initialState := (src.initialState, emit.initialState)
    m := LPCallMachine.program src emit.main (driver t) }

private def withFields {k l : ℕ} (base : ∀ i : (Source k l).K, List ((Source k l).Γ i))
    (fields : RawField k l → List Bool) : ∀ i : (Source k l).K, List ((Source k l).Γ i)
  | .inl i => base (.inl i)
  | .inr (.inl (.inl j)) => fields j
  | .inr (.inl (.inr b)) => base (.inr (.inl (.inr b)))
  | .inr (.inr u) => base (.inr (.inr u))

private def liftTapes {k l : ℕ} (base : ∀ i : (Source k l).K, List ((Source k l).Γ i))
    (ts : TapeTemplate.Track (RawField k l) → List Bool) :
    ∀ i, List (LPCallMachine.Alphabet (Source k l).Γ (fun _ : Temp => Bool) i) :=
  LPCallMachine.joinTapes (withFields base (fun j => ts (.inl j))) (fun j => ts (.inr j))

@[simp] private theorem liftTapes_raw {k l : ℕ} (base : ∀ i, List ((Source k l).Γ i))
    (ts : TapeTemplate.Track (RawField k l) → List Bool) (j : RawField k l) :
    liftTapes base ts (.inl (sourceIndex j)) = ts (.inl j) := rfl

@[simp] private theorem liftTapes_temp {k l : ℕ} (base : ∀ i, List ((Source k l).Γ i))
    (ts : TapeTemplate.Track (RawField k l) → List Bool) (j : Temp) :
    liftTapes base ts (.inr j) = ts (.inr j) := rfl

private theorem liftTapes_update_raw {k l : ℕ} (base : ∀ i, List ((Source k l).Γ i))
    (ts : TapeTemplate.Track (RawField k l) → List Bool) (j : RawField k l) (bits : List Bool) :
    Function.update (liftTapes base ts) (.inl (sourceIndex j)) bits =
      liftTapes base (Function.update ts (.inl j) bits) := by
  have noMatch {a : (Source k l).K} (ha : a ≠ sourceIndex j) :
      (Sum.inl a : (Source k l).K ⊕ Temp) ≠ .inl (sourceIndex j) :=
    fun h => ha (Sum.inl.inj h)
  funext i
  rcases i with (state | ((slot | extra) | u)) | temp
  · exact Function.update_of_ne (noMatch Sum.inl_ne_inr) _ _
  · by_cases h : slot = j
    · subst slot
      exact (Function.update_self (.inl (sourceIndex j)) bits (liftTapes base ts)).trans
        (Function.update_self (.inl j) bits ts).symm
    · have hslot : (Sum.inr (.inl (.inl slot)) : (Source k l).K) ≠ sourceIndex j :=
        fun he => h (Sum.inl.inj (Sum.inl.inj (Sum.inr.inj he)))
      exact (Function.update_of_ne (noMatch hslot) bits (liftTapes base ts)).trans
        (Function.update_of_ne (fun he => h (Sum.inl.inj he)) bits ts).symm
  · have hslot : (Sum.inr (.inl (.inr extra)) : (Source k l).K) ≠ sourceIndex j :=
      fun he => Sum.inr_ne_inl (Sum.inl.inj (Sum.inr.inj he))
    exact Function.update_of_ne (noMatch hslot) _ _
  · have hslot : (Sum.inr (.inr u) : (Source k l).K) ≠ sourceIndex j :=
      fun he => Sum.inr_ne_inl (Sum.inr.inj he)
    exact Function.update_of_ne (noMatch hslot) _ _
  · have h : (Sum.inr temp : (Source k l).K ⊕ Temp) ≠ .inl (sourceIndex j) := Sum.inr_ne_inl
    have h' : (Sum.inr temp : TapeTemplate.Track (RawField k l)) ≠ .inl j := Sum.inr_ne_inl
    exact (Function.update_of_ne h bits (liftTapes base ts)).trans
      (Function.update_of_ne h' bits ts).symm

private theorem liftTapes_update_temp {k l : ℕ} (base : ∀ i, List ((Source k l).Γ i))
    (ts : TapeTemplate.Track (RawField k l) → List Bool) (j : Temp) (bits : List Bool) :
    Function.update (liftTapes base ts) (.inr j) bits =
      liftTapes base (Function.update ts (.inr j) bits) := by
  funext i
  rcases i with (state | ((slot | extra) | u)) | temp
  · simp [Function.update, liftTapes, LPCallMachine.joinTapes, withFields]
  · rfl
  · simp [Function.update, liftTapes, LPCallMachine.joinTapes, withFields]
  · simp [Function.update, liftTapes, LPCallMachine.joinTapes, withFields]
  · by_cases h : temp = j
    · subst temp
      simp [Function.update, liftTapes, LPCallMachine.joinTapes]
    · simp [Function.update, liftTapes, LPCallMachine.joinTapes, h]

private def liftConfig {k l : ℕ} {t : List (TapeTemplate.Piece (RawField k l))}
    (source : (Source k l).Cfg) (cfg : (TapeTemplate.machine t).Cfg) : (machine t).Cfg where
  l := cfg.l.map Sum.inr
  var := (source.var, cfg.var)
  stk := liftTapes source.stk cfg.stk

private theorem liftStepAux {k l : ℕ} (t : List (TapeTemplate.Piece (RawField k l)))
    (stmt : TapeTemplate.Code (RawField k l) t.length) (source : (Source k l).Cfg)
    (state : TapeTemplate.Local) (ts : TapeTemplate.Track (RawField k l) → List Bool) :
    TM2.stepAux (liftCode t stmt) (source.var, state) (liftTapes source.stk ts) =
      liftConfig (t := t) source (TM2.stepAux stmt state ts) := by
  induction stmt generalizing state ts with
  | push i f next ih =>
    cases i with
    | inl field =>
      change TM2.stepAux (liftCode t next) (source.var, state)
        (Function.update (liftTapes source.stk ts) (.inl (sourceIndex field))
          (f state :: ts (.inl field))) =
        liftConfig (t := t) source
          (TM2.stepAux next state (Function.update ts (.inl field) (f state :: ts (.inl field))))
      exact (congrArg (TM2.stepAux (liftCode t next) (source.var, state))
        (liftTapes_update_raw source.stk ts field _)).trans (ih _ _)
    | inr temp =>
      change TM2.stepAux (liftCode t next) (source.var, state)
        (Function.update (liftTapes source.stk ts) (.inr temp) (f state :: ts (.inr temp))) =
        liftConfig (t := t) source
          (TM2.stepAux next state (Function.update ts (.inr temp) (f state :: ts (.inr temp))))
      rw [liftTapes_update_temp]
      exact ih _ _
  | peek i f next ih =>
    cases i <;> exact ih _ _
  | pop i f next ih =>
    cases i with
    | inl field =>
      change TM2.stepAux (liftCode t next) (source.var, f state (ts (.inl field)).head?)
        (Function.update (liftTapes source.stk ts) (.inl (sourceIndex field)) (ts (.inl field)).tail) =
        liftConfig (t := t) source
          (TM2.stepAux next (f state (ts (.inl field)).head?)
            (Function.update ts (.inl field) (ts (.inl field)).tail))
      exact (congrArg (TM2.stepAux (liftCode t next) (source.var, f state (ts (.inl field)).head?))
        (liftTapes_update_raw source.stk ts field _)).trans (ih _ _)
    | inr temp =>
      change TM2.stepAux (liftCode t next) (source.var, f state (ts (.inr temp)).head?)
        (Function.update (liftTapes source.stk ts) (.inr temp) (ts (.inr temp)).tail) =
        liftConfig (t := t) source
          (TM2.stepAux next (f state (ts (.inr temp)).head?)
            (Function.update ts (.inr temp) (ts (.inr temp)).tail))
      rw [liftTapes_update_temp]
      exact ih _ _
  | load f next ih => exact ih _ _
  | branch f left right ihl ihr =>
    cases h : f state <;> simp [liftCode, TM2.stepAux, h, ihl, ihr] <;> rfl
  | goto f => rfl
  | halt => rfl

private theorem liftStep {k l : ℕ} {t : List (TapeTemplate.Piece (RawField k l))}
    (source : (Source k l).Cfg) {a b : (TapeTemplate.machine t).Cfg}
    (h : (TapeTemplate.machine t).step a = some b) :
    (machine t).step (liftConfig (t := t) source a) = some (liftConfig (t := t) source b) := by
  rcases a with ⟨label, state, ts⟩
  cases label with
  | none => simp at h
  | some label =>
    have hb : TM2.stepAux ((TapeTemplate.machine t).m label) state ts = b := Option.some.inj h
    subst b
    exact congrArg some (liftStepAux t _ source state ts)

/-- View the source template machine as a binary transducer. -/
def auxiliary {k l : ℕ} (t : List (TapeTemplate.Piece (RawField k l))) :
    TM2ComputableAux Bool Bool where
  tm := machine t
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

/-- Every stack used to prepare and emit source fields has a finite alphabet. -/
theorem finiteAlphabet {k l : ℕ} (t : List (TapeTemplate.Piece (RawField k l)))
    (index : (machine t).K) : Finite ((machine t).Γ index) := by
  rcases index with index | temp
  · exact TimedTransducer.compose_finiteAlphabet SourceFieldMachine.auxiliary
      (SourceFieldDistribution.auxiliary (SourceFixedStorage.fieldCount k l))
      SourceFieldMachine.finiteAlphabet
      (SourceFieldDistribution.finiteAlphabet (SourceFixedStorage.fieldCount k l)) index
  · exact inferInstanceAs (Finite Bool)

/-- Configuration after source installation, with three empty work tapes
for any fixed template over the original source fields. -/
def prepareTemplate (I : RationalTwoWayInput) (t : List (TapeTemplate.Piece (RawField I.k I.l))) :
    (machine t).Cfg :=
  LPCallMachine.configuration (TapeTemplate.machine t).main (SourceFixedStorage.installed I)
    (TapeTemplate.machine t).initialState (fun _ => [])

private theorem lift_initial (I : RationalTwoWayInput) (t : List (TapeTemplate.Piece (RawField I.k I.l))) :
    liftConfig (t := t) (SourceFixedStorage.installed I)
      (TapeTemplate.initial t (words I)) = prepareTemplate I t := by
  unfold liftConfig prepareTemplate LPCallMachine.configuration liftTapes
  congr 1
  funext j
  rcases j with (p | ((slot | flag) | u)) | (tmp | v)
  · rfl
  · rfl
  · rfl
  · rfl
  · cases tmp <;> rfl
  · rfl

/-- A halted template run leaves the emitted word and all original source fields. -/
def finishedTemplate (I : RationalTwoWayInput) (t : List (TapeTemplate.Piece (RawField I.k I.l)))
    (out : List Bool) : (machine t).Cfg :=
  liftConfig (t := t) (SourceFixedStorage.installed I) (TapeTemplate.finished t (words I) out)

@[simp] theorem finishedTemplate_label (I : RationalTwoWayInput)
    (t : List (TapeTemplate.Piece (RawField I.k I.l))) (out : List Bool) :
    (finishedTemplate I t out).l = none := rfl

@[simp] theorem finishedTemplate_state (I : RationalTwoWayInput)
    (t : List (TapeTemplate.Piece (RawField I.k I.l))) (out : List Bool) :
    (finishedTemplate I t out).var = (machine t).initialState := rfl

@[simp] theorem finishedTemplate_output (I : RationalTwoWayInput)
    (t : List (TapeTemplate.Piece (RawField I.k I.l))) (out : List Bool) :
    (finishedTemplate I t out).stk (machine t).k₁ = out := rfl

@[simp] theorem finishedTemplate_source (I : RationalTwoWayInput)
    (t : List (TapeTemplate.Piece (RawField I.k I.l))) (out : List Bool) (slot : RawField I.k I.l) :
    (finishedTemplate I t out).stk (.inl (sourceIndex slot)) =
      (SourceFixedStorage.installed I).stk (sourceIndex slot) := rfl

/-- Execute a fixed template in place on the original source fields. -/
def emitInstalledTemplateInTime (I : RationalTwoWayInput)
    (t : List (TapeTemplate.Piece (RawField I.k I.l))) :
    EvalsToInTime (machine t).step (prepareTemplate I t)
      (some (finishedTemplate I t (TapeTemplate.output t (words I)))) (TapeTemplate.stepBound t (words I)) := by
  have h := transportRun (liftConfig (t := t) (SourceFixedStorage.installed I))
    (fun h => liftStep (SourceFixedStorage.installed I) h) (TapeTemplate.outputsInTime t (words I))
  rw [lift_initial] at h
  exact h

/-- Configuration with the source fields installed for a one-field encoding. -/
def prepare (I : RationalTwoWayInput) (i : RationalField I.k I.l) : (machine (template i)).Cfg :=
  prepareTemplate I (template i)

/-- Final encoder configuration with the canonical rational word and all
original source words available on their respective stacks. -/
def installedEncoded (I : RationalTwoWayInput) (i : RationalField I.k I.l) : (machine (template i)).Cfg :=
  finishedTemplate I (template i) (encodeRational (fieldValue I i))

@[simp] theorem installedEncoded_output (I : RationalTwoWayInput) (i : RationalField I.k I.l) :
    (installedEncoded I i).stk (machine (template i)).k₁ = encodeRational (fieldValue I i) := rfl

@[simp] theorem installedEncoded_source (I : RationalTwoWayInput) (i : RationalField I.k I.l)
    (slot : RawField I.k I.l) :
    (installedEncoded I i).stk (.inl (sourceIndex slot)) =
      (SourceFixedStorage.installed I).stk (sourceIndex slot) := rfl

/-- Encode one original rational field in place on the source machine's stacks. -/
def encodeInstalledInTime (I : RationalTwoWayInput) (i : RationalField I.k I.l) :
    EvalsToInTime (machine (template i)).step (prepare I i) (some (installedEncoded I i))
      (3 * (encodeRational (fieldValue I i)).length + 17) := by
  have h := emitInstalledTemplateInTime I (template i)
  rw [template_output] at h
  have hTime := TapeTemplate.stepBound_le (template i) (words I)
  rw [template_output] at hTime
  apply enlargeTime h (hTime.trans ?_)
  simp only [template, List.length_cons, List.length_nil]
  omega

private theorem initial_eq {k l : ℕ} (t : List (TapeTemplate.Piece (RawField k l))) (input : List Bool) :
    initList (machine t) input =
      LPCallMachine.configuration (TapeTemplate.machine t).main (initList (Source k l) input)
        (TapeTemplate.machine t).initialState (fun _ => []) := by
  simp only [initList, machine, LPCallMachine.configuration]
  congr 1
  funext i
  rcases i with j | temp
  · by_cases h : j = (Source k l).k₀
    · subst j
      simp [LPCallMachine.joinTapes]
      rfl
    · have h' : (Sum.inl j : (Source k l).K ⊕ Temp) ≠ .inl (Source k l).k₀ :=
        fun he => h (Sum.inl.inj he)
      simp [h, h', LPCallMachine.joinTapes]
  · simp [LPCallMachine.joinTapes]

set_option maxHeartbeats 600000 in
/-- Install the original source once, then emit the template without clearing
any source field. -/
def emitSourceTemplateInTime (I : RationalTwoWayInput)
    (t : List (TapeTemplate.Piece (RawField I.k I.l))) :
    EvalsToInTime (machine t).step (initList (machine t) I.binaryEncoding)
      (some (finishedTemplate I t (TapeTemplate.output t (words I))))
      (13 * I.binaryEncoding.length + 7 + TapeTemplate.stepBound t (words I)) := by
  have initRun := LPCallMachine.reachInTime (Source I.k I.l) (TapeTemplate.machine t).main
    (driver t) (TapeTemplate.machine t).initialState (fun _ => [])
    (initList (Source I.k I.l) I.binaryEncoding) (SourceFixedStorage.installed I)
    (SourceFixedStorage.installSourceInTime I)
  have hStart : EvalsToInTime (machine t).step (initList (machine t) I.binaryEncoding)
      (some (prepareTemplate I t)) (13 * I.binaryEncoding.length + 7) := by
    rw [initial_eq]
    exact initRun
  exact thenRun hStart (emitInstalledTemplateInTime I t)

set_option maxHeartbeats 600000 in
/-- Start from the original input tape and produce the selected canonical
rational word in linear time, leaving every source slot installed. -/
def encodeSourceWordInTime (I : RationalTwoWayInput) (i : RationalField I.k I.l) :
    EvalsToInTime (machine (template i)).step (initList (machine (template i)) I.binaryEncoding)
      (some (installedEncoded I i)) (16 * I.binaryEncoding.length + 24) := by
  have h := emitSourceTemplateInTime I (template i)
  rw [template_output] at h
  have hWord := fieldValue_word_length I i
  have hTime := TapeTemplate.stepBound_le (template i) (words I)
  rw [template_output] at hTime
  have hPieces : (template i).length = 5 := rfl
  rw [hPieces] at hTime
  exact enlargeTime h (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceRationalTemplate
