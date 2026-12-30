import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTapeTemplateWords
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveTransducerComposition

/-! # Timed binary template emission with preserved field tapes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TapeTemplate

open StateTransition Turing TimedTransducer

abbrev Track (Field : Type) := Field ⊕ (Bool ⊕ Unit)

abbrev scratchTape {Field : Type} : Track Field := .inr (.inl false)
abbrev backwardTape {Field : Type} : Track Field := .inr (.inl true)
abbrev outputTape {Field : Type} : Track Field := .inr (.inr ())

inductive Phase where
  | begin | read | restore | emit
  deriving DecidableEq

instance : Fintype Phase := ⟨{.begin, .read, .restore, .emit}, by intro p; cases p <;> simp⟩

abbrev Label (n : ℕ) := Fin (n + 1) × Phase
abbrev Local := Option Bool × Bool
abbrev Code (Field : Type) (n : ℕ) := TM2.Stmt (fun _ : Track Field => Bool) (Label n) Local

private def go {Field : Type} {n : ℕ} (i : Fin (n + 1)) (phase : Phase) : Code Field n :=
  .load (fun _ => (none, false)) (.goto (fun _ => (i, phase)))

private def advance {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨min (i.val + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩

private def pushBits {Field : Type} {n : ℕ} : List Bool → Code Field n → Code Field n
  | [], next => next
  | bit :: bits, next => .push backwardTape (fun _ => bit) (pushBits bits next)

private def copiedBit : CopyMode → Bool → Bool
  | .raw | .negated => id
  | .lengthPrefix => fun _ => true

private def copySuffix : CopyMode → List Bool
  | .raw | .negated => []
  | .lengthPrefix => [false]

private def beginCopy {Field : Type} {n : ℕ} (i : Fin (n + 1)) (field : Field) : CopyMode → Code Field n
  | .raw | .lengthPrefix => go i .read
  | .negated => .pop (.inl field) (fun _ bit => (bit, false))
      (.peek (.inl field) (fun state next => (state.1, next.getD false))
        (.branch (fun state => state.1.isNone) (go i .read)
          (.push scratchTape (fun state => state.1.getD false)
            (.push backwardTape (fun state => (state.1.getD false).xor state.2) (go i .read)))))

private def commands {Field : Type} (template : List (Piece Field)) : Label template.length → Code Field template.length
  | (i, .begin) =>
      match template[i.val]? with
      | none => go i .emit
      | some (.literal bits) => pushBits bits (go (advance i) .begin)
      | some (.field field mode) => beginCopy i field mode
  | (i, .read) =>
      match template[i.val]? with
      | some (.field field mode) => .pop (.inl field) (fun _ bit => (bit, false))
          (.branch (fun state => state.1.isNone) (pushBits (copySuffix mode) (go i .restore))
            (.push scratchTape (fun state => state.1.getD false)
              (.push backwardTape (fun state => copiedBit mode (state.1.getD false)) (go i .read))))
      | _ => .halt
  | (i, .restore) =>
      match template[i.val]? with
      | some (.field field _) => .pop scratchTape (fun _ bit => (bit, false))
          (.branch (fun state => state.1.isNone) (go (advance i) .begin)
            (.push (.inl field) (fun state => state.1.getD false) (go i .restore)))
      | _ => .halt
  | (i, .emit) => .pop backwardTape (fun _ bit => (bit, false))
      (.branch (fun state => state.1.isNone) (.load (fun _ => (none, false)) .halt)
        (.push outputTape (fun state => state.1.getD false) (go i .emit)))

/-- The machine starts with its variable field tapes already loaded. Its program is fixed
by the template, while the copied words may have arbitrary lengths. -/
def machine {Field : Type} [DecidableEq Field] [Fintype Field] (template : List (Piece Field)) : FinTM2 where
  K := Track Field
  k₀ := outputTape
  k₁ := outputTape
  Γ := fun _ => Bool
  Λ := Label template.length
  main := (⟨0, Nat.zero_lt_succ _⟩, .begin)
  σ := Local
  initialState := (none, false)
  m := commands template

/-- Every used tape has a binary alphabet. -/
theorem finiteAlphabet {Field : Type} [DecidableEq Field] [Fintype Field]
    (template : List (Piece Field)) (k : (machine template).K) : Finite ((machine template).Γ k) :=
  inferInstanceAs (Finite Bool)

private def tape {Field : Type} (words : Field → List Bool) (scratch backward out : List Bool) :
    Track Field → List Bool
  | .inl field => words field
  | .inr (.inl false) => scratch
  | .inr (.inl true) => backward
  | .inr (.inr _) => out

private def cfg {Field : Type} [DecidableEq Field] [Fintype Field] (template : List (Piece Field))
    (i : Fin (template.length + 1)) (phase : Phase) (words : Field → List Bool)
    (scratch backward out : List Bool) : (machine template).Cfg where
  l := some (i, phase)
  var := (none, false)
  stk := tape words scratch backward out

/-- The initial configuration for emitting from already loaded field words. -/
def initial {Field : Type} [DecidableEq Field] [Fintype Field] (template : List (Piece Field))
    (words : Field → List Bool) : (machine template).Cfg :=
  cfg template ⟨0, Nat.zero_lt_succ _⟩ .begin words [] [] []

/-- A halted emitter preserves all field tapes and clears both temporary tapes. -/
def finished {Field : Type} [DecidableEq Field] [Fintype Field] (template : List (Piece Field))
    (words : Field → List Bool) (out : List Bool) : (machine template).Cfg where
  l := none
  var := (none, false)
  stk := tape words [] [] out

@[simp] theorem initial_field {Field : Type} [DecidableEq Field] [Fintype Field] (template : List (Piece Field))
    (words : Field → List Bool) (field : Field) : (initial template words).stk (.inl field) = words field := rfl

@[simp] theorem finished_field {Field : Type} [DecidableEq Field] [Fintype Field] (template : List (Piece Field))
    (words : Field → List Bool) (out : List Bool) (field : Field) :
    (finished template words out).stk (.inl field) = words field := rfl

@[simp] theorem finished_output {Field : Type} [DecidableEq Field] [Fintype Field] (template : List (Piece Field))
    (words : Field → List Bool) (out : List Bool) : (finished template words out).stk outputTape = out := rfl

private theorem pushBits_effect {Field : Type} [DecidableEq Field] {n : ℕ} (bits : List Bool)
    (next : Code Field n) (state : Local) (storage : Track Field → List Bool) :
    TM2.stepAux (pushBits bits next) state storage =
      TM2.stepAux next state (Function.update storage backwardTape (bits.reverse ++ storage backwardTape)) := by
  induction bits generalizing storage with
  | nil => simp [pushBits, Function.update_eq_self]
  | cons bit bits ih =>
    simp only [pushBits, TM2.stepAux.eq_1, ih, Function.update_self, Function.update_idem,
      List.reverse_cons, List.append_assoc, List.singleton_append]

@[simp] private theorem update_field {Field : Type} [DecidableEq Field] (words : Field → List Bool)
    (scratch backward out : List Bool) (field : Field) (value : List Bool) :
    Function.update (tape words scratch backward out) (.inl field) value =
      tape (Function.update words field value) scratch backward out := by
  funext k
  rcases k with k | (b | ⟨⟩)
  · by_cases h : k = field
    · subst k
      simp [Function.update, tape]
    · simp [Function.update, tape, h]
  · cases b <;> simp [Function.update, tape]
  · simp [Function.update, tape]

@[simp] private theorem update_scratch {Field : Type} [DecidableEq Field] (words : Field → List Bool)
    (scratch backward out value : List Bool) :
    Function.update (tape words scratch backward out) scratchTape value = tape words value backward out := by
  funext k
  rcases k with k | (b | ⟨⟩)
  · simp [Function.update, tape, scratchTape]
  · cases b <;> simp [Function.update, tape, scratchTape]
  · simp [Function.update, tape, scratchTape]

@[simp] private theorem update_backward {Field : Type} [DecidableEq Field] (words : Field → List Bool)
    (scratch backward out value : List Bool) :
    Function.update (tape words scratch backward out) backwardTape value = tape words scratch value out := by
  funext k
  rcases k with k | (b | ⟨⟩)
  · simp [Function.update, tape, backwardTape]
  · cases b <;> simp [Function.update, tape, backwardTape]
  · simp [Function.update, tape, backwardTape]

@[simp] private theorem update_output {Field : Type} [DecidableEq Field] (words : Field → List Bool)
    (scratch backward out value : List Bool) :
    Function.update (tape words scratch backward out) outputTape value = tape words scratch backward value := by
  funext k
  rcases k with k | (b | ⟨⟩)
  · simp [Function.update, tape, outputTape]
  · cases b <;> simp [Function.update, tape, outputTape]
  · simp [Function.update, tape, outputTape]

attribute [local simp] machine commands cfg go beginCopy

private theorem step_literal {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (bits : List Bool)
    (hi : t[i.val]? = some (.literal bits)) (words : Field → List Bool) (backward : List Bool) :
    (machine t).step (cfg t i .begin words [] backward []) =
      some (cfg t (advance i) .begin words [] (bits.reverse ++ backward) []) := by
  simp [hi, TM2.step]
  erw [pushBits_effect]
  simp [TM2.stepAux, tape, backwardTape]
  rfl

private theorem step_begin_raw {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (field : Field) (mode : CopyMode)
    (hi : t[i.val]? = some (.field field mode)) (hm : mode ≠ .negated)
    (words : Field → List Bool) (backward : List Bool) :
    (machine t).step (cfg t i .begin words [] backward []) = some (cfg t i .read words [] backward []) := by
  cases mode
  · simp [hi, TM2.step, TM2.stepAux]
    rfl
  · exact (hm rfl).elim
  · simp [hi, TM2.step, TM2.stepAux]
    rfl

private theorem step_begin_neg_empty {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (field : Field)
    (hi : t[i.val]? = some (.field field .negated)) (words : Field → List Bool) (backward : List Bool) :
    (machine t).step (cfg t i .begin (Function.update words field []) [] backward []) =
      some (cfg t i .read (Function.update words field []) [] backward []) := by
  simp [hi, TM2.step, TM2.stepAux, tape]
  congr 2
  funext k
  rcases k with k | (b | ⟨⟩)
  · by_cases hk : k = field
    · subst k
      simp [Function.update, tape]
    · simp [Function.update, tape, hk]
  · cases b <;> simp [Function.update, tape]
  · simp [Function.update, tape]

private theorem step_begin_neg_bit {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (field : Field)
    (hi : t[i.val]? = some (.field field .negated)) (words : Field → List Bool)
    (bit : Bool) (remaining backward : List Bool) :
    (machine t).step (cfg t i .begin (Function.update words field (bit :: remaining)) [] backward []) =
      some (cfg t i .read (Function.update words field remaining) [bit]
        ((bit.xor (remaining.head?.getD false)) :: backward) []) := by
  simp [hi, TM2.step, TM2.stepAux, tape, backwardTape, scratchTape]
  congr 2
  funext k
  rcases k with k | (b | ⟨⟩)
  · by_cases hk : k = field
    · subst k
      simp [Function.update, tape]
    · simp [Function.update, tape, hk]
  · cases b <;> simp [Function.update, tape]
  · simp [Function.update, tape]

private theorem step_read_bit {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (field : Field) (mode : CopyMode)
    (hi : t[i.val]? = some (.field field mode)) (words : Field → List Bool)
    (bit : Bool) (remaining scratch backward : List Bool) :
    (machine t).step (cfg t i .read (Function.update words field (bit :: remaining)) scratch backward []) =
      some (cfg t i .read (Function.update words field remaining) (bit :: scratch)
        (copiedBit mode bit :: backward) []) := by
  simp [hi, TM2.step, TM2.stepAux, tape, backwardTape, scratchTape]
  congr 2
  funext k
  rcases k with k | (b | ⟨⟩)
  · by_cases hk : k = field
    · subst k
      simp [Function.update, tape]
    · simp [Function.update, tape, hk]
  · cases b <;> simp [Function.update, tape]
  · simp [Function.update, tape]

private theorem step_read_end {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (field : Field) (mode : CopyMode)
    (hi : t[i.val]? = some (.field field mode)) (words : Field → List Bool) (scratch backward : List Bool) :
    (machine t).step (cfg t i .read (Function.update words field []) scratch backward []) =
      some (cfg t i .restore (Function.update words field []) scratch ((copySuffix mode).reverse ++ backward) []) := by
  simp [hi, TM2.step, TM2.stepAux, tape]
  erw [pushBits_effect]
  simp [TM2.stepAux, backwardTape]
  congr 2
  funext k
  rcases k with k | (b | ⟨⟩)
  · by_cases hk : k = field
    · subst k
      simp [Function.update, tape]
    · simp [Function.update, tape, hk]
  · cases b <;> simp [Function.update, tape]
  · simp [Function.update, tape]

private theorem step_restore_bit {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (field : Field) (mode : CopyMode)
    (hi : t[i.val]? = some (.field field mode)) (words : Field → List Bool)
    (bit : Bool) (scratch restored backward : List Bool) :
    (machine t).step (cfg t i .restore (Function.update words field restored) (bit :: scratch) backward []) =
      some (cfg t i .restore (Function.update words field (bit :: restored)) scratch backward []) := by
  simp [hi, TM2.step, TM2.stepAux, tape, scratchTape]
  congr 2
  funext k
  rcases k with k | (b | ⟨⟩)
  · by_cases hk : k = field
    · subst k
      simp [Function.update, tape]
    · simp [Function.update, tape, hk]
  · cases b <;> simp [Function.update, tape]
  · simp [Function.update, tape]

private theorem step_restore_end {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (field : Field) (mode : CopyMode)
    (hi : t[i.val]? = some (.field field mode)) (words : Field → List Bool) (backward : List Bool) :
    (machine t).step (cfg t i .restore words [] backward []) =
      some (cfg t (advance i) .begin words [] backward []) := by
  simp [hi, TM2.step, TM2.stepAux, tape, scratchTape]
  congr 2
  funext k
  rcases k with k | (b | ⟨⟩)
  · simp [Function.update, tape]
  · cases b <;> simp [Function.update, tape]
  · simp [Function.update, tape]

private theorem step_begin_emit {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (hi : t[i.val]? = none)
    (words : Field → List Bool) (backward : List Bool) :
    (machine t).step (cfg t i .begin words [] backward []) = some (cfg t i .emit words [] backward []) := by
  simp [hi, TM2.step, TM2.stepAux]
  rfl

private theorem step_emit_bit {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (words : Field → List Bool)
    (bit : Bool) (backward out : List Bool) :
    (machine t).step (cfg t i .emit words [] (bit :: backward) out) =
      some (cfg t i .emit words [] backward (bit :: out)) := by
  simp [TM2.step, TM2.stepAux, tape, backwardTape, outputTape]
  congr 2
  funext k
  rcases k with k | (b | ⟨⟩)
  · simp [Function.update, tape]
  · cases b <;> simp [Function.update, tape]
  · simp [Function.update, tape]

private theorem step_emit_end {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (words : Field → List Bool) (out : List Bool) :
    (machine t).step (cfg t i .emit words [] [] out) = some (finished t words out) := by
  simp [TM2.step, TM2.stepAux, tape, backwardTape, finished]
  congr 2
  funext k
  rcases k with k | (b | ⟨⟩)
  · simp [Function.update, tape]
  · cases b <;> simp [Function.update, tape]
  · simp [Function.update, tape]

private def readInTime {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (field : Field) (mode : CopyMode)
    (hi : t[i.val]? = some (.field field mode)) (words : Field → List Bool)
    (remaining scratch backward : List Bool) :
    EvalsToInTime (machine t).step (cfg t i .read (Function.update words field remaining) scratch backward [])
      (some (cfg t i .restore (Function.update words field []) (remaining.reverse ++ scratch)
        ((copySuffix mode).reverse ++ (remaining.map (copiedBit mode)).reverse ++ backward) []))
      (remaining.length + 1) := by
  induction remaining generalizing scratch backward with
  | nil =>
    simpa only [List.reverse_nil, List.nil_append, List.map_nil, List.append_nil, List.length_nil, Nat.zero_add] using
      oneStep (step_read_end t i field mode hi words scratch backward)
  | cons bit bits ih =>
    simpa only [List.reverse_cons, List.map_cons, List.cons_append, List.nil_append, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_comm 1 (bits.length + 1)] using
      thenRun (oneStep (step_read_bit t i field mode hi words bit bits scratch backward))
        (ih (bit :: scratch) (copiedBit mode bit :: backward))

private def restoreInTime {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (field : Field) (mode : CopyMode)
    (hi : t[i.val]? = some (.field field mode)) (words : Field → List Bool)
    (scratch restored backward : List Bool) :
    EvalsToInTime (machine t).step (cfg t i .restore (Function.update words field restored) scratch backward [])
      (some (cfg t (advance i) .begin (Function.update words field (scratch.reverse ++ restored)) [] backward []))
      (scratch.length + 1) := by
  induction scratch generalizing restored with
  | nil => exact oneStep (step_restore_end t i field mode hi (Function.update words field restored) backward)
  | cons bit bits ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (bits.length + 1)] using
      thenRun (oneStep (step_restore_bit t i field mode hi words bit bits restored backward))
        (ih (bit :: restored))

private def copyInTime {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (field : Field) (mode : CopyMode)
    (hi : t[i.val]? = some (.field field mode)) (words : Field → List Bool)
    (remaining scratch backward : List Bool) :
    EvalsToInTime (machine t).step (cfg t i .read (Function.update words field remaining) scratch backward [])
      (some (cfg t (advance i) .begin (Function.update words field (scratch.reverse ++ remaining)) []
        ((copySuffix mode).reverse ++ (remaining.map (copiedBit mode)).reverse ++ backward) []))
      (2 * remaining.length + scratch.length + 2) := by
  have hRead := readInTime t i field mode hi words remaining scratch backward
  have hRestore := restoreInTime t i field mode hi words (remaining.reverse ++ scratch) []
    ((copySuffix mode).reverse ++ (remaining.map (copiedBit mode)).reverse ++ backward)
  simp only [List.reverse_append, List.reverse_reverse, List.append_nil, List.length_append,
    List.length_reverse] at hRestore
  exact enlargeTime (thenRun hRead hRestore) (by omega)

private def pieceInTime {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (piece : Piece Field)
    (hi : t[i.val]? = some piece) (words : Field → List Bool) (backward : List Bool) :
    EvalsToInTime (machine t).step (cfg t i .begin words [] backward [])
      (some (cfg t (advance i) .begin words [] ((piece.output words).reverse ++ backward) []))
      (piece.stepBound words) := by
  cases piece with
  | literal bits => exact oneStep (step_literal t i bits hi words backward)
  | field field mode =>
    have hh := Function.update_eq_self field words
    cases mode with
    | raw =>
      have hb := oneStep (step_begin_raw t i field .raw hi (by decide) words backward)
      have hc := copyInTime t i field .raw hi words (words field) [] backward
      simp only [hh, List.length_nil, List.reverse_nil, List.nil_append, copySuffix, copiedBit,
        List.map_id] at hc
      exact enlargeTime (thenRun hb hc) (by simp only [Piece.stepBound]; omega)
    | lengthPrefix =>
      have hb := oneStep (step_begin_raw t i field .lengthPrefix hi (by decide) words backward)
      have hc := copyInTime t i field .lengthPrefix hi words (words field) [] backward
      simp only [hh, List.length_nil, List.reverse_nil, List.nil_append, copySuffix, copiedBit] at hc
      have hOut : ((Piece.field field .lengthPrefix).output words).reverse =
          [false] ++ ((words field).map (fun _ => true)).reverse := by
        simp only [Piece.output, unaryLengthPrefix, List.reverse_append, List.reverse_singleton]
      rw [hOut, List.append_assoc]
      exact enlargeTime (thenRun hb hc) (by simp only [Piece.stepBound]; omega)
    | negated =>
      cases hw : words field with
      | nil =>
        have huw : Function.update words field [] = words := by rw [← hw, hh]
        have hb := oneStep (step_begin_neg_empty t i field hi words backward)
        have hc := copyInTime t i field .negated hi words [] [] backward
        simp only [huw] at hb
        simp only [huw, List.length_nil, List.reverse_nil, List.nil_append, List.map_nil, copySuffix] at hc
        rw [Piece.output, hw, negateWord, List.reverse_nil, List.nil_append]
        exact enlargeTime (thenRun hb hc) (by simp [Piece.stepBound, hw])
      | cons bit bits =>
        have huw : Function.update words field (bit :: bits) = words := by rw [← hw, hh]
        have hb := oneStep (step_begin_neg_bit t i field hi words bit bits backward)
        have hc := copyInTime t i field .negated hi words bits [bit]
          ((bit.xor (bits.head?.getD false)) :: backward)
        simp only [huw] at hb
        simp only [huw, List.reverse_singleton, List.singleton_append, List.length_singleton, copySuffix,
          List.reverse_nil, List.nil_append, copiedBit, List.map_id] at hc
        rw [Piece.output, hw, negateWord, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact enlargeTime (thenRun hb hc) (by simp only [Piece.stepBound, hw, List.length_cons]; omega)

private def piecesInTime {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : ℕ) (hi : i ≤ t.length) (words : Field → List Bool) (backward : List Bool) :
    EvalsToInTime (machine t).step (cfg t ⟨i, Nat.lt_succ_of_le hi⟩ .begin words [] backward [])
      (some (cfg t ⟨t.length, Nat.lt_succ_self _⟩ .begin words []
        ((output (t.drop i) words).reverse ++ backward) []))
      (((t.drop i).map (Piece.stepBound words)).sum) := by
  by_cases h : i < t.length
  · let piece := t[i]
    let index : Fin (t.length + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hget : t[index.val]? = some piece := List.getElem?_eq_getElem h
    have hnext : advance index = ⟨i + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt h)⟩ := by
      apply Fin.ext
      exact min_eq_left (Nat.succ_le_of_lt h)
    have hb := pieceInTime t index piece hget words backward
    rw [hnext] at hb
    have hr := piecesInTime t (i + 1) (Nat.succ_le_of_lt h) words ((piece.output words).reverse ++ backward)
    have hdrop : t.drop i = piece :: t.drop (i + 1) := List.drop_eq_getElem_cons h
    simpa only [index, hdrop, output, List.flatMap_cons, List.reverse_append, List.append_assoc,
      List.map_cons, List.sum_cons] using thenRun hb hr
  · have he : i = t.length := by omega
    subst i
    simpa only [List.drop_length, output, List.flatMap_nil, List.reverse_nil, List.nil_append,
      List.map_nil, List.sum_nil] using EvalsToInTime.refl (machine t).step
        (cfg t ⟨t.length, Nat.lt_succ_self _⟩ .begin words [] backward [])
termination_by t.length - i

private def emitInTime {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (i : Fin (t.length + 1)) (words : Field → List Bool) (backward out : List Bool) :
    EvalsToInTime (machine t).step (cfg t i .emit words [] backward out)
      (some (finished t words (backward.reverse ++ out))) (backward.length + 1) := by
  induction backward generalizing out with
  | nil => exact oneStep (step_emit_end t i words out)
  | cons bit bits ih =>
    simpa only [List.reverse_cons, List.singleton_append, List.append_assoc, List.length_cons,
      Nat.add_comm 1 (bits.length + 1)] using
      thenRun (oneStep (step_emit_bit t i words bit bits out)) (ih (bit :: out))

/-- Emit the exact template tape, preserving every loaded operand word and emptying both
work tapes. The bound charges field scans and restoration, the final output reversal,
and all branch transitions. -/
def outputsInTime {Field : Type} [DecidableEq Field] [Fintype Field]
    (t : List (Piece Field)) (words : Field → List Bool) :
    EvalsToInTime (machine t).step (initial t words) (some (finished t words (output t words)))
      (stepBound t words) := by
  let last : Fin (t.length + 1) := ⟨t.length, Nat.lt_succ_self _⟩
  have hPieces := piecesInTime t 0 (Nat.zero_le _) words []
  have hBegin := oneStep (step_begin_emit t last (List.getElem?_length t) words (output t words).reverse)
  have hEmit := emitInTime t last words (output t words).reverse []
  simp only [List.drop_zero, List.append_nil] at hPieces
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hEmit
  exact enlargeTime (thenRun (thenRun hPieces hBegin) hEmit) (by unfold stepBound; omega)

/-- Every piece is processed in at most twice its emitted width plus three transitions. -/
theorem Piece.stepBound_le {Field : Type} (piece : Piece Field) (words : Field → List Bool) :
    piece.stepBound words ≤ 2 * (piece.output words).length + 3 := by
  cases piece with
  | literal bits => simp [Piece.stepBound, Piece.output]
  | field field mode =>
    cases mode with
    | raw => rfl
    | negated => cases hw : words field <;> simp [Piece.stepBound, Piece.output, negateWord, hw]
    | lengthPrefix =>
      simp only [Piece.stepBound, Piece.output, unaryLengthPrefix, List.length_append, List.length_map,
        List.length_singleton]
      omega

/-- The emitter costs only linear time in the template and the complete output tape. -/
theorem stepBound_le {Field : Type} (t : List (Piece Field)) (words : Field → List Bool) :
    stepBound t words ≤ 3 * t.length + 3 * (output t words).length + 2 := by
  have h : (t.map (Piece.stepBound words)).sum ≤ 3 * t.length + 2 * (output t words).length := by
    induction t with
    | nil => simp [output]
    | cons piece tail ih =>
      have hp := piece.stepBound_le words
      simp only [List.map_cons, List.sum_cons, List.length_cons, output, List.flatMap_cons, List.length_append] at ih ⊢
      omega
  unfold stepBound
  omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TapeTemplate
