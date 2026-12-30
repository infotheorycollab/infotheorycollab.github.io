import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerTape

/-! # Stage the next penalty pair and solver reply on the reducer's field tapes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerFieldLoader

open StateTransition Turing

/-- The two penalty words come from the metadata tape. The numerical LP reply
comes from the separate dispatcher reply tape. -/
inductive Slot where
  | penaltyOne | penaltyTwo | reply
  deriving DecidableEq

instance : Fintype Slot :=
  ⟨{.penaltyOne, .penaltyTwo, .reply}, by intro s; cases s <;> simp⟩

inductive Phase where
  | clear | read | restore
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.clear, .read, .restore}, by intro p; cases p <;> simp⟩

abbrev Track := TapeTemplate.Track RateVisitField ⊕ Bool

abbrev Alphabet : Track → Type
  | .inl _ => Bool
  | .inr _ => Option Bool

abbrev Label := Slot × Phase
abbrev Local := Option (Option Bool)
abbrev Command := TM2.Stmt Alphabet Label Local

def field : Slot → RateVisitField
  | .penaltyOne => .penaltyOne
  | .penaltyTwo => .penaltyTwo
  | .reply => .reply

def stream : Slot → Bool
  | .penaltyOne | .penaltyTwo => false
  | .reply => true

def next : Slot → Option Label
  | .penaltyOne => some (.penaltyTwo, .clear)
  | .penaltyTwo => some (.reply, .clear)
  | .reply => none

private abbrev fieldTape (f : RateVisitField) : Track := .inl (.inl f)
private abbrev streamTape (s : Bool) : Track := .inr s
private abbrev scratchTape : Track := .inl TapeTemplate.scratchTape

private def go (p : Option Label) : Command :=
  .load (fun _ => none) (p.elim .halt (fun label => .goto (fun _ => label)))

private def contents (s : Local) : Option Bool := s.getD none

private def commands : Label → Command
  | (slot, .clear) =>
    .pop (fieldTape (field slot)) (fun _ b => b.map some)
      (.branch Option.isNone (go (some (slot, .read))) (go (some (slot, .clear))))
  | (slot, .read) =>
    .pop (streamTape (stream slot)) (fun _ b => b)
      (.branch Option.isNone (go none)
        (.branch (fun s => (contents s).isNone) (go (some (slot, .restore)))
          (.push scratchTape (fun s => (contents s).getD false) (go (some (slot, .read))))))
  | (slot, .restore) =>
    .pop scratchTape (fun _ b => b.map some)
      (.branch Option.isNone (go (next slot))
        (.push (fieldTape (field slot)) (fun s => (contents s).getD false) (go (some (slot, .restore)))))

/-- Load three raw binary words into the same field positions used by the tape
emitter. The mover never changes any other canonical field. -/
def machine : FinTM2 where
  K := Track
  k₀ := streamTape false
  k₁ := fieldTape .reply
  Γ := Alphabet
  Λ := Label
  main := (.penaltyOne, .clear)
  σ := Local
  initialState := none
  m := commands

theorem finiteAlphabet (k : machine.K) : Finite (machine.Γ k) := by
  change Track at k
  cases k with
  | inl k => exact inferInstanceAs (Finite Bool)
  | inr s => exact inferInstanceAs (Finite (Option Bool))

private def tapes (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scratch : List Bool) : (k : Track) → List (Alphabet k)
  | .inl (.inl f) => words f
  | .inl (.inr (.inl false)) => scratch
  | .inl (.inr (.inl true)) | .inl (.inr (.inr _)) => []
  | .inr s => streams s

def configuration (label : Option Label) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scratch : List Bool) : machine.Cfg :=
  ⟨label, none, tapes words streams scratch⟩

@[simp] theorem configuration_field (label : Option Label) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scratch : List Bool) (f : RateVisitField) :
    (configuration label words streams scratch).stk (fieldTape f) = words f :=
  rfl

@[simp] theorem configuration_stream (label : Option Label) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scratch : List Bool) (s : Bool) :
    (configuration label words streams scratch).stk (streamTape s) = streams s :=
  rfl

private def setWord (words : RateVisitField → List Bool) (slot : Slot) (bits : List Bool) :
    RateVisitField → List Bool :=
  Function.update words (field slot) bits

private def setStream (streams : Bool → List (Option Bool)) (slot : Slot) (symbols : List (Option Bool)) :
    Bool → List (Option Bool) :=
  Function.update streams (stream slot) symbols

private def timedStep {a b : machine.Cfg} (h : machine.step a = some b) :
    EvalsToInTime machine.step a (some b) 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def timedThen {a b c : machine.Cfg} {m n : ℕ}
    (left : EvalsToInTime machine.step a (some b) m) (right : EvalsToInTime machine.step b (some c) n) :
    EvalsToInTime machine.step a (some c) (m + n) := by
  simpa only [Nat.add_comm] using EvalsToInTime.trans machine.step m n a b (some c) left right

@[simp] private theorem tapes_field (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scratch : List Bool) (f : RateVisitField) :
    tapes words streams scratch (fieldTape f) = words f := rfl

@[simp] private theorem tapes_stream (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scratch : List Bool) (s : Bool) :
    tapes words streams scratch (streamTape s) = streams s := rfl

@[simp] private theorem tapes_scratch (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scratch : List Bool) :
    tapes words streams scratch scratchTape = scratch := rfl

@[simp] private theorem put_field (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scratch : List Bool) (f : RateVisitField) (w : List Bool) :
    Function.update (tapes words streams scratch) (fieldTape f) w =
      tapes (Function.update words f w) streams scratch := by
  funext k
  rcases k with (g | (b | ⟨⟩)) | s
  · by_cases hg : g = f
    · subst g
      simp
    · simp [Function.update, fieldTape, tapes, hg]
  · cases b <;> simp [Function.update, fieldTape, tapes]
  · simp [Function.update, fieldTape, tapes]
  · simp [Function.update, fieldTape, tapes]

@[simp] private theorem put_stream (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scratch : List Bool) (s : Bool) (w : List (Option Bool)) :
    Function.update (tapes words streams scratch) (streamTape s) w =
      tapes words (Function.update streams s w) scratch := by
  funext k
  rcases k with (g | (b | ⟨⟩)) | t
  · simp [Function.update, streamTape, tapes]
  · cases b <;> simp [Function.update, streamTape, tapes]
  · simp [Function.update, streamTape, tapes]
  · by_cases ht : t = s
    · subst t
      simp
    · simp [Function.update, streamTape, tapes, ht]

@[simp] private theorem put_scratch (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scratch w : List Bool) :
    Function.update (tapes words streams scratch) scratchTape w = tapes words streams w := by
  funext k
  rcases k with (g | (b | ⟨⟩)) | s
  · simp [Function.update, scratchTape, tapes]
  · cases b <;> simp [Function.update, scratchTape, tapes]
  · simp [Function.update, scratchTape, tapes]
  · simp [Function.update, scratchTape, tapes]

private theorem clear_bit (slot : Slot) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (b : Bool) (old : List Bool) :
    machine.step (configuration (some (slot, .clear)) (setWord words slot (b :: old)) streams []) =
      some (configuration (some (slot, .clear)) (setWord words slot old) streams []) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, commands, go, setWord]
  congr 2
  change Function.update (tapes (Function.update words (field slot) (b :: old)) streams [])
    (fieldTape (field slot)) old = _
  rw [put_field, Function.update_idem]

private theorem clear_end (slot : Slot) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) :
    machine.step (configuration (some (slot, .clear)) (setWord words slot []) streams []) =
      some (configuration (some (slot, .read)) (setWord words slot []) streams []) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, commands, go, setWord]
  congr 2
  change Function.update (tapes (Function.update words (field slot) []) streams [])
    (fieldTape (field slot)) [] = _
  rw [put_field, Function.update_idem]

private def clearInTime (slot : Slot) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (old : List Bool) :
    EvalsToInTime machine.step (configuration (some (slot, .clear)) (setWord words slot old) streams [])
      (some (configuration (some (slot, .read)) (setWord words slot []) streams [])) (old.length + 1) := by
  induction old with
  | nil => exact timedStep (clear_end slot words streams)
  | cons b old ih =>
    simpa only [List.length_cons, Nat.add_comm 1 (old.length + 1)] using
      timedThen (timedStep (clear_bit slot words streams b old)) ih

private theorem read_bit (slot : Slot) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (b : Bool) (tail : List (Option Bool)) (scratch : List Bool) :
    machine.step (configuration (some (slot, .read)) words (setStream streams slot (some b :: tail)) scratch) =
      some (configuration (some (slot, .read)) words (setStream streams slot tail) (b :: scratch)) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, commands, go, contents,
    setStream]
  congr 2
  change Function.update (Function.update
    (tapes words (Function.update streams (stream slot) (some b :: tail)) scratch)
    (streamTape (stream slot)) tail) scratchTape (b :: scratch) = _
  rw [put_stream, put_scratch, Function.update_idem]

private theorem read_end (slot : Slot) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (tail : List (Option Bool)) (scratch : List Bool) :
    machine.step (configuration (some (slot, .read)) words (setStream streams slot (none :: tail)) scratch) =
      some (configuration (some (slot, .restore)) words (setStream streams slot tail) scratch) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, commands, go, contents,
    setStream]
  congr 2
  change Function.update (tapes words (Function.update streams (stream slot) (none :: tail)) scratch)
    (streamTape (stream slot)) tail = _
  rw [put_stream, Function.update_idem]

private def readInTime (slot : Slot) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (bits : List Bool) (tail : List (Option Bool)) (scratch : List Bool) :
    EvalsToInTime machine.step (configuration (some (slot, .read)) words
      (setStream streams slot (bits.map some ++ none :: tail)) scratch)
      (some (configuration (some (slot, .restore)) words (setStream streams slot tail)
        (bits.reverse ++ scratch))) (bits.length + 1) := by
  induction bits generalizing scratch with
  | nil => exact timedStep (read_end slot words streams tail scratch)
  | cons b bits ih =>
    simpa only [List.map_cons, List.cons_append, List.reverse_cons, List.singleton_append, List.nil_append,
      List.append_assoc, List.length_cons, Nat.add_comm 1 (bits.length + 1)] using
      timedThen (timedStep (read_bit slot words streams b (bits.map some ++ none :: tail) scratch))
        (ih (b :: scratch))

private theorem restore_bit (slot : Slot) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (b : Bool) (scratch acc : List Bool) :
    machine.step (configuration (some (slot, .restore)) (setWord words slot acc) streams (b :: scratch)) =
      some (configuration (some (slot, .restore)) (setWord words slot (b :: acc)) streams scratch) := by
  simp [configuration, machine, TM2.step, TM2.stepAux, commands, go, contents,
    setWord]
  congr 2
  let temp := Function.update (tapes (Function.update words (field slot) acc) streams (b :: scratch))
    scratchTape scratch
  change Function.update temp (fieldTape (field slot)) (b :: temp (fieldTape (field slot))) = _
  simp [temp]

private theorem restore_end (slot : Slot) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) :
    machine.step (configuration (some (slot, .restore)) words streams []) =
      some (configuration (next slot) words streams []) := by
  cases slot <;> simp [configuration, machine, TM2.step, TM2.stepAux, commands, go, next]
  all_goals
    congr 2
    change Function.update (tapes words streams []) scratchTape [] = _
    exact put_scratch words streams [] []

private def restoreInTime (slot : Slot) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (scratch acc : List Bool) :
    EvalsToInTime machine.step (configuration (some (slot, .restore)) (setWord words slot acc) streams scratch)
      (some (configuration (next slot) (setWord words slot (scratch.reverse ++ acc)) streams []))
      (scratch.length + 1) := by
  induction scratch generalizing acc with
  | nil => exact timedStep (restore_end slot (setWord words slot acc) streams)
  | cons b bits ih =>
    simpa only [List.reverse_cons, List.singleton_append, List.append_assoc, List.length_cons,
      Nat.add_comm 1 (bits.length + 1)] using timedThen
      (timedStep (restore_bit slot words streams b bits acc)) (ih (b :: acc))

/-- Replace one loaded field with the next complete word from its designated
stream, preserving all other fields and both unconsumed tails. -/
def loadOneInTime (slot : Slot) (words : RateVisitField → List Bool)
    (streams : Bool → List (Option Bool)) (bits : List Bool) (tail : List (Option Bool)) :
    EvalsToInTime machine.step
      (configuration (some (slot, .clear)) words (setStream streams slot (bits.map some ++ none :: tail)) [])
      (some (configuration (next slot) (setWord words slot bits) (setStream streams slot tail) []))
      ((words (field slot)).length + 2 * bits.length + 3) := by
  have hClear := clearInTime slot words (setStream streams slot (bits.map some ++ none :: tail))
    (words (field slot))
  have hRead := readInTime slot (setWord words slot []) streams bits tail []
  have hRestore := restoreInTime slot words (setStream streams slot tail) bits.reverse []
  simp only [setWord, Function.update_eq_self] at hClear
  simp only [List.append_nil] at hRead
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hRestore
  have run := timedThen (timedThen hClear hRead) hRestore
  exact ⟨run.toEvalsTo, run.steps_le_m.trans (by omega)⟩

def inputStreams (metadata replies : List (Option Bool)) (s : Bool) : List (Option Bool) :=
  if s then replies else metadata

def loadVisitWords (words : RateVisitField → List Bool) (first second reply : List Bool) :
    RateVisitField → List Bool :=
  setWord (setWord (setWord words .penaltyOne first) .penaltyTwo second) .reply reply

private theorem replace_metadata (slot : Slot) (h : stream slot = false)
    (metadata replies replacement : List (Option Bool)) :
    setStream (inputStreams metadata replies) slot replacement = inputStreams replacement replies := by
  funext s
  cases s <;> simp [setStream, inputStreams, h]

private theorem replace_reply (metadata replies replacement : List (Option Bool)) :
    setStream (inputStreams metadata replies) .reply replacement = inputStreams metadata replacement := by
  funext s
  cases s <;> simp [setStream, inputStreams, stream]

/-- Load the next two penalty fields and the matching LP reply. Canonical words
are transferred verbatim, and the previous maximum and source constants remain
available on their own tracks. -/
def loadVisitInTime (words : RateVisitField → List Bool) (first second reply : List Bool)
    (metadataTail replyTail : List (Option Bool)) :
    EvalsToInTime machine.step
      (configuration (some (.penaltyOne, .clear)) words
        (inputStreams (first.map some ++ none :: (second.map some ++ none :: metadataTail))
          (reply.map some ++ none :: replyTail)) [])
      (some (configuration none (loadVisitWords words first second reply)
        (inputStreams metadataTail replyTail) []))
      ((words .penaltyOne).length + (words .penaltyTwo).length + (words .reply).length +
        2 * (first.length + second.length + reply.length) + 9) := by
  let metadata := second.map some ++ none :: metadataTail
  let replies := reply.map some ++ none :: replyTail
  let w₁ := setWord words .penaltyOne first
  let w₂ := setWord w₁ .penaltyTwo second
  have h₁ := loadOneInTime .penaltyOne words (inputStreams [] replies) first metadata
  have h₂ := loadOneInTime .penaltyTwo w₁ (inputStreams [] replies) second metadataTail
  have h₃ := loadOneInTime .reply w₂ (inputStreams metadataTail []) reply replyTail
  simp only [replace_metadata .penaltyOne rfl, field, next] at h₁
  simp only [replace_metadata .penaltyTwo rfl, field, next, w₁, setWord,
    Function.update_of_ne (by decide : RateVisitField.penaltyTwo ≠ RateVisitField.penaltyOne)] at h₂
  simp only [replace_reply, field, next, w₁, w₂, setWord,
    Function.update_of_ne (by decide : RateVisitField.reply ≠ RateVisitField.penaltyTwo),
    Function.update_of_ne (by decide : RateVisitField.reply ≠ RateVisitField.penaltyOne)] at h₃
  have run := timedThen (timedThen h₁ h₂) h₃
  exact ⟨run.toEvalsTo, run.steps_le_m.trans (by omega)⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReducerFieldLoader
