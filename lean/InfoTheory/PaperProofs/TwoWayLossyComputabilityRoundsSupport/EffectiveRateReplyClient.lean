import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReplyAppend
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePenaltyProducer
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterEmbedding

/-! # Rate-grid client for a timed LP call and its two reducer streams -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyClient

open RationalRegisters RatePenaltyProducer

structure Buffers where
  metadata : List (Option Bool)
  replies : List (Option Bool)

def Buffers.empty : Buffers := ⟨[], []⟩

inductive Tape where
  | word | scratch | metadata | replies
  deriving DecidableEq

abbrev TapeAlphabet : Tape → Type
  | .word | .scratch => Bool
  | .metadata | .replies => Option Bool

abbrev Ambient (solver : KhachiyanBinarySolver) (R : Type) {E : Type} (Δ : E → Type) :=
  LPCallMachine.Alphabet (RationalRegisters.Alphabet solver R) (LPCallMachine.Alphabet TapeAlphabet Δ)

variable {R E : Type} [DecidableEq R] [Fintype R] [DecidableEq E] {Δ : E → Type}

instance (solver : KhachiyanBinarySolver) : DecidableEq (Stack solver R ⊕ (Tape ⊕ E)) :=
  @instDecidableEqSum _ _ (RegisterEmbedding.stackDecidableEq solver) inferInstance

def gridWire (solver : KhachiyanBinarySolver) :
    RoutineTapeEmbedding.Layout (RationalRegisters.Alphabet solver R) (Ambient solver R Δ) where
  tape := ⟨Sum.inl, Sum.inl_injective⟩
  alphabet _ := Equiv.refl _

def bufferTapes (word : List Bool) (b : Buffers) : ∀ t, List (TapeAlphabet t)
  | .word => word
  | .scratch => []
  | .metadata => b.metadata
  | .replies => b.replies

def context {solver : KhachiyanBinarySolver} (extra : ∀ e, List (Δ e)) (b : Buffers) : ∀ t, List (Ambient solver R Δ t) :=
  LPCallMachine.joinTapes (fun _ => []) (LPCallMachine.joinTapes (bufferTapes [] b) extra)

def store (solver : KhachiyanBinarySolver) (extra : ∀ e, List (Δ e))
    (s : RegisterState R) (word : List Bool) (b : Buffers) : ∀ t, List (Ambient solver R Δ t) :=
  LPCallMachine.joinTapes (memory solver s) (LPCallMachine.joinTapes (bufferTapes word b) extra)

abbrev replyTape {solver : KhachiyanBinarySolver} :
    Stack solver R ⊕ (Tape ⊕ E) := .inr (.inl .word)

abbrev metadataTape {solver : KhachiyanBinarySolver} :
    Stack solver R ⊕ (Tape ⊕ E) := .inr (.inl .metadata)

abbrev repliesTape {solver : KhachiyanBinarySolver} :
    Stack solver R ⊕ (Tape ⊕ E) := .inr (.inl .replies)

omit [DecidableEq R] [Fintype R] [DecidableEq E] in
theorem grid_store (solver : KhachiyanBinarySolver) (extra : ∀ e, List (Δ e)) (v : Cursor R Buffers) :
    RatePenaltyProducer.store solver (gridWire solver) (context extra) v =
      store solver extra v.registers [] v.payload := by
  funext t
  rcases t with k | t
  · change RoutineTapeEmbedding.tapes (gridWire solver) (context extra v.payload) (memory solver v.registers)
      ((gridWire (Δ := Δ) solver).tape k) = memory solver v.registers k
    rw [RoutineTapeEmbedding.tapes_at]
    exact List.map_id _
  · change RoutineTapeEmbedding.tapes (gridWire solver) (context extra v.payload) (memory solver v.registers)
      (.inr t) = context extra v.payload (.inr t)
    exact RoutineTapeEmbedding.tapes_other _ _ _ (fun ⟨_, h⟩ => Sum.inl_ne_inr h)

/-- Both penalty words are emitted to the metadata tape.
The LP optimum itself belongs to the separate reply tape. -/
inductive Part where
  | left | right | reply
  deriving DecidableEq

def Part.keep : Part → Bool
  | .left | .right => true
  | .reply => false

def Part.word (a : Field ↪ R) (s : RegisterState R) (reply : List Bool) : Part → List Bool
  | .left => encodeRational (s.bank (a (.inr (.point false))))
  | .right => encodeRational (s.bank (a (.inr (.point true))))
  | .reply => reply

def Part.stream (b : Buffers) : Part → List (Option Bool)
  | .left | .right => b.metadata
  | .reply => b.replies

def Part.add (word : List Bool) (b : Buffers) : Part → Buffers
  | .left | .right => { b with metadata := RateReplyAppend.pushFrame word b.metadata }
  | .reply => { b with replies := RateReplyAppend.pushFrame word b.replies }

def Part.remaining (reply : List Bool) : Part → List Bool
  | .left | .right => reply
  | .reply => []

def append (value : ℚ) (point : ℚ × ℚ) (b : Buffers) : Buffers :=
  Part.reply.add (encodeRational value)
    (Part.right.add (encodeRational point.2) (Part.left.add (encodeRational point.1) b))

private def location (solver : KhachiyanBinarySolver) (a : Field ↪ R) (p : Part) :
    RateReplyAppend.Tape → Stack solver R ⊕ (Tape ⊕ E)
  | .word =>
    match p with
    | .left => .inl (slot (a (.inr (.point false))))
    | .right => .inl (slot (a (.inr (.point true))))
    | .reply => replyTape
  | .scratch => .inr (.inl .scratch)
  | .stream =>
    match p with
    | .left | .right => metadataTape
    | .reply => repliesTape

def frameWire (solver : KhachiyanBinarySolver) (a : Field ↪ R) (p : Part) :
    RoutineTapeEmbedding.Layout RateReplyAppend.Alphabet (Ambient solver R Δ) where
  tape := ⟨location solver a p, by
    intro t u h
    cases p <;> cases t <;> cases u <;> first | rfl | cases h⟩
  alphabet t := by cases p <;> cases t <;> exact Equiv.refl _

omit [DecidableEq R] [Fintype R] [DecidableEq E] in
private theorem frameStart (solver : KhachiyanBinarySolver) (a : Field ↪ R) (p : Part)
    (extra : ∀ e, List (Δ e)) (s : RegisterState R) (reply : List Bool) (b : Buffers) :
    RoutineTapeEmbedding.tapes (frameWire solver a p) (store solver extra s reply b)
      (RateReplyAppend.tapes (p.word a s reply) [] (p.stream b)) = store solver extra s reply b := by
  apply RoutineTapeEmbedding.tapes_eq_of_compatible
  intro t
  cases p <;> cases t <;>
    first | exact (memory_slot solver s _).trans (List.map_id _).symm
          | exact (List.map_id _).symm

omit [DecidableEq R] [Fintype R] [DecidableEq E] in
private theorem frameFinish (solver : KhachiyanBinarySolver) (a : Field ↪ R) (p : Part)
    (extra : ∀ e, List (Δ e)) (s : RegisterState R) (reply : List Bool) (b : Buffers) :
    RoutineTapeEmbedding.tapes (frameWire solver a p) (store solver extra s reply b)
      (RateReplyAppend.tapes (if p.keep then p.word a s reply else []) []
        (RateReplyAppend.pushFrame (p.word a s reply) (p.stream b))) =
      store solver extra s (p.remaining reply) (p.add (p.word a s reply) b) := by
  funext j
  by_cases hj : ∃ t, (frameWire (Δ := Δ) solver a p).tape t = j
  · obtain ⟨t, rfl⟩ := hj
    rw [RoutineTapeEmbedding.tapes_at]
    cases p <;> cases t <;>
      first | exact (List.map_id _).trans (memory_slot solver s _).symm
            | exact List.map_id _
  · rw [RoutineTapeEmbedding.tapes_other _ _ _ hj]
    rcases j with t | (t | e)
    · rfl
    · cases t with
      | word => cases p <;> first | rfl | exact (hj ⟨.word, rfl⟩).elim
      | scratch => rfl
      | metadata => cases p <;> first | rfl | exact (hj ⟨.stream, rfl⟩).elim
      | replies => cases p <;> first | rfl | exact (hj ⟨.stream, rfl⟩).elim
    · rfl

def frameRoutine (solver : KhachiyanBinarySolver) (a : Field ↪ R) (p : Part) :
    Routine (Ambient solver R Δ) :=
  RoutineTapeEmbedding.routine (frameWire solver a p) (RateReplyAppend.routine p.keep)

private noncomputable def partInTime (solver : KhachiyanBinarySolver) (a : Field ↪ R) (p : Part)
    (extra : ∀ e, List (Δ e)) (s : RegisterState R) (reply : List Bool) (b : Buffers) :
    (frameRoutine solver a p).Runs (store solver extra s reply b)
      (store solver extra s (p.remaining reply) (p.add (p.word a s reply) b))
      (2 * (p.word a s reply).length + 2) := by
  have actual := RoutineTapeEmbedding.inTime (frameWire solver a p) (RateReplyAppend.routine p.keep)
    (store solver extra s reply b) (RateReplyAppend.inTime p.keep (p.word a s reply) (p.stream b))
  rw [frameStart, frameFinish] at actual
  exact actual

def emitRoutine (solver : KhachiyanBinarySolver) (a : Field ↪ R) : Routine (Ambient solver R Δ) :=
  (frameRoutine solver a .left).followedBy
    ((frameRoutine solver a .right).followedBy (frameRoutine solver a .reply))

def emitTime (H : ℕ) : ℕ := 3 * (2 * H + 2)

open StateTransition TimedTransducer in
/-- Emit the two already loaded penalties and the canonical solver output.
The reply slot and scratch slot are empty at the endpoint. -/
noncomputable def emitInTime (solver : KhachiyanBinarySolver) (a : Field ↪ R)
    (extra : ∀ e, List (Δ e)) (s : RegisterState R) (b : Buffers)
    (point : ℚ × ℚ) (value : ℚ) {H : ℕ}
    (h₁ : s.bank (a (.inr (.point false))) = point.1) (h₂ : s.bank (a (.inr (.point true))) = point.2)
    (hLeft : (encodeRational point.1).length ≤ H) (hRight : (encodeRational point.2).length ≤ H)
    (hReply : (encodeRational value).length ≤ H) :
    (emitRoutine solver a).Runs (store solver extra s (encodeRational value) b)
      (store solver extra s [] (append value point b)) (emitTime H) := by
  let w := encodeRational value
  let l := Part.left.add (Part.left.word a s w) b
  let r := Part.right.add (Part.right.word a s w) l
  have actual := Routine.followedByInTime _ _ (partInTime solver a .left extra s w b)
    (Routine.followedByInTime _ _ (partInTime solver a .right extra s w l) (partInTime solver a .reply extra s w r))
  have hBound :
      (2 * (Part.left.word a s w).length + 2) +
        ((2 * (Part.right.word a s w).length + 2) + (2 * (Part.reply.word a s w).length + 2)) ≤ emitTime H := by
    simp only [Part.word, h₁, h₂, w, emitTime]
    omega
  have h := enlargeTime actual hBound
  simpa only [emitRoutine, Part.remaining, Part.word, append, h₁, h₂, r, l, w] using h

/-- The not-yet-composed T4 backend supplies one uniform timed call. The contract
returns the exact encoded optimum on the canonical reply tape, with the original
grid registers, source tapes, and both accumulated streams preserved. -/
structure Visit (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (a : Field ↪ R) (extra : ∀ e, List (Δ e)) (B : ℕ) where
  routine : Routine (Ambient solver R Δ)
  time : ℕ
  run : ∀ (v : Cursor R Buffers) (p : ℚ × ℚ), p ∈ (Grid.forInput I).points →
    Registers a v.registers (Grid.forInput I) B →
    v.registers.bank (a (.inr (.point false))) = p.1 →
    v.registers.bank (a (.inr (.point true))) = p.2 →
    routine.Runs (store solver extra v.registers [] v.payload)
      (store solver extra v.registers (encodeRational (solver.solve (I.programAt p))) v.payload) time

noncomputable def client (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (a : Field ↪ R)
    (extra : ∀ e, List (Δ e)) {B H : ℕ} (solve : Visit solver I a extra B)
    (bounds : ∀ p ∈ (Grid.forInput I).points, (encodeRational p.1).length ≤ H ∧
      (encodeRational p.2).length ≤ H ∧ (encodeRational (solver.solve (I.programAt p))).length ≤ H) :
    Client solver (gridWire solver) (context extra) a (Grid.forInput I) B
      (fun p b => append (solver.solve (I.programAt p)) p b) where
  routine := solve.routine.followedBy (emitRoutine solver a)
  time := solve.time + emitTime H
  run v p hp hRegs h₁ h₂ := by
    have h := bounds p hp
    have visitRun := solve.run v p hp hRegs h₁ h₂
    have emitRun := emitInTime solver a extra v.registers v.payload p (solver.solve (I.programAt p))
      h₁ h₂ h.1 h.2.1 h.2.2
    rw [grid_store, grid_store]
    exact Routine.followedByInTime _ _ visitRun emitRun

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RateReplyClient
