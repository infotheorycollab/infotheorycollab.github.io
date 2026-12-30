import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinMeshRegisters

/-! # Literal initialization of the fixed mesh register bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshRegisters

open StateTransition Turing TimedTransducer RationalRegisters

variable {solver : KhachiyanBinarySolver}

private abbrev Store (solver : KhachiyanBinarySolver) := ∀ k, List (Alphabet solver Cell k)
private abbrev Code (solver : KhachiyanBinarySolver) := TM2.Stmt (Alphabet solver Cell) Unit Unit

/-- Slope and tolerance have dedicated dynamic inputs. All other words are fixed by the alphabets. -/
def literalWord (k l : ℕ) (r : Cell) : List Bool :=
  if r = .slope ∨ r = .tolerance then []
  else encodeRational (initialBank k l 0 (Nat.clog 2 (k * l) : ℚ) 0 r)

def blank (solver : KhachiyanBinarySolver) : Store solver := fun _ => []

private def pushWord (r : Cell) : List Bool → Code solver → Code solver
  | [], next => next
  | b :: bs, next => pushWord r bs (.push (slot r) (fun _ => b) next)

private theorem pushWord_effect (r : Cell) (word : List Bool) (next : Code solver) (ts : Store solver) :
    TM2.stepAux (pushWord r word next) () ts =
      TM2.stepAux next () (Function.update ts (slot r) (word ++ ts (slot r))) := by
  induction word generalizing next with
  | nil => simp [pushWord, Function.update_eq_self]
  | cons b bs ih =>
    simp only [pushWord, ih, TM2.stepAux.eq_1, Function.update_self, Function.update_idem,
      List.cons_append]

private def loadWords (word : Cell → List Bool) : List Cell → Code solver → Code solver
  | [], next => next
  | r :: rest, next => pushWord r (word r) (loadWords word rest next)

private def loadedTapes (word : Cell → List Bool) (entries : List Cell) (base : Store solver) : Store solver
  | .inl i => base (.inl i)
  | .inr (.inl r) => if r ∈ entries then word r ++ base (slot r) else base (slot r)
  | .inr (.inr u) => base (.inr (.inr u))

private theorem loadedTapes_cons (word : Cell → List Bool) (r : Cell) (rest : List Cell)
    (h : r ∉ rest) (base : Store solver) :
    loadedTapes word rest (Function.update base (slot r) (word r ++ base (slot r))) =
      loadedTapes word (r :: rest) base := by
  funext j
  rcases j with i | (c | u)
  · simp [loadedTapes, Function.update]
  · by_cases hc : c = r
    · subst c
      simp [loadedTapes, h]
    · simp [loadedTapes, Function.update, hc]
  · simp [loadedTapes, Function.update]

private theorem loadWords_effect (word : Cell → List Bool) (entries : List Cell)
    (hn : entries.Nodup) (next : Code solver) (ts : Store solver) :
    TM2.stepAux (loadWords word entries next) () ts =
      TM2.stepAux next () (loadedTapes word entries ts) := by
  induction entries generalizing ts with
  | nil =>
    have hEmpty : loadedTapes word [] ts = ts := by
      funext k
      rcases k with i | (r | u) <;> simp [loadedTapes]
    simp [loadWords, hEmpty]
  | cons r rest ih =>
    have h := List.nodup_cons.mp hn
    rw [loadWords, pushWord_effect, ih h.2, loadedTapes_cons word r rest h.1]

/-- The fixed literals are written by one finite instruction sequence.
No symbols from the source are read. -/
def literalRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) : Routine (Alphabet solver Cell) where
  Label := Unit
  State := Unit
  entry := ()
  initialState := ()
  finalState := ()
  code _ := loadWords (literalWord k l) Cell.all .halt

def literalTapes (solver : KhachiyanBinarySolver) (k l : ℕ) : Store solver :=
  (loadedTapes (literalWord k l) Cell.all (blank solver))

@[simp] theorem literalTapes_slot (solver : KhachiyanBinarySolver) (k l : ℕ) (r : Cell) :
    literalTapes solver k l (slot r) = literalWord k l r := by
  simp [literalTapes, loadedTapes, blank, Cell.mem_all]

@[simp] theorem literalTapes_arithmetic (solver : KhachiyanBinarySolver) (k l : ℕ)
    (i : ArithmeticStack solver) : literalTapes solver k l (.inl i) = [] := rfl

@[simp] theorem literalTapes_scratch (solver : KhachiyanBinarySolver) (k l : ℕ) :
    literalTapes solver k l scratch = [] := rfl

def literalInTime (solver : KhachiyanBinarySolver) (k l : ℕ) :
    (literalRoutine solver k l).Runs (blank solver) (literalTapes solver k l) 1 := by
  apply oneStep
  change some (TM2.stepAux
    (loadWords (literalWord k l) Cell.all .halt) () (blank solver)) = _
  rw [loadWords_effect _ _ Cell.all_nodup]
  rfl

theorem literalBankValues (k l : ℕ) (A ε : ℚ) {r : Cell} (hs : r ≠ .slope) (ht : r ≠ .tolerance) :
    literalWord k l r = encodeRational (initialBank k l A (Nat.clog 2 (k * l) : ℚ) ε r) := by
  unfold literalWord
  rw [ite_eq_right (not_or.mpr ⟨hs, ht⟩)]
  cases r <;> first | contradiction | rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinMeshRegisters
