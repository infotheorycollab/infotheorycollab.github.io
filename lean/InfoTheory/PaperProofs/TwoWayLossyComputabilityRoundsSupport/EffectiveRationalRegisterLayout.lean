import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterControl

/-! # Shared register layout for exact rational machine calls -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters

open Turing TimedTransducer
open RationalPrimitiveTemplate (operands executionMachine executionInitial executionFinal)

abbrev Callee (solver : KhachiyanBinarySolver) := executionMachine solver .add

abbrev ArithmeticStack (solver : KhachiyanBinarySolver) :=
  TapeTemplate.Track Bool ⊕ (solver.machine.tm.K ⊕ Unit)

abbrev ArithmeticAlphabet (solver : KhachiyanBinarySolver) :=
  LPCallMachine.Alphabet (fun _ : TapeTemplate.Track Bool => Bool)
    (LPCallMachine.Alphabet solver.machine.tm.Γ (fun _ : Unit => Bool))

/-- Canonical rational registers and one binary work tape flank the arithmetic machine. -/
abbrev Stack (solver : KhachiyanBinarySolver) (R : Type) := ArithmeticStack solver ⊕ (R ⊕ Unit)

abbrev Alphabet (solver : KhachiyanBinarySolver) (R : Type) :=
  LPCallMachine.Alphabet (ArithmeticAlphabet solver) (fun _ : R ⊕ Unit => Bool)

abbrev slot {solver : KhachiyanBinarySolver} {R : Type} (r : R) : Stack solver R := .inr (.inl r)
abbrev scratch {solver : KhachiyanBinarySolver} {R : Type} : Stack solver R := .inr (.inr ())
abbrev operand {solver : KhachiyanBinarySolver} {R : Type} (side : Bool) : Stack solver R :=
  .inl (.inl (.inl side))
abbrev reply {solver : KhachiyanBinarySolver} {R : Type} : Stack solver R := .inl (.inr (.inl solver.machine.tm.k₁))

/-- Persistent values and the previous operands retained by the arithmetic stage. -/
structure RegisterState (R : Type) where
  bank : R → ℚ
  held : Bool → List Bool

def RegisterState.loaded {R : Type} (bank : R → ℚ) : RegisterState R :=
  ⟨bank, fun _ => []⟩

def RegisterState.next {R : Type} [DecidableEq R] (i : Instruction R) (s : RegisterState R) :
    RegisterState R :=
  ⟨i.execute s.bank, operands (encodeRational (s.bank i.left)) (encodeRational (s.bank i.right))⟩

private def operandStorage (held : Bool → List Bool) : TapeTemplate.Track Bool → List Bool
  | .inl side => held side
  | .inr _ => []

def arithmeticStorage (solver : KhachiyanBinarySolver) (held : Bool → List Bool) (result : List Bool) :
    ∀ k, List (ArithmeticAlphabet solver k) :=
  LPCallMachine.joinTapes (operandStorage held)
    (LPCallMachine.joinTapes
      (isolatedStack solver.machine.tm solver.machine.tm.k₁ (result.map solver.machine.outputAlphabet.symm))
      (fun _ : Unit => []))

def bankStorage {R : Type} (bank : R → ℚ) : R ⊕ Unit → List Bool
  | .inl r => encodeRational (bank r)
  | .inr _ => []

/-- All auxiliary tapes are empty except the named operand copies and the specified reply. -/
def storage (solver : KhachiyanBinarySolver) {R : Type} (s : RegisterState R) (result : List Bool) :
    ∀ k, List (Alphabet solver R k) :=
  LPCallMachine.joinTapes (arithmeticStorage solver s.held result) (bankStorage s.bank)

def memory (solver : KhachiyanBinarySolver) {R : Type} (s : RegisterState R) :
    ∀ k, List (Alphabet solver R k) :=
  storage solver s []

@[simp] theorem storage_slot (solver : KhachiyanBinarySolver) {R : Type}
    (s : RegisterState R) (res : List Bool) (r : R) :
    storage solver s res (slot r) = encodeRational (s.bank r) := rfl

@[simp] theorem storage_operand (solver : KhachiyanBinarySolver) {R : Type}
    (s : RegisterState R) (res : List Bool) (side : Bool) :
    storage solver s res (operand side) = s.held side := rfl

@[simp] theorem storage_scratch (solver : KhachiyanBinarySolver) {R : Type}
    (s : RegisterState R) (res : List Bool) :
    storage solver s res scratch = [] := rfl

@[simp] theorem storage_reply (solver : KhachiyanBinarySolver) {R : Type}
    (s : RegisterState R) (res : List Bool) :
    storage solver s res reply = res.map solver.machine.outputAlphabet.symm :=
  isolatedStack_at _ _ _

@[simp] theorem memory_slot (solver : KhachiyanBinarySolver) {R : Type} (s : RegisterState R) (r : R) :
    memory solver s (slot r) = encodeRational (s.bank r) := rfl

theorem update_operand (solver : KhachiyanBinarySolver) {R : Type} [DecidableEq R]
    (s : RegisterState R) (res word : List Bool) (side : Bool) :
    Function.update (storage solver s res) (operand side) word =
      storage solver { s with held := Function.update s.held side word } res := by
  unfold storage arithmeticStorage
  rw [LPCallMachine.update_inner, LPCallMachine.update_inner]
  congr 2
  funext k
  rcases k with k | k
  · by_cases h : k = side
    · subst k
      simp [operandStorage]
    · simp [operandStorage, Function.update, h]
  · simp [operandStorage, Function.update]

theorem update_slot (solver : KhachiyanBinarySolver) {R : Type} [DecidableEq R]
    (s : RegisterState R) (res : List Bool) (r : R) (value : ℚ) :
    Function.update (storage solver s res) (slot r) (encodeRational value) =
      storage solver { s with bank := Function.update s.bank r value } res := by
  unfold storage
  rw [LPCallMachine.update_outer]
  congr 1
  funext k
  rcases k with k | k
  · by_cases h : k = r
    · subst k
      simp [bankStorage]
    · simp [bankStorage, Function.update, h]
  · simp [bankStorage, Function.update]

theorem update_reply (solver : KhachiyanBinarySolver) {R : Type} [DecidableEq R]
    (s : RegisterState R) (res next : List Bool) :
    Function.update (storage solver s res) reply (next.map solver.machine.outputAlphabet.symm) =
      storage solver s next := by
  unfold storage arithmeticStorage
  rw [LPCallMachine.update_inner, LPCallMachine.update_outer, LPCallMachine.update_inner]
  simp [isolatedStack, Function.update_idem]

theorem initial_storage (solver : KhachiyanBinarySolver) (op : AtanhOperation) (x y : ℚ) :
    (executionInitial solver op x y).stk = arithmeticStorage solver (operands (encodeRational x) (encodeRational y)) [] := by
  rw [arithmeticStorage, List.map_nil, isolatedStack_nil]
  funext k
  change ArithmeticStack solver at k
  rcases k with (side | (w | ⟨⟩)) | (j | ⟨⟩)
  · rfl
  · cases w <;> rfl
  · rfl
  · rfl
  · rfl

theorem final_storage (solver : KhachiyanBinarySolver) (op : AtanhOperation) (x y : ℚ) :
    (executionFinal solver op x y).stk = arithmeticStorage solver (operands (encodeRational x) (encodeRational y))
      (encodeRational (op.eval x y)) := by
  let sent := (rationalPrimitiveLP op x y).encode
  let saved : TapeTemplate.Track Bool → List Bool :=
    (RationalPrimitiveTemplate.finished op (encodeRational x) (encodeRational y) sent).stk
  funext k
  change ArithmeticStack solver at k
  rcases k with (side | (w | ⟨⟩)) | (j | ⟨⟩)
  · change Function.update saved TapeTemplate.outputTape ([] : List Bool) (.inl side) = _
    rw [Function.update_of_ne Sum.inl_ne_inr]
    rfl
  · cases w <;> rfl
  · change Function.update saved TapeTemplate.outputTape ([] : List Bool) TapeTemplate.outputTape = _
    rw [Function.update_self]
    rfl
  · change (haltList solver.machine.tm _).stk j = _
    rw [halt_stacks]
    rfl
  · rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters
