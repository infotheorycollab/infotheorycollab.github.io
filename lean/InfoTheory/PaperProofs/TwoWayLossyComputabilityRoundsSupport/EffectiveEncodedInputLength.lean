import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryAdditionWords
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterControl

/-! # Count the binary input and restore it unchanged -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.EncodedInputLength

open Computability StateTransition Turing RationalRegisters TimedTransducer

private def increment : List Bool → List Bool
  | [] => [true]
  | false :: tail => true :: tail
  | true :: tail => false :: increment tail

private theorem addZero (word : List Bool) : BinaryAddition.addWords false word [] = word := by
  induction word with
  | nil => simp [BinaryAddition.addWords]
  | cons b tail ih => cases b <;> simp [BinaryAddition.addWords, BinaryAddition.digit, BinaryAddition.nextCarry, ih]

private theorem increment_add (word : List Bool) : increment word = BinaryAddition.addWords true word [] := by
  induction word with
  | nil => simp [increment, BinaryAddition.addWords]
  | cons b tail ih => cases b <;> simp [increment, BinaryAddition.addWords, BinaryAddition.digit,
      BinaryAddition.nextCarry, addZero, ih]

private theorem increment_exact (n : ℕ) : increment (encodeNat n) = encodeNat (n + 1) := by
  rw [increment_add]
  have h := BinaryAddition.addWords_canonical true (encodeNat n) [] (BinaryAddition.encodeNat_canonical n)
    (by simp [BinaryAddition.Canonical])
  simpa [BinaryAddition.addWords_value, BinaryAddition.wordValue_encodeNat, BinaryAddition.wordValue, Bool.toNat] using
    (BinaryAddition.encodeNat_wordValue _ h).symm

theorem count_length_le (n : ℕ) : (encodeNat n).length ≤ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [← increment_exact, increment_add]
    exact (BinaryAddition.addWords_length true (encodeNat n) []).trans (by simpa using Nat.add_le_add_right ih 1)

inductive Tape where
  | source | reversed | count | carry
  deriving DecidableEq

instance : Fintype Tape := ⟨{.source, .reversed, .count, .carry}, by intro t; cases t <;> simp⟩

inductive Phase where
  | read | increment | putBack | restore
  deriving DecidableEq

instance : Fintype Phase := ⟨{.read, .increment, .putBack, .restore}, by intro p; cases p <;> simp⟩

abbrev Alphabet (_ : Tape) := Bool
abbrev Code := TM2.Stmt Alphabet Phase (Option Bool)

private def go (next : Phase) : Code := .load (fun _ => none) (.goto fun _ => next)

private def code : Phase → Code
  | .read => .pop .source (fun _ bit => bit)
    (.branch Option.isNone (go .restore)
      (.push .reversed (fun bit => bit.getD false) (go .increment)))
  | .increment => .pop .count (fun _ bit => bit)
    (.branch (fun bit => bit.getD false)
      (.push .carry (fun _ => false) (go .increment))
      (.push .count (fun _ => true) (go .putBack)))
  | .putBack => .pop .carry (fun _ bit => bit)
    (.branch Option.isNone (go .read)
      (.push .count (fun bit => bit.getD false) (go .putBack)))
  | .restore => .pop .reversed (fun _ bit => bit)
    (.branch Option.isNone (.load (fun _ => none) .halt)
      (.push .source (fun bit => bit.getD false) (go .restore)))

/-- Count by incrementing a canonical LSB-first word. Restore the original
input tape verbatim before returning. -/
def routine : Routine Alphabet where
  Label := Phase
  State := Option Bool
  entry := .read
  initialState := none
  finalState := none
  code := code

def tapes (source reversed count carry : List Bool) : Tape → List Bool
  | .source => source
  | .reversed => reversed
  | .count => count
  | .carry => carry

private def configuration (phase : Option Phase) (source reversed count carry : List Bool) : TM2.Cfg Alphabet Phase (Option Bool) :=
  ⟨phase, none, tapes source reversed count carry⟩

private theorem read_bit (b : Bool) (source reversed count : List Bool) :
    TM2.step code (configuration (some .read) (b :: source) reversed count []) =
      some (configuration (some .increment) source (b :: reversed) count []) := by
  simp [code, configuration, TM2.step, TM2.stepAux, tapes, go]
  funext t
  cases t <;> rfl

private theorem read_end (reversed count : List Bool) :
    TM2.step code (configuration (some .read) [] reversed count []) =
      some (configuration (some .restore) [] reversed count []) := by
  simp [code, configuration, TM2.step, TM2.stepAux, tapes, go]

private theorem increment_true (source reversed count carry : List Bool) :
    TM2.step code (configuration (some .increment) source reversed (true :: count) carry) =
      some (configuration (some .increment) source reversed count (false :: carry)) := by
  simp [code, configuration, TM2.step, TM2.stepAux, tapes, go]
  funext t
  cases t <;> rfl

private theorem increment_false (source reversed count carry : List Bool) :
    TM2.step code (configuration (some .increment) source reversed (false :: count) carry) =
      some (configuration (some .putBack) source reversed (true :: count) carry) := by
  simp [code, configuration, TM2.step, TM2.stepAux, tapes, go]
  funext t
  cases t <;> rfl

private theorem increment_end (source reversed carry : List Bool) :
    TM2.step code (configuration (some .increment) source reversed [] carry) =
      some (configuration (some .putBack) source reversed [true] carry) := by
  simp [code, configuration, TM2.step, TM2.stepAux, tapes, go]
  funext t
  cases t <;> rfl

private theorem putBack_bit (b : Bool) (source reversed count carry : List Bool) :
    TM2.step code (configuration (some .putBack) source reversed count (b :: carry)) =
      some (configuration (some .putBack) source reversed (b :: count) carry) := by
  simp [code, configuration, TM2.step, TM2.stepAux, tapes, go]
  funext t
  cases t <;> rfl

private theorem putBack_end (source reversed count : List Bool) :
    TM2.step code (configuration (some .putBack) source reversed count []) =
      some (configuration (some .read) source reversed count []) := by
  simp [code, configuration, TM2.step, TM2.stepAux, tapes, go]

private theorem restore_bit (b : Bool) (source reversed count : List Bool) :
    TM2.step code (configuration (some .restore) source (b :: reversed) count []) =
      some (configuration (some .restore) (b :: source) reversed count []) := by
  simp [code, configuration, TM2.step, TM2.stepAux, tapes, go]
  funext t
  cases t <;> rfl

private theorem restore_end (source count : List Bool) :
    TM2.step code (configuration (some .restore) source [] count []) =
      some (configuration none source [] count []) := by
  simp [code, configuration, TM2.step, TM2.stepAux, tapes]

private def putBackInTime (source reversed count carry : List Bool) :
    EvalsToInTime (TM2.step code) (configuration (some .putBack) source reversed count carry)
      (some (configuration (some .read) source reversed (carry.reverse ++ count) [])) (carry.length + 1) := by
  induction carry generalizing count with
  | nil => exact oneStep (putBack_end source reversed count)
  | cons b tail ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (tail.length + 1)] using
      thenRun (oneStep (putBack_bit b source reversed count tail)) (ih (b :: count))

private def incrementInTime (source reversed count carry : List Bool) :
    EvalsToInTime (TM2.step code) (configuration (some .increment) source reversed count carry)
      (some (configuration (some .read) source reversed (carry.reverse ++ increment count) []))
        (2 * count.length + carry.length + 2) := by
  induction count generalizing carry with
  | nil =>
    simpa [increment, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      thenRun (oneStep (increment_end source reversed carry)) (putBackInTime source reversed [true] carry)
  | cons b rest ih =>
    cases b
    · exact enlargeTime (thenRun (oneStep (increment_false source reversed rest carry))
        (putBackInTime source reversed (true :: rest) carry)) (by simp; omega)
    · have h := thenRun (oneStep (increment_true source reversed rest carry)) (ih (false :: carry))
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] at h
      simp only [increment, List.length_cons]
      exact enlargeTime h (by omega)

private def restoreInTime (source reversed count : List Bool) :
    EvalsToInTime (TM2.step code) (configuration (some .restore) source reversed count [])
      (some (configuration none (reversed.reverse ++ source) [] count [])) (reversed.length + 1) := by
  induction reversed generalizing source with
  | nil => exact oneStep (restore_end source count)
  | cons b tail ih =>
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1 (tail.length + 1)] using
      thenRun (oneStep (restore_bit b source tail count)) (ih (b :: source))

private def readInTime (source reversed : List Bool) (n : ℕ) :
    EvalsToInTime (TM2.step code) (configuration (some .read) source reversed (encodeNat n) [])
      (some (configuration (some .restore) [] (source.reverse ++ reversed) (encodeNat (n + source.length)) []))
      (source.length * (2 * (n + source.length) + 3) + 1) := by
  induction source generalizing reversed n with
  | nil => simpa using oneStep (read_end reversed (encodeNat n))
  | cons b tail ih =>
    have iter := thenRun (oneStep (read_bit b tail reversed (encodeNat n)))
      (incrementInTime tail (b :: reversed) (encodeNat n) [])
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero, increment_exact] at iter
    have actual := thenRun iter (ih (b :: reversed) (n + 1))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    rw [show n + (tail.length + 1) = n + 1 + tail.length by omega]
    refine enlargeTime actual ?_
    rw [Nat.add_mul]
    have h := count_length_le n
    omega

/-- The count includes every encoded tolerance bit, and the original input is
still available at the end. The stored count is canonical binary. -/
def inTime (source : List Bool) :
    routine.Runs (tapes source [] [] []) (tapes source [] (encodeNat source.length) [])
      (source.length * (2 * source.length + 3) + source.length + 2) := by
  have first := readInTime source [] 0
  simp only [List.append_nil, Nat.zero_add] at first
  have last := restoreInTime [] source.reverse (encodeNat source.length)
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at last
  change EvalsToInTime (TM2.step code) (configuration (some .read) source [] (encodeNat 0) []) _ _
  exact enlargeTime (thenRun first last) (by omega)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.EncodedInputLength
