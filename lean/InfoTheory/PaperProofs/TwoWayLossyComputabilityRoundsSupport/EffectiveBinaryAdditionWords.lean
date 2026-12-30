import Mathlib.Computability.Encoding
import Mathlib.Data.Num.Lemmas
import Mathlib.Tactic

/-! # Exact carry addition for Mathlib's least-significant-bit-first words -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BinaryAddition

open Computability

/-- The bit emitted for the current column. -/
def digit (carry left right : Bool) : Bool := (carry.xor left).xor right

/-- The carry sent into the next more significant column. -/
def nextCarry (carry left right : Bool) : Bool :=
  (left && right) || (carry && (left || right))

theorem column_value (carry left right : Bool) :
    (digit carry left right).toNat + 2 * (nextCarry carry left right).toNat =
      left.toNat + right.toNat + carry.toNat := by
  cases carry <;> cases left <;> cases right <;> decide

/-- LSB-first value of a bit list. -/
def wordValue : List Bool → ℕ
  | [] => 0
  | bit :: tail => bit.toNat + 2 * wordValue tail

/-- A canonical word is empty, or ends with a `true` in its most significant position. -/
def Canonical (word : List Bool) : Prop := word.getLast? ≠ some false

private theorem canonical_cons (bit : Bool) (tail : List Bool) :
    Canonical (bit :: tail) ↔ Canonical tail ∧ (tail = [] → bit = true) := by
  cases tail with
  | nil => cases bit <;> simp [Canonical]
  | cons b rest => simp [Canonical]

private theorem encodePosNum_canonical (n : PosNum) : Canonical (encodePosNum n) := by
  induction n with
  | one => simp [encodePosNum, Canonical]
  | bit0 n ih => exact (canonical_cons _ _).mpr ⟨ih, fun h => (encodePosNum_nonempty n h).elim⟩
  | bit1 n ih => exact (canonical_cons _ _).mpr ⟨ih, fun _ => rfl⟩

private theorem encodeNum_canonical (n : Num) : Canonical (encodeNum n) := by
  cases n with
  | zero => simp [encodeNum, Canonical]
  | pos n => exact encodePosNum_canonical n

theorem encodeNat_canonical (n : ℕ) : Canonical (encodeNat n) := encodeNum_canonical n

private theorem wordValue_encodePosNum (n : PosNum) : wordValue (encodePosNum n) = (n : ℕ) := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    simp only [encodePosNum, wordValue, Bool.toNat_false, PosNum.cast_bit0, ih]
    omega
  | bit1 n ih =>
    simp only [encodePosNum, wordValue, Bool.toNat_true, PosNum.cast_bit1, ih]
    omega

private theorem wordValue_encodeNum (n : Num) : wordValue (encodeNum n) = (n : ℕ) := by
  cases n with
  | zero => rfl
  | pos n => exact wordValue_encodePosNum n

theorem wordValue_encodeNat (n : ℕ) : wordValue (encodeNat n) = n :=
  (wordValue_encodeNum (n : Num)).trans (Num.to_of_nat n)

private def prependDigit (bit : Bool) (tail : List Bool) : List Bool :=
  if bit = false ∧ tail = [] then [] else bit :: tail

private theorem encodeNat_bit (bit : Bool) (n : ℕ) :
    encodeNat (Nat.bit bit n) = prependDigit bit (encodeNat n) := by
  unfold encodeNat
  rw [← Num.ofNat'_eq (Nat.bit bit n), Num.ofNat'_bit, Num.ofNat'_eq]
  generalize (n : Num) = k
  cases bit <;> cases k <;>
    simp [prependDigit, Num.bit0, Num.bit1, encodeNum, encodePosNum, encodePosNum_nonempty]

/-- The arithmetic value of a canonical word re-encodes to exactly that word. -/
theorem encodeNat_wordValue (word : List Bool) (canonical : Canonical word) :
    encodeNat (wordValue word) = word := by
  induction word with
  | nil => rfl
  | cons bit tail ih =>
    obtain ⟨hTail, hBit⟩ := (canonical_cons bit tail).mp canonical
    have hv : wordValue (bit :: tail) = Nat.bit bit (wordValue tail) := by
      cases bit <;> simp [wordValue, Nat.bit]
      omega
    rw [hv, encodeNat_bit, ih hTail]
    by_cases h : tail = []
    · simp [hBit h, prependDigit]
    · simp [prependDigit, h]

/-- Add two LSB-first lists, with an incoming carry. Missing high bits are zero. -/
def addWords (carry : Bool) (left right : List Bool) : List Bool :=
  match left, right with
  | [], [] => if carry then [true] else []
  | x :: xs, [] => digit carry x false :: addWords (nextCarry carry x false) xs []
  | [], y :: ys => digit carry false y :: addWords (nextCarry carry false y) [] ys
  | x :: xs, y :: ys => digit carry x y :: addWords (nextCarry carry x y) xs ys
termination_by left.length + right.length
decreasing_by
  all_goals simp_wf
  omega

private theorem addWords_eq_nil (carry : Bool) (left right : List Bool) :
    addWords carry left right = [] ↔ carry = false ∧ left = [] ∧ right = [] := by
  cases left <;> cases right <;> cases carry <;> simp [addWords]

theorem addWords_value (carry : Bool) (left right : List Bool) :
    wordValue (addWords carry left right) = wordValue left + wordValue right + carry.toNat := by
  induction left generalizing carry right with
  | nil =>
    induction right generalizing carry with
    | nil => cases carry <;> simp [addWords, wordValue, Bool.toNat]
    | cons y ys ih =>
      simp only [addWords, wordValue, ih]
      have h := column_value carry false y
      simp only [Bool.toNat_false, Nat.zero_add] at h
      omega
  | cons x xs ih =>
    cases right with
    | nil =>
      simp only [addWords, wordValue, ih]
      have h := column_value carry x false
      simp only [Bool.toNat_false, Nat.add_zero] at h
      omega
    | cons y ys =>
      simp only [addWords, wordValue, ih]
      have h := column_value carry x y
      omega

private theorem canonical_column (carry x y : Bool) (xs ys : List Bool)
    (tail : Canonical (addWords (nextCarry carry x y) xs ys))
    (positive : xs = [] → ys = [] → 0 < x.toNat + y.toNat + carry.toNat) :
    Canonical (digit carry x y :: addWords (nextCarry carry x y) xs ys) := by
  refine (canonical_cons _ _).mpr ⟨tail, fun hempty => ?_⟩
  obtain ⟨hc, hx, hy⟩ := (addWords_eq_nil _ _ _).mp hempty
  have h := column_value carry x y
  have hp := positive hx hy
  cases hd : digit carry x y with
  | false =>
    simp only [hd, hc, Bool.toNat_false, Nat.mul_zero, Nat.zero_add] at h
    omega
  | true => rfl

theorem addWords_canonical (carry : Bool) (left right : List Bool)
    (hLeft : Canonical left) (hRight : Canonical right) : Canonical (addWords carry left right) := by
  induction left generalizing carry right with
  | nil =>
    induction right generalizing carry with
    | nil => cases carry <;> simp [addWords, Canonical]
    | cons y ys ih =>
      obtain ⟨hy, hlast⟩ := (canonical_cons y ys).mp hRight
      rw [addWords]
      refine canonical_column carry false y [] ys (ih _ hy) fun _ hzero => ?_
      simp [hlast hzero, Bool.toNat]
  | cons x xs ih =>
    obtain ⟨hx, hlast⟩ := (canonical_cons x xs).mp hLeft
    cases right with
    | nil =>
      rw [addWords]
      refine canonical_column carry x false xs [] (ih _ [] hx hRight) fun hzero _ => ?_
      simp [hlast hzero, Bool.toNat]
    | cons y ys =>
      obtain ⟨hy, _⟩ := (canonical_cons y ys).mp hRight
      rw [addWords]
      refine canonical_column carry x y xs ys (ih _ ys hx hy) fun hzero _ => ?_
      simp [hlast hzero, Bool.toNat]

/-- The exact canonical bit word of the sum. -/
theorem addWords_encodeNat (left right : ℕ) :
    addWords false (encodeNat left) (encodeNat right) = encodeNat (left + right) := by
  let word := addWords false (encodeNat left) (encodeNat right)
  have h := encodeNat_wordValue word (addWords_canonical _ _ _ (encodeNat_canonical left) (encodeNat_canonical right))
  simpa only [word, addWords_value, wordValue_encodeNat, Bool.toNat_false, Nat.add_zero] using h.symm

/-- Addition emits at most one bit beyond the larger operand. -/
theorem addWords_length (carry : Bool) (left right : List Bool) :
    (addWords carry left right).length ≤ max left.length right.length + 1 := by
  induction left generalizing carry right with
  | nil =>
    induction right generalizing carry with
    | nil => cases carry <;> simp [addWords]
    | cons y ys ih =>
      simpa only [addWords, List.length_cons, List.length_nil, Nat.zero_max] using
        Nat.add_le_add_right (ih (nextCarry carry false y)) 1
  | cons x xs ih =>
    cases right with
    | nil =>
      simpa only [addWords, List.length_cons, List.length_nil, Nat.max_zero] using
        Nat.add_le_add_right (ih (nextCarry carry x false) []) 1
    | cons y ys =>
      simpa only [addWords, List.length_cons, Nat.add_max_add_right] using
        Nat.add_le_add_right (ih (nextCarry carry x y) ys) 1

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BinaryAddition
