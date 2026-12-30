import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalLP
import Mathlib.Tactic

/-! # Literal blocks and exact copies for fixed binary tape templates -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TapeTemplate

inductive CopyMode where
  | raw | negated | lengthPrefix
  deriving DecidableEq

inductive Piece (Field : Type) where
  | literal (bits : List Bool)
  | field (name : Field) (mode : CopyMode)

namespace Piece

def copy {Field : Type} (name : Field) : Piece Field := .field name .raw

def copyNegated {Field : Type} (name : Field) : Piece Field := .field name .negated

def lengthPrefix {Field : Type} (name : Field) : Piece Field := .field name .lengthPrefix

end Piece

/-- Negating a canonical rational changes its sign bit only for a nonzero numerator.
The second bit is the first symbol of the numerator's unary length prefix. -/
def negateWord : List Bool → List Bool
  | [] => []
  | sign :: tail => (sign.xor (tail.head?.getD false)) :: tail

private theorem encodeNat_nonempty {n : ℕ} (h : n ≠ 0) : Computability.encodeNat n ≠ [] := by
  intro he
  apply h
  simpa [he, Computability.decodeNat, Computability.decodeNum] using (Computability.decode_encodeNat n).symm

private theorem prefix_head (n : ℕ) (rest : List Bool) :
    ((encodeSizedNat n ++ rest).head?).getD false = decide (n ≠ 0) := by
  by_cases h : n = 0
  · subst n
    rfl
  · have hn := encodeNat_nonempty h
    have hLength : 0 < (Computability.encodeNat n).length := List.length_pos_iff.mpr hn
    cases he : (Computability.encodeNat n).length with
    | zero => omega
    | succ m => simp [encodeSizedNat, he, h, List.replicate_succ]

/-- The sign-copy operation matches the existing signed, self-delimiting rational codec. -/
theorem negateWord_encodeRational (q : ℚ) : negateWord (encodeRational q) = encodeRational (-q) := by
  simp only [encodeRational, negateWord, Rat.neg_num, Rat.neg_den, Int.natAbs_neg, prefix_head]
  congr 1
  by_cases hz : q.num = 0
  · simp [hz]
  · have habs : q.num.natAbs ≠ 0 := by simpa using hz
    by_cases hneg : q.num < 0
    · have hq : q ≤ 0 := (lt_of_not_ge fun hn => (not_le_of_gt hneg) (Rat.num_nonneg.mpr hn)).le
      simp [habs, hneg, hq]
    · have hq : 0 < q := lt_of_le_of_ne (Rat.num_nonneg.mp (le_of_not_gt hneg))
        (Ne.symm (Rat.num_ne_zero.mp hz))
      simp [habs, hneg, hq]

/-- Produce one unary size prefix while leaving the binary payload available to copy. -/
def unaryLengthPrefix (bits : List Bool) : List Bool := bits.map (fun _ => true) ++ [false]

theorem unaryLengthPrefix_encodeNat (n : ℕ) :
    unaryLengthPrefix (Computability.encodeNat n) ++ Computability.encodeNat n = encodeSizedNat n := by
  simp only [unaryLengthPrefix, encodeSizedNat, List.map_const']

/-- The exact output of one template piece. -/
def Piece.output {Field : Type} (words : Field → List Bool) : Piece Field → List Bool
  | .literal bits => bits
  | .field name .raw => words name
  | .field name .negated => negateWord (words name)
  | .field name .lengthPrefix => unaryLengthPrefix (words name)

/-- The fixed program's intended binary output. -/
def output {Field : Type} (template : List (Piece Field)) (words : Field → List Bool) : List Bool :=
  template.flatMap (Piece.output words)

/-- Start a piece, read and restore its operand if needed, then advance to the next piece. -/
def Piece.stepBound {Field : Type} (words : Field → List Bool) : Piece Field → ℕ
  | .literal _ => 1
  | .field name _ => 2 * (words name).length + 3

/-- Piece traversal plus the final reversal to the external output tape. -/
def stepBound {Field : Type} (template : List (Piece Field)) (words : Field → List Bool) : ℕ :=
  (template.map (Piece.stepBound words)).sum + (output template words).length + 2

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.TapeTemplate
