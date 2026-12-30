import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalOperationBinary

/-! # Digit-scan budgets for binary rational instructions -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Charge the digit scans of the binary arithmetic routine. Each division
digit and each shift-and-add digit may scan its working registers a fixed
number of times. The final allowance handles sign and addition operations. -/
def AtanhArithmeticStep.binaryScanBudget (B : ℕ) (s : AtanhArithmeticStep) : ℕ :=
  let W := 2 * B + 2
  ((s.executeBinaryEvaluation B).2 * W + 3 * (B + 1) + 6) * (12 * (W + 1))

theorem AtanhArithmeticStep.binaryScanBudget_le (B : ℕ) (s : AtanhArithmeticStep) :
    s.binaryScanBudget B ≤ 100 * (2 * B + 3) ^ 3 := by
  let W := 2 * B + 2
  let L := W + 1
  have hL : 1 ≤ L := by dsimp [L, W]; omega
  have hW : W ≤ L := Nat.le_succ W
  have hRest : 3 * (B + 1) + 6 ≤ 6 * L := by dsimp [L, W]; omega
  have hDiv : (s.executeBinaryEvaluation B).2 * W ≤ (2 * L) * L := by
    calc
      _ ≤ (2 * W + 2) * W := s.executeBinary_divisionDigits_le B
      _ ≤ (2 * L) * L := Nat.mul_le_mul (by dsimp [L]; omega) hW
  have hLinear : 6 * L ≤ 6 * L * L := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (6 * L) hL
  have hScans : (s.executeBinaryEvaluation B).2 * W + 3 * (B + 1) + 6 ≤ 8 * L * L := by
    calc
      _ ≤ (2 * L) * L + 6 * L := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add hDiv hRest
      _ ≤ (2 * L) * L + 6 * L * L := Nat.add_le_add_left hLinear _
      _ = 8 * L * L := by ring
  change _ * (12 * L) ≤ 100 * L ^ 3
  calc
    _ ≤ (8 * L * L) * (12 * L) := Nat.mul_le_mul_right _ hScans
    _ = 96 * L ^ 3 := by ring
    _ ≤ 100 * L ^ 3 := Nat.mul_le_mul_right _ (by decide)

/-- Cost of the recorded rational arithmetic instructions at a common width. -/
def rationalTraceBinaryScanBudget (B : ℕ) (trace : List AtanhArithmeticStep) : ℕ :=
  (trace.map fun s => s.binaryScanBudget B).sum

theorem rationalTraceBinaryScanBudget_le (B : ℕ) (trace : List AtanhArithmeticStep) :
    rationalTraceBinaryScanBudget B trace ≤ trace.length * (100 * (2 * B + 3) ^ 3) := by
  induction trace with
  | nil => simp [rationalTraceBinaryScanBudget]
  | cons s tail ih =>
    have hs := s.binaryScanBudget_le B
    rw [rationalTraceBinaryScanBudget, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add hs ih).trans_eq (Nat.add_comm _ _)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
