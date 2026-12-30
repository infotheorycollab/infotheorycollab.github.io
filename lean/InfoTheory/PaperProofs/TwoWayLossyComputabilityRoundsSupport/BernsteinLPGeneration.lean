import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinWork
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPSerialization

/-! # Finite row traversal and tape emission for a Bernstein LP -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticWork

open scoped BigOperators

/-- Mixed-radix digit powers, quotients, and remainders for one tensor column. -/
def bernsteinColumnIndexSteps (d : ℕ) : ℕ := d * (d + 2)

/-- Padded row decoder budget. Disjoint sums use a comparison and subtraction,
products use quotient and remainder, and at most two mixed-radix passes decode
the digits. The grid tests sum state coordinates and check direction endpoints. -/
def bernsteinRowIndexSteps (d : ℕ) : ℕ := 2 * bernsteinColumnIndexSteps d + 8 * d + 28

def bernsteinObjectiveWork {k l n : ℕ}
    (col : BernsteinLPColumn ((k - 1) + (l - 1)) n) : ArithmeticWork ℚ :=
  tensorWeight (fun _ => n) (bernsteinUniformPoint k l)
    (fun j => exact (bernsteinUnitColumn col j : ℚ))

@[simp] theorem bernsteinObjectiveWork_result {k l n : ℕ}
    (col : BernsteinLPColumn ((k - 1) + (l - 1)) n) :
    (bernsteinObjectiveWork col).result =
      bernsteinTensorMap (fun _ => n) (bernsteinUniformPoint k l)
        (bernsteinUnitColumn col) := by
  simp [bernsteinObjectiveWork, exact]

def bernsteinObjectiveSteps (d n : ℕ) : ℕ :=
  (n + 1) ^ d * (d * (4 * n + 9) + 2)

theorem bernsteinObjectiveWork_steps {k l n : ℕ}
    (col : BernsteinLPColumn ((k - 1) + (l - 1)) n) :
    (bernsteinObjectiveWork col).steps ≤ bernsteinObjectiveSteps ((k - 1) + (l - 1)) n := by
  simpa [bernsteinObjectiveWork, bernsteinObjectiveSteps] using
    (tensorWeight_bound (B := 0) (n := n) (fun _ => n) (fun _ => le_refl n)
      (bernsteinUniformPoint k l) (fun j => exact (bernsteinUnitColumn col j : ℚ))
      (fun _ => le_refl 0))

/-- Evaluate the signed right-hand side of each constraint. -/
def bernsteinRhsWork {k l n N J : ℕ} (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ArithmeticWork ℚ)
    (row : BernsteinLPRow k l n N J) : ArithmeticWork ℚ :=
  match row with
  | .inl _ => binary (· + ·) (exact M) (exact 1)
  | .inr (m, .inl _) =>
      unary Neg.neg (binary (· + ·) (F m) (binary (· / ·) (exact ε) (exact 8)))
  | .inr (_, .inr _) =>
      let d : ℚ := ((k - 1) + (l - 1) : ℕ)
      unary Neg.neg (binary (· / ·) (exact ε)
        (binary (· * ·) (exact 16) (binary (· + ·) (exact d) (exact 1))))

@[simp] theorem bernsteinRhsWork_result {k l n N J : ℕ} (hn : 2 ≤ n) (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ArithmeticWork ℚ)
    (row : BernsteinLPRow k l n N J) :
    (bernsteinRhsWork M ε F row).result =
      (mkRationalBernsteinLP k l n N J hn M ε (fun m => (F m).result)).rhs row := by
  rcases row with p | ⟨m, u | w⟩ <;> rfl

theorem bernsteinRhsWork_steps {k l n N J R : ℕ} (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ArithmeticWork ℚ)
    (hF : ∀ m, (F m).steps ≤ R) (row : BernsteinLPRow k l n N J) :
    (bernsteinRhsWork M ε F row).steps ≤ R + 4 := by
  rcases row with p | ⟨m, u | w⟩
  · simp [bernsteinRhsWork, binary, exact]
  · have h := hF m
    simp only [bernsteinRhsWork, unary, binary, exact]
    omega
  · simp [bernsteinRhsWork, unary, binary, exact]

/-- Evaluate a padded row in the solver's mixed-radix column order. -/
def bernsteinPaddedRowWork {k l n N J : ℕ} (hn : 2 ≤ n) (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ArithmeticWork ℚ)
    (i : Fin (paddedBernsteinRowCount k l n N J)) : ArithmeticWork (List ℚ) :=
  let d := (k - 1) + (l - 1)
  let row := paddedBernsteinRow i
  let A (j : Fin ((n + 1) ^ d)) := match row with
    | none => exact (0 : ℚ)
    | some r => matrixCoefficient hn r (finFunctionFinEquiv.symm j)
  let b := match row with
    | none => exact (0 : ℚ)
    | some r => bernsteinRhsWork M ε F r
  ⟨List.ofFn (fun j => (A j).result) ++ [b.result],
    bernsteinRowIndexSteps d + 5 * d + 1 + b.steps +
      ∑ j, (bernsteinColumnIndexSteps d + 15 * d + (A j).steps + 1)⟩

theorem bernsteinPaddedRowWork_result {k l n N J : ℕ} (hn : 2 ≤ n) (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ArithmeticWork ℚ)
    (i : Fin (paddedBernsteinRowCount k l n N J)) :
    let P := (mkRationalBernsteinLP k l n N J hn M ε (fun m => (F m).result)).toEncoded
    (bernsteinPaddedRowWork hn M ε F i).result = List.ofFn (P.coef i) ++ [P.rhs i] := by
  cases hr : paddedBernsteinRow i <;>
    simp [bernsteinPaddedRowWork, RationalBernsteinLP.toEncoded, hr, exact,
      bernsteinRhsWork_result hn M ε F, matrixCoefficient_result hn _ _ M ε (fun m => (F m).result)]

def bernsteinPaddedRowSteps (d n R : ℕ) : ℕ :=
  bernsteinRowIndexSteps d + 5 * d + 1 + (R + 4) +
    (n + 1) ^ d * (bernsteinColumnIndexSteps d + 15 * d + matrixEntryOperations d n + 1)

theorem bernsteinPaddedRowWork_steps {k l n N J R : ℕ} (hn : 2 ≤ n) (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ArithmeticWork ℚ)
    (hF : ∀ m, (F m).steps ≤ R) (i : Fin (paddedBernsteinRowCount k l n N J)) :
    (bernsteinPaddedRowWork hn M ε F i).steps ≤ bernsteinPaddedRowSteps ((k - 1) + (l - 1)) n R := by
  let d := (k - 1) + (l - 1)
  let V := (n + 1) ^ d
  let A (j : Fin V) := match paddedBernsteinRow i with
    | none => exact (0 : ℚ)
    | some r => matrixCoefficient hn r (finFunctionFinEquiv.symm j)
  let b := match paddedBernsteinRow i with
    | none => exact (0 : ℚ)
    | some r => bernsteinRhsWork M ε F r
  have hA (j : Fin V) : (A j).steps ≤ matrixEntryOperations d n := by
    dsimp only [A]
    split
    · exact Nat.zero_le _
    · exact matrixCoefficient_bound hn _ _
  have hb : b.steps ≤ R + 4 := by
    dsimp only [b]
    split
    · exact Nat.zero_le _
    · exact bernsteinRhsWork_steps M ε F hF _
  have hsum : (∑ j : Fin V, (bernsteinColumnIndexSteps d + 15 * d + (A j).steps + 1)) ≤
      V * (bernsteinColumnIndexSteps d + 15 * d + matrixEntryOperations d n + 1) := by
    calc
      _ ≤ ∑ _ : Fin V, (bernsteinColumnIndexSteps d + 15 * d + matrixEntryOperations d n + 1) :=
        Finset.sum_le_sum fun j _ => Nat.succ_le_succ (Nat.add_le_add_left (hA j) _)
      _ = _ := by simp
  exact Nat.add_le_add (Nat.add_le_add_left hb _) hsum

/-- Emit the header, objective, and all padded rows, charging for the emitted
bits separately from the atomic arithmetic and index operations. -/
def bernsteinTapeWork {k l n N J : ℕ} (hn : 2 ≤ n) (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ArithmeticWork ℚ) : ArithmeticWork (List Bool) :=
  let d := (k - 1) + (l - 1)
  let V := (n + 1) ^ d
  let R := paddedBernsteinRowCount k l n N J
  let c (i : Fin V) := bernsteinObjectiveWork (k := k) (l := l) (finFunctionFinEquiv.symm i)
  let row (j : Fin R) := bernsteinPaddedRowWork hn M ε F j
  let values := List.ofFn (fun i => (c i).result) ++ (List.ofFn fun j => (row j).result).flatten
  let output := encodeSizedNat V ++ encodeSizedNat R ++ values.flatMap encodeRational
  ⟨output, 9 * d + 40 + (∑ i, (bernsteinColumnIndexSteps d + (c i).steps + 1)) +
    (∑ j, ((row j).steps + 1)) + 8 * output.length⟩

theorem bernsteinTapeWork_result {k l n N J : ℕ} (hn : 2 ≤ n) (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ArithmeticWork ℚ) :
    (bernsteinTapeWork (J := J) hn M ε F).result =
      (mkRationalBernsteinLP k l n N J hn M ε (fun m => (F m).result)).toEncoded.encode := by
  unfold bernsteinTapeWork EncodedRationalLP.encode EncodedRationalLP.entries
  simp only [bernsteinObjectiveWork_result, bernsteinPaddedRowWork_result]
  rfl

theorem bernsteinTapeWork_steps {k l n N J R : ℕ} (hn : 2 ≤ n) (M ε : ℚ)
    (F : BernsteinSimplexNumerators k l N → ArithmeticWork ℚ)
    (hF : ∀ m, (F m).steps ≤ R) :
    let d := (k - 1) + (l - 1)
    let V := (n + 1) ^ d
    let U := paddedBernsteinRowCount k l n N J
    let L := (mkRationalBernsteinLP k l n N J hn M ε (fun m => (F m).result)).toEncoded.encode.length
    (bernsteinTapeWork (J := J) hn M ε F).steps ≤ 9 * d + 40 +
      V * (bernsteinColumnIndexSteps d + bernsteinObjectiveSteps d n + 1) +
      U * (bernsteinPaddedRowSteps d n R + 1) + 8 * L := by
  let d := (k - 1) + (l - 1)
  let V := (n + 1) ^ d
  let U := paddedBernsteinRowCount k l n N J
  let c (i : Fin V) := bernsteinObjectiveWork (k := k) (l := l) (finFunctionFinEquiv.symm i)
  let row (j : Fin U) := bernsteinPaddedRowWork hn M ε F j
  have hc : (∑ i : Fin V, (bernsteinColumnIndexSteps d + (c i).steps + 1)) ≤
      V * (bernsteinColumnIndexSteps d + bernsteinObjectiveSteps d n + 1) := by
    calc
      _ ≤ ∑ _ : Fin V, (bernsteinColumnIndexSteps d + bernsteinObjectiveSteps d n + 1) :=
        Finset.sum_le_sum fun i _ => Nat.succ_le_succ (Nat.add_le_add_left
          (bernsteinObjectiveWork_steps (k := k) (l := l) (finFunctionFinEquiv.symm i)) _)
      _ = _ := by simp
  have hr : (∑ j : Fin U, ((row j).steps + 1)) ≤ U * (bernsteinPaddedRowSteps d n R + 1) := by
    calc
      _ ≤ ∑ _ : Fin U, (bernsteinPaddedRowSteps d n R + 1) :=
        Finset.sum_le_sum fun j _ => Nat.succ_le_succ (bernsteinPaddedRowWork_steps hn M ε F hF j)
      _ = _ := by simp
  change 9 * d + 40 + (∑ i : Fin V, (bernsteinColumnIndexSteps d + (c i).steps + 1)) +
    (∑ j : Fin U, ((row j).steps + 1)) + 8 * (bernsteinTapeWork (J := J) hn M ε F).result.length ≤ _
  rw [bernsteinTapeWork_result]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hc _) hr) _

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticWork
