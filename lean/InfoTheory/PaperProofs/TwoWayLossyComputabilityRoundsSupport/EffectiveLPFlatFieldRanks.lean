import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPFieldOrder

/-! # Exact flat LP field positions -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPFlatField

/-- Position tags `0`, `1`, and `2` identify an objective coefficient, a matrix coefficient, and a right-hand side. -/
structure Words where
  tag : ℕ
  row : ℕ
  column : ℕ

def words (columnCount ordinal : ℕ) : Words :=
  if ordinal < columnCount then ⟨0, 0, ordinal⟩ else
    let offset := ordinal - columnCount
    let row := offset / (columnCount + 1)
    let column := offset % (columnCount + 1)
    ⟨if column = columnCount then 2 else 1, row, column⟩

/-- Interpret an already-decoded address against the LP without reinterpreting its ordinal. -/
def Words.value (w : Words) (lp : EncodedRationalLP) : ℚ :=
  if w.tag = 0 then
    if hc : w.column < lp.numVariables then lp.objective ⟨w.column, hc⟩ else 0
  else if hr : w.row < lp.numConstraints then
    if w.tag = 2 then lp.rhs ⟨w.row, hr⟩
    else if hc : w.column < lp.numVariables then lp.coef ⟨w.row, hr⟩ ⟨w.column, hc⟩ else 0
  else 0

/-- The field uses the bounds needed by its objective, matrix or RHS consumer. -/
def Words.Within (w : Words) (columnCount constraints : ℕ) : Prop :=
  match w.tag with
  | 0 => w.column < columnCount
  | 1 => w.row < constraints ∧ w.column < columnCount
  | 2 => w.row < constraints ∧ w.column = columnCount
  | _ => False

private theorem row_lt {ordinal columnCount constraints : ℕ}
    (hStart : columnCount ≤ ordinal) (h : ordinal < columnCount + constraints * (columnCount + 1)) :
    (ordinal - columnCount) / (columnCount + 1) < constraints := by
  have hp : 0 < columnCount + 1 := Nat.succ_pos _
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  omega

theorem words_within {ordinal columnCount constraints : ℕ}
    (h : ordinal < columnCount + constraints * (columnCount + 1)) : (words columnCount ordinal).Within columnCount constraints := by
  by_cases ho : ordinal < columnCount
  · simp [words, Words.Within, ho]
  · have hr := row_lt (Nat.le_of_not_gt ho) h
    have hc : (ordinal - columnCount) % (columnCount + 1) < columnCount + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    by_cases he : (ordinal - columnCount) % (columnCount + 1) = columnCount
    · simp [words, Words.Within, ho, hr, he]
    · have hlt : (ordinal - columnCount) % (columnCount + 1) < columnCount := by omega
      simp [words, Words.Within, ho, hr, he, hlt]

/-- Raw ordinal quotient and remainder agree with the serializer's exact field order. -/
theorem words_value (lp : EncodedRationalLP)
    (i : Fin (lp.numVariables + lp.numConstraints * (lp.numVariables + 1))) :
    (words lp.numVariables i.val).value lp = lp.flatEntry i := by
  rw [EncodedRationalLP.flatEntry_ordinal]
  by_cases ho : i.val < lp.numVariables
  · simp [words, Words.value, ho]
  · have hr := row_lt (Nat.le_of_not_gt ho) i.isLt
    have hc : (i.val - lp.numVariables) % (lp.numVariables + 1) < lp.numVariables + 1 :=
      Nat.mod_lt _ (Nat.succ_pos _)
    by_cases he : (i.val - lp.numVariables) % (lp.numVariables + 1) = lp.numVariables
    · simp [words, Words.value, EncodedRationalLP.rowEntry, ho, hr, he]
    · have hlt : (i.val - lp.numVariables) % (lp.numVariables + 1) < lp.numVariables := by omega
      simp [words, Words.value, EncodedRationalLP.rowEntry, ho, hr, he, hlt]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPFlatField
