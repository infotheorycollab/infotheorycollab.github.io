import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPStreamRoutine

/-! # Exact order and transfer charges of the streamed LP tape -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPStreamAppend

private theorem reverse_fields (fields : List ℚ) (reversed : List Bool) :
    fields.foldl (fun output q => (encodeRational q).reverse ++ output) reversed =
      (fields.flatMap encodeRational).reverse ++ reversed := by
  induction fields generalizing reversed with
  | nil => rfl
  | cons q fields ih =>
    simp only [List.foldl_cons, ih, List.flatMap_cons, List.reverse_append, List.append_assoc]

/-- The variable count and then the constraint count are pushed before any
objective or coefficient field. -/
def headerBuffer (lp : EncodedRationalLP) : List Bool :=
  (encodeSizedNat lp.numConstraints).reverse ++ (encodeSizedNat lp.numVariables).reverse

/-- The accumulator after emitting the objective, each constraint row, and its right-hand side. -/
def finishedBuffer (lp : EncodedRationalLP) : List Bool :=
  lp.entries.foldl (fun output q => (encodeRational q).reverse ++ output) (headerBuffer lp)

theorem finishedBuffer_reverse (lp : EncodedRationalLP) : (finishedBuffer lp).reverse = lp.encode := by
  rw [finishedBuffer, reverse_fields]
  simp [headerBuffer, EncodedRationalLP.encode, List.reverse_append, List.append_assoc]

private theorem field_transfer_sum (fields : List ℚ) :
    (fields.map (fun q => 2 * (encodeRational q).length + 2)).sum =
      2 * (fields.flatMap encodeRational).length + 2 * fields.length := by
  induction fields with
  | nil => rfl
  | cons q fields ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, List.length_cons, ih]
    omega

/-- Sum the verified transfer charges for the headers, all rational fields,
and one reversal at the end of the stream. Coefficient calculation is separate. -/
def transferBudget (lp : EncodedRationalLP) : ℕ :=
  (2 * (encodeSizedNat lp.numVariables).length + 10) + (2 * (encodeSizedNat lp.numConstraints).length + 10) +
  (lp.entries.map (fun q => 2 * (encodeRational q).length + 2)).sum + (2 * (finishedBuffer lp).length + 2)

theorem transferBudget_eq (lp : EncodedRationalLP) :
    transferBudget lp = 4 * lp.encode.length + 2 * lp.entries.length + 22 := by
  have hLength := congrArg List.length (finishedBuffer_reverse lp)
  simp only [List.length_reverse] at hLength
  unfold transferBudget
  rw [field_transfer_sum, hLength]
  simp only [EncodedRationalLP.encode, List.length_append]
  omega

/-- The streaming and final reversal overhead is polynomial in the matrix dimensions
and the maximum encoded coefficient length. -/
theorem transferBudget_le (lp : EncodedRationalLP) {V R W : ℕ}
    (hV : lp.numVariables ≤ V) (hR : lp.numConstraints ≤ R) (hW : lp.maxBitLength ≤ W) :
    transferBudget lp ≤ 4 * (2 * (V + R) + 2 + (V + R * (V + 1)) * W) + 2 * (V + R * (V + 1)) + 22 := by
  have hEntries : lp.numVariables + lp.numConstraints * (lp.numVariables + 1) ≤ V + R * (V + 1) := by
    gcongr
  have hData := Nat.mul_le_mul hEntries hW
  have hLength := lp.encoded_length_le
  rw [transferBudget_eq, EncodedRationalLP.entries_length]
  omega

/-- Reverse the fully assembled stream into the solver input position in
linear bit time. Other tapes still hold the producer's data. -/
def finishInTime {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    (r : SolverResultTransfer.Layout Γ) (storage : ∀ k, List (Γ k)) (lp : EncodedRationalLP)
    (hSource : storage r.source = (finishedBuffer lp).map r.sourceAlphabet.symm)
    (hInput : storage r.destination = []) (hScratch : storage r.scratch = []) :
    (coefficientRoutine r).Runs storage
      (Function.update storage r.destination (lp.encode.map r.destinationAlphabet.symm))
      (2 * lp.encode.length + 2) := by
  have run := coefficientInTime r storage (finishedBuffer lp) [] hSource (by simpa using hInput) hScratch
  have length := congrArg List.length (finishedBuffer_reverse lp)
  simp only [List.length_reverse] at length
  simpa only [List.append_nil, finishedBuffer_reverse, length] using run

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.LPStreamAppend
