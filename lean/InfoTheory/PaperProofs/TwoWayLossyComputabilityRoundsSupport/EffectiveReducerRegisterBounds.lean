import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Preservation of unwritten register fields -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters

variable {R : Type} [DecidableEq R]

/-- Every field outside the writes of the sequence keeps its exact value. -/
theorem sequenceResult_other (code : List (Instruction R)) (s : RegisterState R) (r : R)
    (unwritten : ∀ i ∈ code, r ≠ i.destination) : (sequenceResult code s).bank r = s.bank r := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change (sequenceResult rest (s.next i)).bank r = s.bank r
    rw [ih (s.next i) (fun j hj => unwritten j (List.mem_cons_of_mem _ hj))]
    exact Instruction.execute_other _ _ (unwritten i (List.mem_cons_self ..))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters
