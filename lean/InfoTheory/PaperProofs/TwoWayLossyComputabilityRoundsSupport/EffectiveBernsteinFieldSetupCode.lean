import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldSetupWidths

/-! # A finite register program for affine workspace heights -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

variable {R : Type} [DecidableEq R]

private def doubleWord (destination : R) : Instruction R :=
  ⟨.add, destination, destination, destination⟩

private def heightBlock (source one destination : R) (steps : ℕ) : List (Instruction R) :=
  ⟨.add, source, one, destination⟩ :: List.replicate steps (doubleWord destination)

/-- Finite instruction sequence, with program length determined by the alphabet and the chosen envelope. -/
def widthProgram (source one destination : R) : List ℕ → List (Instruction R)
  | [] => [⟨.mul, source, one, destination⟩]
  | head :: tail => heightBlock source one destination head ++ widthProgram destination one destination tail

omit [DecidableEq R] in
theorem widthProgram_destination (source one destination : R) (steps : List ℕ) {i : Instruction R}
    (h : i ∈ widthProgram source one destination steps) : i.destination = destination := by
  induction steps generalizing source with
  | nil =>
    simp only [widthProgram, List.mem_singleton] at h
    subst i
    rfl
  | cons head tail ih =>
    rw [widthProgram, List.mem_append] at h
    rcases h with hb | ht
    · simp only [heightBlock, List.mem_cons, List.mem_replicate] at hb
      rcases hb with e | ⟨_, e⟩ <;> subst i <;> rfl
    · exact ih _ ht

theorem result_append (a b : List (Instruction R)) (s : RegisterState R) :
    sequenceResult (a ++ b) s = sequenceResult b (sequenceResult a s) := by
  simp [sequenceResult, List.foldl_append]

private theorem doubled_value (s : RegisterState R) (destination : R) (steps : ℕ) :
    (sequenceResult (List.replicate steps (doubleWord destination)) s).bank destination =
      2 ^ steps * s.bank destination := by
  induction steps generalizing s with
  | zero => simp [sequenceResult]
  | succ m ih =>
    rw [List.replicate_succ]
    change (sequenceResult (List.replicate m (doubleWord destination)) (s.next (doubleWord destination))).bank
      destination = _
    rw [ih]
    simp only [RegisterState.next, doubleWord, Instruction.execute, AtanhOperation.eval, Function.update_self]
    rw [pow_succ]
    ring

private theorem heightBlock_value (source one destination : R) (steps B : ℕ) (s : RegisterState R)
    (hsource : s.bank source = (B : ℚ)) (hone : s.bank one = 1) :
    (sequenceResult (heightBlock source one destination steps) s).bank destination = (listHeight steps B : ℚ) := by
  unfold heightBlock
  change (sequenceResult (List.replicate steps (doubleWord destination))
    (s.next ⟨.add, source, one, destination⟩)).bank destination = _
  rw [doubled_value]
  simp [RegisterState.next, Instruction.execute, AtanhOperation.eval, hsource, hone, listHeight]

private theorem heightBlock_preserves (source one destination r : R) (steps : ℕ) (s : RegisterState R)
    (h : r ≠ destination) :
    (sequenceResult (heightBlock source one destination steps) s).bank r = s.bank r := by
  apply BernsteinRowValidity.result_other
  intro i hi
  simp only [heightBlock, List.mem_cons, List.mem_replicate] at hi
  rcases hi with e | ⟨_, e⟩ <;> subst i <;> exact h

theorem widthProgram_exact (source one destination : R) (steps : List ℕ) (B : ℕ) (s : RegisterState R)
    (hsource : s.bank source = (B : ℚ)) (hone : s.bank one = 1) (hne : one ≠ destination) :
    (sequenceResult (widthProgram source one destination steps) s).bank destination = (evaluateWidth steps B : ℚ) := by
  induction steps generalizing s source B with
  | nil =>
    simp [widthProgram, evaluateWidth, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, hsource, hone]
  | cons head tail ih =>
    rw [widthProgram, result_append]
    exact ih destination (listHeight head B) (sequenceResult (heightBlock source one destination head) s)
      (heightBlock_value source one destination head B s hsource hone)
      ((heightBlock_preserves source one destination one head s hne).trans hone)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
