import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPEncoding

/-! # Exact register evaluation of the simplex and direction grid coordinates -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCoordinates

abbrev Register (d : ℕ) := (Fin d ⊕ Fin d) ⊕ Unit

abbrev raw {d : ℕ} (i : Fin d) : Register d := .inl (.inl i)
abbrev point {d : ℕ} (i : Fin d) : Register d := .inl (.inr i)
abbrev denominator {d : ℕ} : Register d := .inr ()

private def block {d : ℕ} (direction : Bool) (i : Fin d) : List (Instruction (Register d)) :=
  if direction then
    [⟨.sub, raw i, denominator, point i⟩, ⟨.div, point i, denominator, point i⟩]
  else [⟨.div, raw i, denominator, point i⟩]

def code (d : ℕ) (direction : Bool) : List (Instruction (Register d)) :=
  (List.finRange d).flatMap (block direction)

def value {d : ℕ} (direction : Bool) (bank : Register d → ℚ) (i : Fin d) : ℚ :=
  (if direction then bank (raw i) - bank denominator else bank (raw i)) / bank denominator

private theorem block_result {d : ℕ} (direction : Bool) (bank : Register d → ℚ) (i : Fin d) :
    (block direction i).foldl (fun b op => op.execute b) bank =
      Function.update bank (point i) (value direction bank i) := by
  cases direction <;>
    simp [block, Instruction.execute, value, AtanhOperation.eval, Function.update_idem]

private theorem sweep_result {d : ℕ} (direction : Bool) (indices : List (Fin d)) (bank : Register d → ℚ) :
    let output := (indices.flatMap (block direction)).foldl (fun b op => op.execute b) bank
    (∀ i, output (point i) = if i ∈ indices then value direction bank i else bank (point i)) ∧
      (∀ i, output (raw i) = bank (raw i)) ∧ output denominator = bank denominator := by
  induction indices generalizing bank with
  | nil => simp
  | cons i rest ih =>
    simp only [List.flatMap_cons, List.foldl_append, block_result]
    let ready := Function.update bank (point i) (value direction bank i)
    obtain ⟨hPoint, hRaw, hDen⟩ := ih ready
    have hValues (j : Fin d) : value direction ready j = value direction bank j := by
      simp [value, ready]
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [hPoint, hValues]
      by_cases hj : j ∈ rest
      · simp [hj]
      · by_cases hji : j = i
        · subst j
          simp [hj, ready]
        · simp [hj, hji, ready]
    · intro j
      rw [hRaw]
      simp [ready]
    · rw [hDen]
      simp [ready]

/-- All output slots have the exact coordinate values and the original numerator
and denominator slots are preserved. -/
theorem coordinates_exact {d : ℕ} (direction : Bool) (state : RegisterState (Register d)) :
    let out := (sequenceResult (code d direction) state).bank
    (∀ i, out (point i) = value direction state.bank i) ∧
      (∀ i, out (raw i) = state.bank (raw i)) ∧ out denominator = state.bank denominator := by
  simp only [sequenceResult_bank, code]
  simpa using sweep_result direction (List.finRange d) state.bank

theorem simplex_exact {k l N : ℕ} (m : BernsteinSimplexNumerators k l N)
    (state : RegisterState (Register ((k - 1) + (l - 1))))
    (nums : ∀ i, state.bank (raw i) = ((m.val i).val : ℚ)) (denom : state.bank denominator = (N : ℚ))
    (i : Fin ((k - 1) + (l - 1))) :
    (sequenceResult (code ((k - 1) + (l - 1)) false) state).bank (point i) = bernsteinSimplexPoint m i := by
  rw [(coordinates_exact false state).1 i]
  simp [value, nums, denom, bernsteinSimplexPoint]

theorem direction_exact {b J : ℕ} (m : BernsteinDirectionNumerators b J) (state : RegisterState (Register b))
    (nums : ∀ i, state.bank (raw i) = ((m.val i).val : ℚ)) (denom : state.bank denominator = (J : ℚ))
    (i : Fin b) :
    (sequenceResult (code b true) state).bank (point i) = bernsteinDirectionPoint m i := by
  rw [(coordinates_exact true state).1 i]
  simp [value, nums, denom, bernsteinDirectionPoint]

/-- For fixed alphabet sizes the coordinate instruction list is finite and fixed. -/
def inTime {d : ℕ} (solver : KhachiyanBinarySolver) (direction : Bool) (state : RegisterState (Register d))
    {B : ℕ} (fits : BankFits B state) :
    (routine solver (code d direction)).Runs (memory solver state) (memory solver (sequenceResult (code d direction) state))
      ((code d direction).length * stepBudget solver (listHeight (code d direction).length B) + 1) :=
  fixedListInTime solver (code d direction) state fits

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCoordinates
