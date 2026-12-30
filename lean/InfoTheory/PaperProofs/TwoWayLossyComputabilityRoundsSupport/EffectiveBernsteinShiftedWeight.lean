import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinScalarWeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterEmbedding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterGuard

/-! # Guarded Bernstein basis evaluation for a shifted column digit -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinShiftedWeight

inductive Argument where
  | column | shift | room
  deriving DecidableEq

instance : Fintype Argument := ⟨{.column, .shift, .room}, by intro a; cases a <;> simp⟩

abbrev Register := BernsteinWeight.Register ⊕ Argument

instance (solver : KhachiyanBinarySolver) : DecidableEq (Stack solver Register) :=
  RegisterEmbedding.stackDecidableEq solver

private def setup : List (Instruction Register) :=
  [⟨.sub, .inr .column, .inr .shift, .inl .index⟩,
   ⟨.sub, .inl .degree, .inl .index, .inr .room⟩,
   ⟨.sub, .inl .one, .inl .one, .inl .coefficient⟩]

private def scalarCode (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Register) :=
  RegisterEmbedding.routine solver (Routine.sequence (BernsteinInstruction.compile solver) BernsteinWeight.code)

private def checkRoom (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Register) :=
  NonnegativeGuard.routine (scalarCode solver) (slot (.inr .room)) (Equiv.refl Bool)

/-- Compute both validity tests before entering the scalar writer. The output
register starts at canonical zero and remains zero if the shift is outside the degree. -/
def routine (solver : KhachiyanBinarySolver) : Routine (Alphabet solver Register) :=
  (RationalRegisters.routine solver setup).followedBy
    (NonnegativeGuard.routine (checkRoom solver) (slot (.inl .index)) (Equiv.refl Bool))

private def projected (s : RegisterState Register) : RegisterState BernsteinWeight.Register :=
  ⟨fun r => s.bank (.inl r), s.held⟩

private def parameters (s : RegisterState Register) : Argument → ℚ := fun a => s.bank (.inr a)

@[simp] private theorem reconstruct (s : RegisterState Register) :
    RegisterEmbedding.state (projected s) (parameters s) = s := by
  rcases s with ⟨bank, held⟩
  change (⟨Sum.elim (fun r => bank (.inl r)) (fun r => bank (.inr r)), held⟩ : RegisterState Register) =
    ⟨bank, held⟩
  apply congrArg (fun b => (⟨b, held⟩ : RegisterState Register))
  funext r
  cases r <;> rfl

private def loaded (s : RegisterState Register) : RegisterState Register := sequenceResult setup s

private def computed (s : RegisterState Register) : RegisterState Register :=
  RegisterEmbedding.state
    (BernsteinWeight.code.foldl (fun b instruction => BernsteinInstruction.execute instruction b)
      (projected (loaded s))) (parameters (loaded s))

private theorem readSetup (s : RegisterState Register) (r : Register) :
    (loaded s).bank r = if r = .inl .coefficient then 0
      else if r = .inr .room then s.bank (.inl .degree) - (s.bank (.inr .column) - s.bank (.inr .shift))
      else if r = .inl .index then s.bank (.inr .column) - s.bank (.inr .shift) else s.bank r := by
  simp [loaded, setup, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, Function.update_apply]

def width (degree B : ℕ) : ℕ := BernsteinInstruction.scalarHeight degree BernsteinWeight.code.length (listHeight 3 B)

private def scalarTime (solver : KhachiyanBinarySolver) (degree B : ℕ) : ℕ :=
  BernsteinWeight.code.length * BernsteinInstruction.phaseBudget solver degree (width degree B) + 1

def time (solver : KhachiyanBinarySolver) (degree B : ℕ) : ℕ :=
  (3 * stepBudget solver (listHeight 3 B) + 1) + (scalarTime solver degree B + 3 + 3)

def output (s : RegisterState Register) (degree column shift : ℕ) : RegisterState Register :=
  if shift ≤ column ∧ column - shift ≤ degree then computed s else loaded s

structure Execution (solver : KhachiyanBinarySolver) (s : RegisterState Register) (degree column shift B : ℕ) (x : ℚ) where
  run : (routine solver).Runs (memory solver s) (memory solver (output s degree column shift)) (time solver degree B)
  fits : BankFits (width degree B) (output s degree column shift)
  exact_value : (output s degree column shift).bank (.inl .coefficient) =
    if shift ≤ column ∧ column - shift ≤ degree then bernsteinScalarWeight degree (column - shift) x else 0

private structure ScalarExecution (solver : KhachiyanBinarySolver) (s : RegisterState Register)
    (degree index B : ℕ) (x : ℚ) where
  run : (scalarCode solver).Runs (memory solver (loaded s)) (memory solver (computed s)) (scalarTime solver degree B)
  fits : BankFits (width degree B) (computed s)
  exact_value : (computed s).bank (.inl .coefficient) = bernsteinScalarWeight degree index x

private def runWithDecider {K : Type} {Γ : K → Type} {first second : DecidableEq K}
    {r : Routine Γ} {start finish : ∀ k, List (Γ k)} {t : ℕ}
    (run : @Routine.Runs K Γ first r start finish t) : @Routine.Runs K Γ second r start finish t := by
  have same : first = second := by funext i j; exact Subsingleton.elim _ _
  exact same ▸ run

/-- Actual bit transitions from the canonical degree, point, column and shift registers. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (s : RegisterState Register) {degree column shift B : ℕ}
    (x : ℚ) (degreeWord : s.bank (.inl .degree) = (degree : ℚ)) (pointWord : s.bank (.inl .point) = x)
    (one : s.bank (.inl .one) = 1) (columnWord : s.bank (.inr .column) = (column : ℚ))
    (shiftWord : s.bank (.inr .shift) = (shift : ℚ)) (inputFits : BankFits B s) :
    Execution solver s degree column shift B x := by
  let u := loaded s
  let p := projected u
  let a := parameters u
  have uFits : BankFits (listHeight 3 B) u := (fixedList_bounds setup s inputFits).2
  have pFits : BankFits (listHeight 3 B) p := ⟨fun r => uFits.values (.inl r), uFits.held⟩
  have uLe : listHeight 3 B ≤ width degree B := by
    unfold width BernsteinInstruction.scalarHeight
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  have indexWord : u.bank (.inl .index) = (column : ℚ) - shift := by simp [u, readSetup, columnWord, shiftWord]
  have roomWord : u.bank (.inr .room) = (degree : ℚ) - ((column : ℚ) - shift) := by
    simp [u, readSetup, degreeWord, columnWord, shiftWord]
  have lower : 0 ≤ u.bank (.inl .index) ↔ shift ≤ column := by
    rw [indexWord, sub_nonneg]
    exact Nat.cast_le
  have upper (h : shift ≤ column) : 0 ≤ u.bank (.inr .room) ↔ column - shift ≤ degree := by
    rw [roomWord, ← Nat.cast_sub h, sub_nonneg]
    exact Nat.cast_le
  let computedProperties (h₁ : shift ≤ column) (h₂ : column - shift ≤ degree) :
      ScalarExecution solver s degree (column - shift) B x := by
    have degree' : p.bank .degree = (degree : ℚ) := by simp [p, projected, u, readSetup, degreeWord]
    have point' : p.bank .point = x := by simp [p, projected, u, readSetup, pointWord]
    have one' : p.bank .one = 1 := by simp [p, projected, u, readSetup, one]
    have digit : p.bank .index = ((column - shift : ℕ) : ℚ) := by
      change u.bank (.inl .index) = _
      rw [indexWord, Nat.cast_sub h₁]
    have actual := BernsteinWeight.inTime solver p h₂ x degree' digit point' one' pFits
    have lifted := RegisterEmbedding.inTime solver a _ _ _ actual
    have exactTrace := BernsteinWeight.code_refines p h₂ x degree' digit point' one'
    have widths := (BernsteinInstruction.scalarTrace_bounds BernsteinWeight.code p pFits exactTrace.1).2
    refine ⟨?_, ⟨?_, widths.held⟩, exactTrace.2⟩
    · exact runWithDecider (by simpa [scalarCode, scalarTime, width, computed, p, a] using lifted)
    · intro r
      rcases r with r | r
      · exact widths.values r
      · exact (uFits.values (.inr r)).mono uLe
  have testTime : (NonnegativeGuard.routine (checkRoom solver) (slot (.inl .index)) (Equiv.refl Bool)).Runs
      (memory solver u) (memory solver (output s degree column shift)) (scalarTime solver degree B + 3 + 3) := by
    let inner := if 0 ≤ u.bank (.inr .room) then computed s else u
    have hTest := NonnegativeGuard.inTime (checkRoom solver) (slot (.inl .index)) (Equiv.refl Bool)
      (time := scalarTime solver degree B + 3)
      (before := memory solver u) (after := memory solver inner) (q := u.bank (.inl .index)) (List.map_id _).symm (by
        intro h
        have innerTest := NonnegativeGuard.inTime (scalarCode solver) (slot (.inr .room)) (Equiv.refl Bool)
          (before := memory solver u) (after := memory solver (computed s)) (q := u.bank (.inr .room))
          (time := scalarTime solver degree B) (List.map_id _).symm (fun hu =>
            (computedProperties (lower.mp h) ((upper (lower.mp h)).mp hu)).run)
        by_cases pass : 0 ≤ u.bank (.inr .room) <;> simpa [checkRoom, inner, pass] using innerTest)
    by_cases h₁ : shift ≤ column
    · have lo := lower.mpr h₁
      by_cases h₂ : column - shift ≤ degree
      · simpa only [ite_eq_left lo, ite_eq_left ((upper h₁).mpr h₂), output, ite_eq_left (And.intro h₁ h₂), inner]
          using hTest
      · have ng : ¬0 ≤ u.bank (.inr .room) := fun q => h₂ ((upper h₁).mp q)
        have invalid : ¬(shift ≤ column ∧ column - shift ≤ degree) := fun h => h₂ h.2
        simpa only [ite_eq_left lo, ite_eq_right ng, output, ite_eq_right invalid, inner, u] using hTest
    · have ng : ¬0 ≤ u.bank (.inl .index) := fun q => h₁ (lower.mp q)
      have invalid : ¬(shift ≤ column ∧ column - shift ≤ degree) := fun h => h₁ h.1
      simpa only [ite_eq_right ng, output, ite_eq_right invalid, u] using hTest
  have setupTime := fixedListInTime solver setup s inputFits
  refine ⟨Routine.followedByInTime _ _ (runWithDecider setupTime) testTime, ?_, ?_⟩
  · by_cases h : shift ≤ column ∧ column - shift ≤ degree
    · rw [output, ite_eq_left h]
      exact (computedProperties h.1 h.2).fits
    · rw [output, ite_eq_right h]
      exact uFits.mono uLe
  · by_cases h : shift ≤ column ∧ column - shift ≤ degree
    · rw [output, ite_eq_left h, ite_eq_left h]
      exact (computedProperties h.1 h.2).exact_value
    · rw [output, ite_eq_right h, ite_eq_right h, readSetup, ite_eq_left rfl]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinShiftedWeight
