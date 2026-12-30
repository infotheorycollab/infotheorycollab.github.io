import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTensorExecution

/-! # Exact objective and majorant coefficients from loaded Bernstein coordinates -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTensorWeight

private def signCode {d : ℕ} (negate : Bool) : List (Instruction (Register d)) :=
  if negate then [⟨.sub, .inl .one, .inl .one, .inl .coefficient⟩,
    ⟨.sub, .inl .coefficient, product, product⟩] else []

def signedRoutine {d : ℕ} (solver : KhachiyanBinarySolver) (negate : Bool) : Routine (Alphabet solver (Register d)) :=
  (Routine.sequence (coordinateRoutine solver) (List.finRange d)).followedBy (routine solver (signCode negate))

def signedResult {d : ℕ} (negate : Bool) (s : RegisterState (Register d)) : RegisterState (Register d) :=
  sequenceResult (signCode negate) (result (List.finRange d) s)

def signedTime (solver : KhachiyanBinarySolver) (d n B : ℕ) (negate : Bool) : ℕ :=
  let steps := (signCode (d := d) negate).length
  tensorTime solver n d B + (steps * stepBudget solver (listHeight steps (resultWidth n d B)) + 1)

def signedWidth (d n B : ℕ) (negate : Bool) : ℕ :=
  listHeight (signCode (d := d) negate).length (resultWidth n d B)

/-- A full tensor call over the coordinate tapes and a fixed optional sign change. -/
noncomputable def signedInTime {d n B : ℕ} (solver : KhachiyanBinarySolver) (negate : Bool)
    (s : RegisterState (Register d)) (digits : BernsteinLPColumn d n) (point : Fin d → ℚ)
    (inputs : InputFits s digits point) (fits : BankFits B s) :
    (signedRoutine solver negate).Runs (memory solver s) (memory solver (signedResult negate s))
      (signedTime solver d n B negate) := by
  have tensor := tensorInTime solver (List.finRange d) s digits point inputs fits
  have sign := fixedListInTime solver (signCode negate) _ tensor.outputFits
  simpa only [signedRoutine, signedResult, signedTime, List.length_finRange] using
    Routine.followedByInTime _ _ tensor.run sign

theorem signedFits {d n B : ℕ} (solver : KhachiyanBinarySolver) (negate : Bool)
    (s : RegisterState (Register d)) (digits : BernsteinLPColumn d n) (point : Fin d → ℚ)
    (inputs : InputFits s digits point) (fits : BankFits B s) :
    BankFits (signedWidth d n B negate) (signedResult negate s) := by
  have tensor := tensorInTime solver (List.finRange d) s digits point inputs fits
  simpa only [signedWidth, signedResult, List.length_finRange] using
    (fixedList_bounds (signCode negate) _ tensor.outputFits).2

theorem signedWidth_true (d n B : ℕ) :
    signedWidth d n B true = listHeight 2 (resultWidth n d B) := rfl

theorem signed_value {d n : ℕ} (negate : Bool) (s : RegisterState (Register d)) (digits : BernsteinLPColumn d n)
    (point : Fin d → ℚ) (inputs : InputFits s digits point) (one : s.bank product = 1) :
    (signedResult negate s).bank product =
      if negate then -(bernsteinTensorMap (fun _ => n) point (bernsteinUnitColumn digits))
      else bernsteinTensorMap (fun _ => n) point (bernsteinUnitColumn digits) := by
  cases negate <;>
    simp [signedResult, signCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval,
      tensor_unitColumn s digits point inputs one]

theorem objective_exact {k l n N J : ℕ} (hn : 2 ≤ n) (M ε : ℚ) (F : BernsteinSimplexNumerators k l N → ℚ)
    (s : RegisterState (Register ((k - 1) + (l - 1)))) (digits : BernsteinLPColumn ((k - 1) + (l - 1)) n)
    (inputs : InputFits s digits (bernsteinUniformPoint k l)) (one : s.bank product = 1) :
    (signedResult false s).bank product = (mkRationalBernsteinLP k l n N J hn M ε F).objective digits := by
  simpa [mkRationalBernsteinLP] using signed_value false s digits (bernsteinUniformPoint k l) inputs one

theorem majorant_exact {k l n N J : ℕ} (hn : 2 ≤ n) (M ε : ℚ) (F : BernsteinSimplexNumerators k l N → ℚ)
    (m : BernsteinSimplexNumerators k l N) (s : RegisterState (Register ((k - 1) + (l - 1))))
    (digits : BernsteinLPColumn ((k - 1) + (l - 1)) n) (inputs : InputFits s digits (bernsteinSimplexPoint m))
    (one : s.bank product = 1) :
    (signedResult true s).bank product = (mkRationalBernsteinLP k l n N J hn M ε F).coef (.inr (m, .inl ())) digits := by
  simpa [mkRationalBernsteinLP] using signed_value true s digits (bernsteinSimplexPoint m) inputs one

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTensorWeight
