import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerNormalizedLog

/-! # Reset the local logarithm bank from the actual normalized mass and stored precision -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerLogPreparation

open RationalRegisters

abbrev LogField := ReducerNormalizedLog.Register

inductive InputField where
  | zero | one | two | mass | terms
  deriving DecidableEq

private def termsFields : List ReducerAtanhLoop.Register :=
  [.remaining, .one, .two, .denominator, .oddPower, .square, .sum, .term]

private def logFields : List LogField :=
  termsFields.map (fun f => .inl (.inl f)) ++ termsFields.map (fun f => .inl (.inr (.inl f))) ++
    [.inl (.inr (.inr ())), .inr ()]

private theorem field_mem (f : LogField) : f ∈ logFields := by
  rcases f with (f | (f | ⟨⟩)) | ⟨⟩
  · cases f <;> simp [logFields, termsFields]
  · cases f <;> simp [logFields, termsFields]
  · simp [logFields]
  · simp [logFields]

private def inputAtanh (isBase : Bool) : ReducerAtanhLoop.Register → InputField
  | .remaining => .terms
  | .one | .denominator => .one
  | .two => .two
  | .oddPower => if isBase then .two else .mass
  | .square | .sum | .term => .zero

private def operands : LogField → AtanhOperation × InputField × InputField
  | .inl (.inl f) => (.add, inputAtanh false f, .zero)
  | .inl (.inr (.inl f)) => (.add, inputAtanh true f, .zero)
  | .inl (.inr (.inr ())) => (.add, .zero, .zero)
  | .inr () => (.sub, .mass, .one)

variable {R : Type} [DecidableEq R]

private def load (src : InputField ↪ R) (dst : LogField ↪ R) (f : LogField) : Instruction R :=
  ⟨(operands f).1, src (operands f).2.1, src (operands f).2.2, dst f⟩

/-- The fixed preparation program writes each log field using only source
values and the stored term count. -/
def instructions (src : InputField ↪ R) (dst : LogField ↪ R) : List (Instruction R) :=
  logFields.map (load src dst)

private def loadedValue (src : InputField ↪ R) (s : RegisterState R) (f : LogField) : ℚ :=
  (operands f).1.eval (s.bank (src (operands f).2.1)) (s.bank (src (operands f).2.2))

private theorem loadedAll (src : InputField ↪ R) (dst : LogField ↪ R) (h : ∀ i f, src i ≠ dst f)
    (todo : List LogField) (s : RegisterState R) (f : LogField) :
    (sequenceResult (todo.map (load src dst)) s).bank (dst f) =
      if f ∈ todo then loadedValue src s f else s.bank (dst f) := by
  induction todo generalizing s with
  | nil => simp [sequenceResult]
  | cons g rest ih =>
    let next := s.next (load src dst g)
    change (sequenceResult (rest.map (load src dst)) next).bank (dst f) = _
    have keep (i : InputField) : next.bank (src i) = s.bank (src i) :=
      Instruction.execute_other _ _ (h i g)
    have hValue : loadedValue src next f = loadedValue src s f := by simp [loadedValue, keep]
    rw [ih, hValue]
    simp only [List.mem_cons]
    by_cases hRest : f ∈ rest
    · simp [hRest]
    · by_cases hSame : f = g
      · subst g
        simp [hRest, next, RegisterState.next, load, loadedValue, Instruction.execute, Function.update]
      · have hBank : next.bank (dst f) = s.bank (dst f) := Instruction.execute_other _ _ (dst.injective.ne hSame)
        simp [hRest, hSame, hBank]

/-- The reset code gives exactly the fields required at the input of the
range-reduction machine, including `q-1` and the original truncation count. -/
theorem instructions_ready (src : InputField ↪ R) (dst : LogField ↪ R) (disjoint : ∀ i f, src i ≠ dst f)
    (s : RegisterState R) (terms : ℕ) (hTerms : s.bank (src .terms) = terms)
    (hZero : s.bank (src .zero) = 0) (hOne : s.bank (src .one) = 1) (hTwo : s.bank (src .two) = 2)
    (f : LogField) :
    (sequenceResult (instructions src dst) s).bank (dst f) =
      (ReducerNormalizedLog.state (s.bank (src .mass)) terms 0 (sequenceResult (instructions src dst) s).held).bank f := by
  rw [instructions, loadedAll src dst disjoint, ite_eq_left (field_mem f)]
  rcases f with (f | (f | ⟨⟩)) | ⟨⟩
  · cases f <;> simp [loadedValue, operands, inputAtanh, AtanhOperation.eval, hTerms, hZero, hOne, hTwo,
      ReducerNormalizedLog.state, ReducerPrecisionExecution.stateAt, ReducerPrecisionExecution.bankAt,
      ReducerNormalizedLog.normalizationFields, ReducerRawLog.ratioFields, ReducerNormalizedLog.baseBank,
      ReducerRawLog.inputBank, ReducerAtanhLoop.inputBank, Function.update, ReducerPrecisionExecution.scaled]
  · cases f <;> simp [loadedValue, operands, inputAtanh, AtanhOperation.eval, hTerms, hZero, hOne, hTwo,
      ReducerNormalizedLog.state, ReducerPrecisionExecution.stateAt, ReducerPrecisionExecution.bankAt,
      ReducerNormalizedLog.normalizationFields, ReducerRawLog.ratioFields, ReducerNormalizedLog.baseBank,
      ReducerRawLog.inputBank, ReducerAtanhLoop.inputBank, Function.update]
  · simp [loadedValue, operands, AtanhOperation.eval, hZero, ReducerNormalizedLog.state,
      ReducerPrecisionExecution.stateAt, ReducerPrecisionExecution.bankAt, ReducerNormalizedLog.normalizationFields,
      ReducerRawLog.ratioFields, Function.update]
  · simp [loadedValue, operands, AtanhOperation.eval, hOne, ReducerNormalizedLog.state,
      ReducerPrecisionExecution.stateAt, ReducerPrecisionExecution.bankAt, ReducerNormalizedLog.normalizationFields,
      Function.update, ReducerPrecisionExecution.scaled]

/-- The final preparation step caches precisely the original normalized
mass and the canonical one. The next visit can use this small operand bound
even when the ambient bank already contains larger accumulated sums. -/
theorem instructions_held (src : InputField ↪ R) (dst : LogField ↪ R)
    (disjoint : ∀ i f, src i ≠ dst f) (s : RegisterState R) :
    (sequenceResult (instructions src dst) s).held =
      RationalPrimitiveTemplate.operands (encodeRational (s.bank (src .mass))) (encodeRational (s.bank (src .one))) := by
  let earlier := logFields.dropLast.map (load src dst)
  have splitCode : instructions src dst = earlier ++ [load src dst (.inr ())] := rfl
  have keep (todo : List LogField) (state : RegisterState R) (i : InputField) :
      (sequenceResult (todo.map (load src dst)) state).bank (src i) = state.bank (src i) := by
    induction todo generalizing state with
    | nil => rfl
    | cons f rest ih =>
      change (sequenceResult (rest.map (load src dst)) (state.next (load src dst f))).bank (src i) = _
      rw [ih]
      exact Instruction.execute_other _ _ (disjoint i f)
  rw [splitCode, sequenceResult, List.foldl_append]
  change ((sequenceResult earlier s).next (load src dst (.inr ()))).held = _
  change RationalPrimitiveTemplate.operands (encodeRational ((sequenceResult earlier s).bank (src .mass)))
    (encodeRational ((sequenceResult earlier s).bank (src .one))) = _
  rw [keep logFields.dropLast s .mass, keep logFields.dropLast s .one]

/-- Preparation comprises eighteen fixed rational register instructions. -/
def inTime [Fintype R] (solver : KhachiyanBinarySolver) (src : InputField ↪ R) (dst : LogField ↪ R)
    (s : RegisterState R) {B : ℕ} (hBank : ∀ r, BernsteinRatHeight (s.bank r) B)
    (hHeld : ∀ side, (s.held side).length ≤ 4 * B + 7) :
    (routine solver (instructions src dst)).Runs (memory solver s)
      (memory solver (sequenceResult (instructions src dst) s)) (18 * stepBudget solver (262144 * (B + 1)) + 1) := by
  have hLen : (instructions src dst).length = 18 := rfl
  have hTrace := ReducerThresholds.shortSequenceFits (instructions src dst) s hBank hHeld
    (B := 262144 * (B + 1)) (by rw [hLen]; rfl)
  simpa only [hLen] using sequenceInPolynomialTime solver (instructions src dst) s hTrace

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerLogPreparation
