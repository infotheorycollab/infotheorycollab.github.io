import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinScalarFrame
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterEmbedding

/-! # Tensor Bernstein weights on shared rational registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTensorWeight

abbrev Parameter (d : ℕ) := Unit ⊕ (Fin d ⊕ Fin d)
abbrev Register (d : ℕ) := BernsteinWeight.Register ⊕ Parameter d

instance tensorStackDecidableEq (solver : KhachiyanBinarySolver) (d : ℕ) :
    DecidableEq (Stack solver (Register d)) := RegisterEmbedding.stackDecidableEq solver

private def useDecider {K : Type} {Γ : K → Type} {first second : DecidableEq K}
    {r : Routine Γ} {start finish : ∀ k, List (Γ k)} {time : ℕ}
    (run : @Routine.Runs K Γ first r start finish time) : @Routine.Runs K Γ second r start finish time := by
  have h : first = second := by funext x y; exact Subsingleton.elim _ _
  exact h ▸ run

abbrev product {d : ℕ} : Register d := .inr (.inl ())
abbrev coordinate {d : ℕ} (i : Fin d) : Register d := .inr (.inr (.inl i))
abbrev columnDigit {d : ℕ} (i : Fin d) : Register d := .inr (.inr (.inr i))

private def localState {d : ℕ} (s : RegisterState (Register d)) : RegisterState BernsteinWeight.Register :=
  ⟨fun r => s.bank (.inl r), s.held⟩

private def parameterState {d : ℕ} (s : RegisterState (Register d)) : Parameter d → ℚ :=
  fun r => s.bank (.inr r)

@[simp] private theorem reconstruct {d : ℕ} (s : RegisterState (Register d)) :
    RegisterEmbedding.state (localState s) (parameterState s) = s := by
  rcases s with ⟨bank, held⟩
  change (⟨Sum.elim (fun r => bank (.inl r)) (fun r => bank (.inr r)), held⟩ : RegisterState (Register d)) =
    ⟨bank, held⟩
  apply congrArg (fun b => (⟨b, held⟩ : RegisterState (Register d)))
  funext r
  cases r <;> rfl

private def loadCoordinate {d : ℕ} (i : Fin d) : List (Instruction (Register d)) :=
  [⟨.mul, .inl .one, coordinate i, .inl .point⟩,
   ⟨.mul, .inl .one, columnDigit i, .inl .index⟩]

private def multiplyCoefficient {d : ℕ} : List (Instruction (Register d)) :=
  [⟨.mul, product, .inl .coefficient, product⟩]

def coordinateOutput {d : ℕ} (i : Fin d) (initial : RegisterState (Register d)) :
    RegisterState (Register d) :=
  let loaded := sequenceResult (loadCoordinate i) initial
  let output := BernsteinWeight.code.foldl (fun s op => BernsteinInstruction.execute op s) (localState loaded)
  sequenceResult multiplyCoefficient (RegisterEmbedding.state output (parameterState loaded))

/-- Copy a coordinate and its column index to the universal coefficient routine,
then multiply the exact coefficient into the tensor product accumulator. -/
def coordinateRoutine {d : ℕ} (solver : KhachiyanBinarySolver) (i : Fin d) : Routine (Alphabet solver (Register d)) :=
  let scalar : Routine (Alphabet solver (Register d)) := RegisterEmbedding.routine (S := Parameter d) solver
    (Routine.sequence (BernsteinInstruction.compile solver) BernsteinWeight.code)
  (RationalRegisters.routine solver (loadCoordinate i)).followedBy
    (scalar.followedBy (RationalRegisters.routine solver multiplyCoefficient))

private theorem loadBank {d : ℕ} (i : Fin d) (initial : RegisterState (Register d))
    (hOne : initial.bank (.inl .one) = 1) (r : Register d) :
    (sequenceResult (loadCoordinate i) initial).bank r =
      if r = .inl .index then initial.bank (columnDigit i)
      else if r = .inl .point then initial.bank (coordinate i) else initial.bank r := by
  simp [sequenceResult_bank, loadCoordinate, Instruction.execute, AtanhOperation.eval,
    Function.update_apply, hOne]

private theorem multiply_product {d : ℕ} (s : RegisterState (Register d)) :
    (sequenceResult multiplyCoefficient s).bank product = s.bank product * s.bank (.inl .coefficient) := by
  rw [sequenceResult_bank]
  exact (⟨.mul, product, .inl .coefficient, product⟩ : Instruction (Register d)).execute_destination s.bank

private theorem multiply_other {d : ℕ} (s : RegisterState (Register d)) {r : Register d}
    (hr : r ≠ product) : (sequenceResult multiplyCoefficient s).bank r = s.bank r := by
  rw [sequenceResult_bank]
  exact (⟨.mul, product, .inl .coefficient, product⟩ : Instruction (Register d)).execute_other s.bank hr

private def scalarWidth (n B : ℕ) : ℕ := BernsteinInstruction.scalarHeight n BernsteinWeight.code.length (listHeight 2 B)

def coordinateTime (solver : KhachiyanBinarySolver) (n B : ℕ) : ℕ :=
  (2 * stepBudget solver (listHeight 2 B) + 1) +
    (BernsteinWeight.code.length * BernsteinInstruction.phaseBudget solver n (scalarWidth n B) + 1) +
    (stepBudget solver (listHeight 1 (scalarWidth n B)) + 1)


private theorem scalarInputs {d : ℕ} (i : Fin d) (s : RegisterState (Register d)) {n j : ℕ} (x : ℚ)
    (hDegree : s.bank (.inl .degree) = (n : ℚ)) (hColumn : s.bank (columnDigit i) = (j : ℚ))
    (hPoint : s.bank (coordinate i) = x) (hOne : s.bank (.inl .one) = 1) :
    let loaded := localState (sequenceResult (loadCoordinate i) s)
    loaded.bank .degree = (n : ℚ) ∧ loaded.bank .index = (j : ℚ) ∧ loaded.bank .point = x ∧
      loaded.bank .one = 1 := by
  simp [localState, loadBank i s hOne, hDegree, hColumn, hPoint, hOne]

def coordinateWidth (n B : ℕ) : ℕ := listHeight 1 (scalarWidth n B)

structure CoordinateExecution {d : ℕ} (solver : KhachiyanBinarySolver) (i : Fin d)
    (initial : RegisterState (Register d)) (n B : ℕ) where
  run : (coordinateRoutine solver i).Runs (memory solver initial) (memory solver (coordinateOutput i initial))
    (coordinateTime solver n B)
  outputFits : BankFits (coordinateWidth n B) (coordinateOutput i initial)

/-- Each tensor factor is produced on the actual arithmetic machine and
multiplied into its accumulator while preserving the other coordinates. -/
noncomputable def coordinateExecution {d : ℕ} (solver : KhachiyanBinarySolver) (i : Fin d) (s : RegisterState (Register d))
    {n j B : ℕ} (hj : j ≤ n) (x : ℚ)
    (hDegree : s.bank (.inl .degree) = (n : ℚ)) (hColumn : s.bank (columnDigit i) = (j : ℚ))
    (hPoint : s.bank (coordinate i) = x) (hOne : s.bank (.inl .one) = 1) (height : BankFits B s) :
    CoordinateExecution solver i s n B := by
  let loaded := sequenceResult (loadCoordinate i) s
  let small := localState loaded
  let parameters := parameterState loaded
  let output := BernsteinWeight.code.foldl (fun s op => BernsteinInstruction.execute op s) small
  have hLoad := fixedListInTime solver (loadCoordinate i) s height
  have hLoadFits : BankFits (listHeight 2 B) loaded := (fixedList_bounds (loadCoordinate i) s height).2
  have hSmallFits : BankFits (listHeight 2 B) small :=
    ⟨fun r => hLoadFits.values (.inl r), hLoadFits.held⟩
  obtain ⟨hd, hj', hx, ho⟩ := scalarInputs i s x hDegree hColumn hPoint hOne
  have hScalar := BernsteinWeight.inTime solver small hj x hd hj' hx ho hSmallFits
  have hOutFits : BankFits (scalarWidth n B) output :=
    (BernsteinInstruction.scalarTrace_bounds BernsteinWeight.code small hSmallFits
      (BernsteinWeight.code_refines small hj x hd hj' hx ho).1).2
  have hLifted := RegisterEmbedding.inTime solver parameters
    (Routine.sequence (BernsteinInstruction.compile solver) BernsteinWeight.code) small output hScalar
  change (RegisterEmbedding.routine solver _).Runs (memory solver (RegisterEmbedding.state (localState loaded)
    (parameterState loaded))) (memory solver (RegisterEmbedding.state output parameters)) _ at hLifted
  rw [reconstruct] at hLifted
  have hLe : listHeight 2 B ≤ scalarWidth n B := by
    unfold scalarWidth BernsteinInstruction.scalarHeight
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  have hExtended : BankFits (scalarWidth n B) (RegisterEmbedding.state output parameters) := by
    refine ⟨?_, hOutFits.held⟩
    intro r
    rcases r with r | r
    · exact hOutFits.values r
    · exact (hLoadFits.values (.inr r)).mono hLe
  have hMultiply := fixedListInTime solver multiplyCoefficient (RegisterEmbedding.state output parameters) hExtended
  have run := Routine.followedByInTime _ _ hLoad (Routine.followedByInTime _ _ hLifted hMultiply)
  refine ⟨?_, (fixedList_bounds multiplyCoefficient _ hExtended).2⟩
  convert (useDecider (second := tensorStackDecidableEq solver d) run) using 1 <;>
    simp [coordinateRoutine, coordinateOutput, coordinateTime, scalarWidth, loadCoordinate,
      multiplyCoefficient, Nat.add_assoc, loaded, small, parameters, output]

/-- The loaded accumulator is multiplied by the exact indexed Bernstein basis coefficient. -/
theorem coordinate_accumulator {d : ℕ} (i : Fin d) (s : RegisterState (Register d))
    {n j : ℕ} (hj : j ≤ n) (x : ℚ)
    (hDegree : s.bank (.inl .degree) = (n : ℚ)) (hColumn : s.bank (columnDigit i) = (j : ℚ))
    (hPoint : s.bank (coordinate i) = x) (hOne : s.bank (.inl .one) = 1) :
    (coordinateOutput i s).bank product = s.bank product * bernsteinScalarWeight n j x := by
  let loaded := sequenceResult (loadCoordinate i) s
  let small := localState loaded
  obtain ⟨hd, hj', hx, ho⟩ := scalarInputs i s x hDegree hColumn hPoint hOne
  have hCoefficient := (BernsteinWeight.code_refines small hj x hd hj' hx ho).2
  have hProduct : loaded.bank product = s.bank product := by simp [loaded, loadBank i s hOne]
  change (sequenceResult multiplyCoefficient
    (RegisterEmbedding.state (BernsteinWeight.code.foldl (fun s op => BernsteinInstruction.execute op s) small)
      (parameterState loaded))).bank product = _
  rw [multiply_product]
  change loaded.bank product *
      (BernsteinWeight.code.foldl (fun s op => BernsteinInstruction.execute op s) small).bank .coefficient = _
  rw [hCoefficient, hProduct]

theorem coordinate_parameters {d : ℕ} (i : Fin d) (s : RegisterState (Register d)) (r : Parameter d)
    (hr : r ≠ .inl ()) : (coordinateOutput i s).bank (.inr r) = s.bank (.inr r) := by
  have hOutput : Sum.inr r ≠ (product : Register d) := by simpa [product] using hr
  rw [coordinateOutput, multiply_other _ hOutput]
  change (sequenceResult (loadCoordinate i) s).bank (.inr r) = s.bank (.inr r)
  simp only [sequenceResult_bank, loadCoordinate, List.foldl_cons, List.foldl_nil, Instruction.execute,
    Function.update_of_ne Sum.inr_ne_inl]

theorem coordinate_constants {d : ℕ} (i : Fin d) (s : RegisterState (Register d))
    {n j : ℕ} (hj : j ≤ n) (x : ℚ)
    (hDegree : s.bank (.inl .degree) = (n : ℚ)) (hColumn : s.bank (columnDigit i) = (j : ℚ))
    (hPoint : s.bank (coordinate i) = x) (hOne : s.bank (.inl .one) = 1) :
    (coordinateOutput i s).bank (.inl .degree) = (n : ℚ) ∧
      (coordinateOutput i s).bank (.inl .one) = 1 := by
  let loaded := sequenceResult (loadCoordinate i) s
  let small := localState loaded
  obtain ⟨hd, hj', hx, ho⟩ := scalarInputs i s x hDegree hColumn hPoint hOne
  have hFrame := BernsteinWeight.inputs_preserved small (BernsteinWeight.code_refines small hj x hd hj' hx ho).1
  let finish := BernsteinWeight.code.foldl (fun state op => BernsteinInstruction.execute op state) small
  change finish.bank .degree = _ ∧ finish.bank .one = _ at hFrame
  have hEq : finish.bank .degree = (n : ℚ) ∧ finish.bank .one = 1 := ⟨hFrame.1.trans hd, hFrame.2.trans ho⟩
  change (sequenceResult multiplyCoefficient (RegisterEmbedding.state finish (parameterState loaded))).bank
      (.inl .degree) = _ ∧
    (sequenceResult multiplyCoefficient (RegisterEmbedding.state finish (parameterState loaded))).bank
      (.inl .one) = _
  rw [multiply_other _ Sum.inl_ne_inr, multiply_other _ Sum.inl_ne_inr]
  exact hEq

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTensorWeight
