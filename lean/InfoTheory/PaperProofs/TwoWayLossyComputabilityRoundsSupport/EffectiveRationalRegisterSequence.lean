import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterCopy
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterLayout

/-! # Executable fixed sequences of exact rational register instructions -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters

open StateTransition Turing TimedTransducer SolverResultTransfer RationalPrimitiveTemplate

variable {R : Type} [DecidableEq R] [Fintype R]

instance (solver : KhachiyanBinarySolver) : Fintype (Stack solver R) := by
  letI := solver.machine.tm.kFin
  change Fintype ((TapeTemplate.Track Bool ⊕ (solver.machine.tm.K ⊕ Unit)) ⊕ (R ⊕ Unit))
  infer_instance

private def loadLayout (solver : KhachiyanBinarySolver) (side : Bool) (r : R) : Layout (Alphabet solver R) where
  source := slot r
  destination := operand side
  scratch := scratch
  source_ne_destination := Sum.inr_ne_inl
  source_ne_scratch := by simp [slot, scratch]
  destination_ne_scratch := Sum.inl_ne_inr
  sourceAlphabet := Equiv.refl Bool
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

private def resultLayout (solver : KhachiyanBinarySolver) (r : R) : Layout (Alphabet solver R) where
  source := reply
  destination := slot r
  scratch := scratch
  source_ne_destination := Sum.inl_ne_inr
  source_ne_scratch := Sum.inl_ne_inr
  destination_ne_scratch := by simp [slot, scratch]
  sourceAlphabet := solver.machine.outputAlphabet
  destinationAlphabet := Equiv.refl Bool
  scratchAlphabet := Equiv.refl Bool

omit [Fintype R] in
private theorem loadLayout_storage (solver : KhachiyanBinarySolver) (side : Bool) (r : R)
    (s : RegisterState R) (word : List Bool) :
    tapes (loadLayout solver side r) (memory solver s) (encodeRational (s.bank r)) word [] =
      memory solver {s with held := Function.update s.held side word} := by
  change Function.update (Function.update (Function.update (storage solver s []) (slot r)
    ((encodeRational (s.bank r)).map (id : Bool → Bool))) (operand side) (word.map (id : Bool → Bool)))
      scratch ([].map (id : Bool → Bool)) = _
  simp only [List.map_id]
  rw [← storage_slot solver s [] r, Function.update_eq_self, update_operand]
  exact Function.update_eq_self scratch (storage solver {s with held := Function.update s.held side word} [])

private def loadOperandInTime (solver : KhachiyanBinarySolver) (side : Bool) (r : R) (s : RegisterState R) :
    (copyRoutine (loadLayout solver side r)).Runs (memory solver s)
      (memory solver {s with held := Function.update s.held side (encodeRational (s.bank r))})
      ((s.held side).length + 2 * (encodeRational (s.bank r)).length + 3) := by
  have h := copyInTime (loadLayout solver side r) (memory solver s) (encodeRational (s.bank r)) (s.held side)
  rw [loadLayout_storage, loadLayout_storage] at h
  simpa only [Function.update_eq_self] using h

private def returnCode (solver : KhachiyanBinarySolver) (op : AtanhOperation) :
    Unit → LPCallMachine.Statement (executionMachine solver op) (fun _ : R ⊕ Unit => Bool) Unit Unit :=
  fun _ => .halt

private def callRoutine (solver : KhachiyanBinarySolver) (op : AtanhOperation) : Routine (Alphabet solver R) :=
  let m := executionMachine solver op
  letI := m.ΛFin
  letI := m.σFin
  { Label := m.Λ ⊕ Unit
    State := m.σ × Unit
    entry := .inl m.main
    initialState := (m.initialState, ())
    finalState := (m.initialState, ())
    code := LPCallMachine.program m () (returnCode solver op) }

private def callInTime (solver : KhachiyanBinarySolver) (op : AtanhOperation) (bank : R → ℚ)
    {x y : ℚ} {B : ℕ} (hx : BernsteinRatHeight x B) (hy : BernsteinRatHeight y B) :
    (callRoutine solver op).Runs
      (memory solver ⟨bank, operands (encodeRational x) (encodeRational y)⟩)
      (storage solver ⟨bank, operands (encodeRational x) (encodeRational y)⟩ (encodeRational (op.eval x y)))
      (executionTime solver op x y B + 1) := by
  let m := executionMachine solver op
  have h := LPCallMachine.reachInTime m () (returnCode solver op) () (bankStorage bank)
    (executionInitial solver op x y) (executionFinal solver op x y) (executionInTime solver op hx hy)
  let input : RegisterState R := ⟨bank, operands (encodeRational x) (encodeRational y)⟩
  let exitCfg : (callRoutine solver op : Routine (Alphabet solver R)).Config :=
    ⟨some (.inr ()), (m.initialState, ()), storage solver input (encodeRational (op.eval x y))⟩
  have hStart : LPCallMachine.configuration () (executionInitial solver op x y) () (bankStorage bank) =
      (callRoutine solver op).initial (memory solver input) := by
    change TM2.Cfg.mk _ _ (LPCallMachine.joinTapes (executionInitial solver op x y).stk (bankStorage bank)) = _
    rw [initial_storage]
    rfl
  have hFinal : LPCallMachine.configuration () (executionFinal solver op x y) () (bankStorage bank) = exitCfg := by
    change TM2.Cfg.mk _ _ (LPCallMachine.joinTapes (executionFinal solver op x y).stk (bankStorage bank)) = _
    rw [final_storage]
    rfl
  rw [hStart, hFinal] at h
  exact thenRun h (oneStep rfl)

private def moveRoutine {solver : KhachiyanBinarySolver} (r : Layout (Alphabet solver R)) : Routine (Alphabet solver R) where
  Label := Phase
  State := Option Bool
  entry := .clear
  initialState := none
  finalState := none
  code := (SolverResultTransfer.machine r).m

omit [Fintype R] in
private theorem moveLayout_storage (solver : KhachiyanBinarySolver) (r : R)
    (s : RegisterState R) (old res : List Bool) (q : ℚ) :
    tapes (resultLayout solver r) (storage solver s old) res (encodeRational q) [] =
      storage solver {s with bank := Function.update s.bank r q} res := by
  change Function.update (Function.update (Function.update (storage solver s old) reply
    (res.map solver.machine.outputAlphabet.symm)) (slot r) ((encodeRational q).map (id : Bool → Bool)))
      scratch ([].map (id : Bool → Bool)) = _
  simp only [List.map_id]
  rw [update_reply, update_slot]
  exact Function.update_eq_self scratch (storage solver {s with bank := Function.update s.bank r q} res)

private def storeResultInTime (solver : KhachiyanBinarySolver) (r : R) (s : RegisterState R) (q : ℚ) :
    (moveRoutine (resultLayout solver r)).Runs (storage solver s (encodeRational q))
      (memory solver {s with bank := Function.update s.bank r q})
      ((encodeRational (s.bank r)).length + 2 * (encodeRational q).length + 3) := by
  have h : (moveRoutine (resultLayout solver r)).Runs
      (tapes (resultLayout solver r) (memory solver s) (encodeRational q) (encodeRational (s.bank r)) [])
      (tapes (resultLayout solver r) (memory solver s) [] (encodeRational q) [])
      ((encodeRational (s.bank r)).length + 2 * (encodeRational q).length + 3) :=
    moveInTime (resultLayout solver r) (memory solver s) (encodeRational q) (encodeRational (s.bank r))
  rw [memory, moveLayout_storage, moveLayout_storage] at h
  simpa only [Function.update_eq_self, memory] using h

/-- A finite instruction with two source-preserving loads, a certified arithmetic call,
and a write to the named destination. The destination may also be one of the inputs. -/
def compileInstruction (solver : KhachiyanBinarySolver) (i : Instruction R) : Routine (Alphabet solver R) :=
  (copyRoutine (loadLayout solver false i.left)).followedBy
    ((copyRoutine (loadLayout solver true i.right)).followedBy
      ((callRoutine solver i.op).followedBy (moveRoutine (resultLayout solver i.destination))))

def instructionCost (solver : KhachiyanBinarySolver) (B : ℕ) (i : Instruction R) (s : RegisterState R) : ℕ :=
  let x := s.bank i.left
  let y := s.bank i.right
  let value := i.op.eval x y
  (s.held false).length + 2 * (encodeRational x).length + 3 +
    ((s.held true).length + 2 * (encodeRational y).length + 3 +
      (executionTime solver i.op x y B + 1 +
        ((encodeRational (s.bank i.destination)).length + 2 * (encodeRational value).length + 3)))

omit [DecidableEq R] [Fintype R] in
private theorem bothLoaded (s : RegisterState R) (x y : ℚ) :
    Function.update (Function.update s.held false (encodeRational x)) true (encodeRational y) =
      operands (encodeRational x) (encodeRational y) := by
  funext side
  cases side <;> simp [Function.update, operands]

def instructionInTime (solver : KhachiyanBinarySolver) (i : Instruction R) (s : RegisterState R)
    {B : ℕ} (hx : BernsteinRatHeight (s.bank i.left) B) (hy : BernsteinRatHeight (s.bank i.right) B) :
    (compileInstruction solver i).Runs (memory solver s) (memory solver (s.next i))
      (instructionCost solver B i s) := by
  let x := s.bank i.left
  let y := s.bank i.right
  let leftLoaded : RegisterState R := { s with held := Function.update s.held false (encodeRational x) }
  let ready : RegisterState R := ⟨s.bank, operands (encodeRational x) (encodeRational y)⟩
  have hLeft := loadOperandInTime solver false i.left s
  have hRight := loadOperandInTime solver true i.right leftLoaded
  change (copyRoutine (loadLayout solver true i.right)).Runs (memory solver leftLoaded)
    (memory solver ⟨s.bank, Function.update (Function.update s.held false (encodeRational x)) true (encodeRational y)⟩)
    ((Function.update s.held false (encodeRational x) true).length + 2 * (encodeRational y).length + 3) at hRight
  rw [bothLoaded, Function.update_of_ne (show true ≠ false by decide)] at hRight
  have hArith := callInTime solver i.op s.bank hx hy
  have hMove := storeResultInTime solver i.destination ready (i.op.eval x y)
  exact Routine.followedByInTime _ _ hLeft (Routine.followedByInTime _ _ hRight
    (Routine.followedByInTime _ _ hArith hMove))

/-- A common height bound for the two inputs and old destination plus a bound on cached tape lengths. -/
def Fits (B : ℕ) (i : Instruction R) (s : RegisterState R) : Prop :=
  BernsteinRatHeight (s.bank i.left) B ∧ BernsteinRatHeight (s.bank i.right) B ∧
    BernsteinRatHeight (s.bank i.destination) B ∧ ∀ side, (s.held side).length ≤ 4 * B + 7

private theorem encodedLength_le {x : ℚ} {B : ℕ} (h : BernsteinRatHeight x B) :
    (encodeRational x).length ≤ 4 * B + 7 := by
  simpa only [encodeRational_length, bernsteinRatBitLength] using h.bitLength_le

def stepBudget (solver : KhachiyanBinarySolver) (B : ℕ) : ℕ :=
  324 * B + 691 + solver.prefactor * (4 * B + 14) ^ solver.degree

omit [DecidableEq R] [Fintype R] in
theorem instructionCost_le (solver : KhachiyanBinarySolver) {B : ℕ} {i : Instruction R}
    {s : RegisterState R} (h : Fits B i s) :
    instructionCost solver B i s ≤ stepBudget solver B := by
  obtain ⟨hx, hy, hDest, hHeld⟩ := h
  have hInput : AtanhArithmeticStep.InputsFit B ⟨i.op, s.bank i.left, s.bank i.right⟩ := ⟨hx, hy⟩
  have hOutput := encodedLength_le hInput.value
  change (encodeRational (i.op.eval (s.bank i.left) (s.bank i.right))).length ≤ 4 * (B + B + 1) + 7 at hOutput
  have hRun := executionTime_le solver i.op hx hy
  have hX := encodedLength_le hx
  have hY := encodedLength_le hy
  have hD := encodedLength_le hDest
  have hL := hHeld false
  have hR := hHeld true
  unfold instructionCost stepBudget
  dsimp only
  omega

/-- The executable finite control for a fixed straight-line list of arithmetic instructions. -/
def routine (solver : KhachiyanBinarySolver) (code : List (Instruction R)) : Routine (Alphabet solver R) :=
  Routine.sequence (compileInstruction solver) code

def sequenceResult (code : List (Instruction R)) (start : RegisterState R) : RegisterState R :=
  code.foldl (fun state i => state.next i) start

omit [Fintype R] in
theorem sequenceResult_bank (code : List (Instruction R)) (start : RegisterState R) :
    (sequenceResult code start).bank = code.foldl (fun bank i => i.execute bank) start.bank := by
  induction code generalizing start with
  | nil => rfl
  | cons i tail ih =>
    change (sequenceResult tail (start.next i)).bank = tail.foldl (fun bank j => j.execute bank) (i.execute start.bank)
    exact ih _

/-- The same compiled machine performs each operation on the actual previous result bank. -/
def sequenceInPolynomialTime (solver : KhachiyanBinarySolver) (code : List (Instruction R))
    (start : RegisterState R) {B : ℕ} (h : Routine.validTrace (fun i s => s.next i) (Fits B) code start) :
    (routine solver code).Runs (memory solver start) (memory solver (sequenceResult code start))
      (code.length * stepBudget solver B + 1) := by
  have run := Routine.sequenceInTime (compileInstruction solver) (memory solver)
    (fun i s => s.next i) (instructionCost solver B) (Fits B)
    (fun i s h => instructionInTime solver i s h.1 h.2.1) code start h
  exact enlargeTime run (Routine.sequenceCost_le (fun i s => s.next i) (instructionCost solver B)
    (Fits B) (stepBudget solver B) (fun _ _ => instructionCost_le solver) code start h)

/-- The finite tape and control sets are part of the actual program construction. -/
def sequenceMachine (solver : KhachiyanBinarySolver) (code : List (Instruction R)) (output : R) : FinTM2 :=
  (routine solver code).machine scratch (slot output)

theorem sequenceMachine_final_output (solver : KhachiyanBinarySolver) (code : List (Instruction R))
    (start : RegisterState R) (output : R) :
    ((routine solver code).final (memory solver (sequenceResult code start))).stk
      (sequenceMachine solver code output).k₁ =
      encodeRational ((code.foldl (fun bank i => i.execute bank) start.bank) output) := by
  change encodeRational ((sequenceResult code start).bank output) = _
  rw [sequenceResult_bank]

theorem sequenceMachine_finiteAlphabet (solver : KhachiyanBinarySolver) (code : List (Instruction R)) (output : R)
    (finite : ∀ k, Finite (solver.machine.tm.Γ k)) (k : (sequenceMachine solver code output).K) :
    Finite ((sequenceMachine solver code output).Γ k) := by
  change Stack solver R at k
  rcases k with k | k
  · exact executionMachine_finiteAlphabet solver .add finite k
  · exact inferInstanceAs (Finite Bool)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters
