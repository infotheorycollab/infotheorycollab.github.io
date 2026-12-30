import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinScalarBudget
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPEncoding

/-! # Register program for a scalar Bernstein coefficient -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinWeight

inductive Register where
  | degree | index | complementIndex | point | complementPoint | one
  | counter | base | accumulator | degreeFactorial | indexFactorial | complementFactorial
  | leftPower | rightPower | denominator | binomial | coefficient
  deriving DecidableEq

instance : Fintype Register :=
  ⟨{.degree, .index, .complementIndex, .point, .complementPoint, .one,
     .counter, .base, .accumulator, .degreeFactorial, .indexFactorial, .complementFactorial,
     .leftPower, .rightPower, .denominator, .binomial, .coefficient}, by intro r; cases r <;> simp⟩

def productFields : ProductTrace.Field ↪ Register where
  toFun := fun
    | .counter => .counter
    | .base => .base
    | .accumulator => .accumulator
    | .one => .one
  inj' := by intro a b h; cases a <;> cases b <;> first | rfl | cases h

@[simp] theorem productFields_counter : productFields .counter = Register.counter := rfl
@[simp] theorem productFields_base : productFields .base = Register.base := rfl
@[simp] theorem productFields_accumulator : productFields .accumulator = Register.accumulator := rfl
@[simp] theorem productFields_one : productFields .one = Register.one := rfl

private def assign (source destination : Register) : BernsteinInstruction Register :=
  .arithmetic ⟨.mul, .one, source, destination⟩

private def factorial (argument output : Register) : List (BernsteinInstruction Register) :=
  [assign argument .counter, assign .one .accumulator, .factorial productFields, assign .accumulator output]

private def power (argument exponent output : Register) : List (BernsteinInstruction Register) :=
  [assign argument .base, assign exponent .counter, assign .one .accumulator,
    .power productFields, assign .accumulator output]

private theorem assign_get (state : RegisterState Register) (source destination r : Register)
    (hOne : state.bank .one = 1) :
    (BernsteinInstruction.execute (assign source destination) state).bank r =
      if r = destination then state.bank source else state.bank r := by
  simp [assign, BernsteinInstruction.execute, RegisterState.next, Instruction.execute,
    AtanhOperation.eval, hOne, Function.update_apply]

private theorem factorial_effect (argument output : Register) (state : RegisterState Register) {n limit : ℕ}
    (hn : n ≤ limit) (hOne : state.bank .one = 1) (hArgument : state.bank argument = (n : ℚ)) :
    Routine.validTrace BernsteinInstruction.execute (BernsteinInstruction.ValidControl limit)
      (factorial argument output) state ∧
    ∀ r, r ≠ .counter → r ≠ .accumulator →
      ((factorial argument output).foldl (fun s op => BernsteinInstruction.execute op s) state).bank r =
        if r = output then (n.factorial : ℚ) else state.bank r := by
  let counted := BernsteinInstruction.execute (assign argument .counter) state
  let loaded := BernsteinInstruction.execute (assign .one .accumulator) counted
  let done := BernsteinInstruction.execute (.factorial productFields) loaded
  have hCountOne : counted.bank .one = 1 := by
    simp [counted, assign_get state _ _ _ hOne, hOne]
  have hLoadedOne : loaded.bank .one = 1 := by
    simp [loaded, assign_get counted _ _ _ hCountOne, hCountOne]
  have hCounter : loaded.bank (productFields .counter) = (n : ℚ) := by
    simp [loaded, counted, assign_get counted _ _ _ hCountOne,
      assign_get state _ _ _ hOne, hArgument]
  have hAcc : loaded.bank (productFields .accumulator) = 1 := by
    simp [loaded, assign_get counted _ _ _ hCountOne, hCountOne]
  have hDone : done.bank = ProductTrace.factorialBank productFields loaded.bank n 0 :=
    BernsteinInstruction.execute_factorial_bank productFields loaded n hCounter hAcc hLoadedOne
  have hKept (reg : Register) (hc : reg ≠ .counter) (ha : reg ≠ .accumulator) : done.bank reg = state.bank reg := by
    rw [hDone, ProductTrace.factorialBank, ProductTrace.bank_other _ _ _ _ hc ha]
    simp [loaded, counted, assign_get counted _ _ _ hCountOne, assign_get state _ _ _ hOne, hc, ha]
  have hDoneOne : done.bank .one = 1 := (hKept _ (by decide) (by decide)).trans hOne
  have hValue : done.bank .accumulator = (n.factorial : ℚ) := by
    rw [hDone]
    exact ProductTrace.factorial_final productFields loaded.bank n
  refine ⟨⟨trivial, trivial, ⟨n, hn, hCounter, hAcc, ?_⟩, trivial, trivial⟩, ?_⟩
  · simpa using hLoadedOne
  · intro r hrCounter hrAcc
    change (BernsteinInstruction.execute (assign .accumulator output) done).bank r = _
    rw [assign_get done _ _ _ hDoneOne, hValue, hKept r hrCounter hrAcc]

private theorem power_effect (argument exponent output : Register) (state : RegisterState Register) {n limit : ℕ}
    (hn : n ≤ limit) (hOne : state.bank .one = 1) (hExponent : state.bank exponent = (n : ℚ))
    (heBase : exponent ≠ .base) :
    Routine.validTrace BernsteinInstruction.execute (BernsteinInstruction.ValidControl limit)
      (power argument exponent output) state ∧
    ∀ r, r ≠ .counter → r ≠ .accumulator → r ≠ .base →
      ((power argument exponent output).foldl (fun s op => BernsteinInstruction.execute op s) state).bank r =
        if r = output then state.bank argument ^ n else state.bank r := by
  let based := BernsteinInstruction.execute (assign argument .base) state
  let counted := BernsteinInstruction.execute (assign exponent .counter) based
  let loaded := BernsteinInstruction.execute (assign .one .accumulator) counted
  let done := BernsteinInstruction.execute (.power productFields) loaded
  have hBaseOne : based.bank .one = 1 := by
    simp [based, assign_get state _ _ _ hOne, hOne]
  have hCountOne : counted.bank .one = 1 := by
    simp [counted, assign_get based _ _ _ hBaseOne, hBaseOne]
  have hLoadedOne : loaded.bank .one = 1 := by
    simp [loaded, assign_get counted _ _ _ hCountOne, hCountOne]
  have hCounter : loaded.bank (productFields .counter) = (n : ℚ) := by
    simp [loaded, counted, based, assign_get counted _ _ _ hCountOne,
      assign_get based _ _ _ hBaseOne, assign_get state _ _ _ hOne, heBase, hExponent]
  have hBase : loaded.bank (productFields .base) = state.bank argument := by
    simp [loaded, counted, based, assign_get counted _ _ _ hCountOne,
      assign_get based _ _ _ hBaseOne, assign_get state _ _ _ hOne]
  have hAcc : loaded.bank (productFields .accumulator) = 1 := by
    simp [loaded, assign_get counted _ _ _ hCountOne, hCountOne]
  have hDone : done.bank = ProductTrace.powerBank productFields loaded.bank n 0 :=
    BernsteinInstruction.execute_power_bank productFields loaded n hCounter hAcc hLoadedOne
  have hKept (reg : Register) (hc : reg ≠ .counter) (ha : reg ≠ .accumulator) (hb : reg ≠ .base) :
      done.bank reg = state.bank reg := by
    rw [hDone, ProductTrace.powerBank, ProductTrace.bank_other _ _ _ _ hc ha]
    simp [loaded, counted, based, assign_get counted _ _ _ hCountOne, assign_get based _ _ _ hBaseOne,
      assign_get state _ _ _ hOne, hc, ha, hb]
  have hDoneOne : done.bank .one = 1 := (hKept _ (by decide) (by decide) (by decide)).trans hOne
  have hValue : done.bank .accumulator = state.bank argument ^ n := by
    rw [hDone]
    change ProductTrace.powerBank productFields loaded.bank n 0 (productFields .accumulator) = _
    rw [ProductTrace.power_final, hBase]
  refine ⟨⟨trivial, trivial, trivial, ⟨n, hn, hCounter, hAcc, ?_⟩, trivial, trivial⟩, ?_⟩
  · simpa using hLoadedOne
  · intro r hrCounter hrAcc hrBase
    change (BernsteinInstruction.execute (assign .accumulator output) done).bank r = _
    rw [assign_get done _ _ _ hDoneOne, hValue, hKept r hrCounter hrAcc hrBase]

private def prelude : List (BernsteinInstruction Register) :=
  [.arithmetic ⟨.sub, .degree, .index, .complementIndex⟩,
   .arithmetic ⟨.sub, .one, .point, .complementPoint⟩]

private def finish : List (BernsteinInstruction Register) :=
  [.arithmetic ⟨.mul, .indexFactorial, .complementFactorial, .denominator⟩,
   .arithmetic ⟨.div, .degreeFactorial, .denominator, .binomial⟩,
   .arithmetic ⟨.mul, .binomial, .leftPower, .coefficient⟩,
   .arithmetic ⟨.mul, .coefficient, .rightPower, .coefficient⟩]

/-- One finite instruction list computes the two powers, three factorials,
and their exact rational combination for all loaded `n`, `j`, and `x`. -/
def code : List (BernsteinInstruction Register) :=
  prelude ++ factorial .degree .degreeFactorial ++ factorial .index .indexFactorial ++
  factorial .complementIndex .complementFactorial ++
  power .point .index .leftPower ++ power .complementPoint .complementIndex .rightPower ++ finish

theorem factorial_ratio {n j : ℕ} (hj : j ≤ n) :
    (n.factorial : ℚ) / ((j.factorial : ℚ) * ((n - j).factorial : ℚ)) = (n.choose j : ℚ) := by
  symm
  apply (eq_div_iff (by positivity)).2
  exact_mod_cast (by simpa only [Nat.mul_assoc] using Nat.choose_mul_factorial_mul_factorial hj)

theorem combine_factors {n j : ℕ} (hj : j ≤ n) (x : ℚ) :
    (n.factorial : ℚ) / ((j.factorial : ℚ) * ((n - j).factorial : ℚ)) * x ^ j * (1 - x) ^ (n - j) =
      bernsteinScalarWeight n j x := by
  rw [factorial_ratio hj, bernsteinScalarWeight]

private theorem valid_append (left right : List (BernsteinInstruction Register))
    (initial : RegisterState Register) (limit : ℕ) :
    Routine.validTrace BernsteinInstruction.execute (BernsteinInstruction.ValidControl limit) (left ++ right) initial ↔
      Routine.validTrace BernsteinInstruction.execute (BernsteinInstruction.ValidControl limit) left initial ∧
      Routine.validTrace BernsteinInstruction.execute (BernsteinInstruction.ValidControl limit) right
        (left.foldl (fun s op => BernsteinInstruction.execute op s) initial) := by
  induction left generalizing initial with
  | nil => simp [Routine.validTrace]
  | cons op left ih => simp [Routine.validTrace, ih, and_assoc]

/-- The scalar coefficient program realizes the defining Bernstein formula on
any bank whose four input registers have the specified values. -/
theorem code_refines (state : RegisterState Register) {n j : ℕ} (hj : j ≤ n) (x : ℚ)
    (hDegree : state.bank .degree = (n : ℚ)) (hIndex : state.bank .index = (j : ℚ))
    (hPoint : state.bank .point = x) (hOne : state.bank .one = 1) :
    Routine.validTrace BernsteinInstruction.execute (BernsteinInstruction.ValidControl n) code state ∧
      (code.foldl (fun s op => BernsteinInstruction.execute op s) state).bank .coefficient =
        bernsteinScalarWeight n j x := by
  let run (ops : List (BernsteinInstruction Register)) (s : RegisterState Register) :=
    ops.foldl (fun s op => BernsteinInstruction.execute op s) s
  let pre := run prelude state
  let fDegree := run (factorial .degree .degreeFactorial) pre
  let fIndex := run (factorial .index .indexFactorial) fDegree
  let fComplement := run (factorial .complementIndex .complementFactorial) fIndex
  let pLeft := run (power .point .index .leftPower) fComplement
  let pRight := run (power .complementPoint .complementIndex .rightPower) pLeft
  have pre_bank (r : Register) : pre.bank r =
      if r = .complementPoint then 1 - x else if r = .complementIndex then ((n - j : ℕ) : ℚ)
      else state.bank r := by
    simp [pre, run, prelude, BernsteinInstruction.execute, RegisterState.next, Instruction.execute,
      AtanhOperation.eval, Function.update_apply, hOne, hIndex, hDegree, hPoint, Nat.cast_sub hj]
  have hDegreeRun := factorial_effect .degree .degreeFactorial pre (n := n) (limit := n) le_rfl
    (by simp [pre_bank, hOne]) (by simp [pre_bank, hDegree])
  have fDegree_bank (r : Register) (hc : r ≠ .counter) (ha : r ≠ .accumulator) :
      fDegree.bank r = if r = .degreeFactorial then (n.factorial : ℚ) else pre.bank r :=
    hDegreeRun.2 r hc ha
  have hIndexRun := factorial_effect .index .indexFactorial fDegree hj
    (by simp [fDegree_bank, pre_bank, hOne]) (by simp [fDegree_bank, pre_bank, hIndex])
  have fIndex_bank (r : Register) (hc : r ≠ .counter) (ha : r ≠ .accumulator) :
      fIndex.bank r = if r = .indexFactorial then (j.factorial : ℚ) else fDegree.bank r :=
    hIndexRun.2 r hc ha
  have hComplementRun := factorial_effect .complementIndex .complementFactorial fIndex (Nat.sub_le n j)
    (by simp [fIndex_bank, fDegree_bank, pre_bank, hOne]) (by simp [fIndex_bank, fDegree_bank, pre_bank])
  have fComplement_bank (r : Register) (hc : r ≠ .counter) (ha : r ≠ .accumulator) :
      fComplement.bank r = if r = .complementFactorial then ((n - j).factorial : ℚ) else fIndex.bank r :=
    hComplementRun.2 r hc ha
  have hLeftRun := power_effect .point .index .leftPower fComplement hj
    (by simp [fComplement_bank, fIndex_bank, fDegree_bank, pre_bank, hOne])
    (by simp [fComplement_bank, fIndex_bank, fDegree_bank, pre_bank, hIndex]) (by decide)
  have pLeft_bank (r : Register) (hc : r ≠ .counter) (ha : r ≠ .accumulator) (hb : r ≠ .base) :
      pLeft.bank r = if r = .leftPower then x ^ j else fComplement.bank r := by
    simpa [fComplement_bank, fIndex_bank, fDegree_bank, pre_bank, hPoint] using hLeftRun.2 r hc ha hb
  have hRightRun := power_effect .complementPoint .complementIndex .rightPower pLeft (Nat.sub_le n j)
    (by simp [pLeft_bank, fComplement_bank, fIndex_bank, fDegree_bank, pre_bank, hOne])
    (by simp [pLeft_bank, fComplement_bank, fIndex_bank, fDegree_bank, pre_bank]) (by decide)
  have pRight_bank (r : Register) (hc : r ≠ .counter) (ha : r ≠ .accumulator) (hb : r ≠ .base) :
      pRight.bank r = if r = .rightPower then (1 - x) ^ (n - j) else pLeft.bank r := by
    simpa [pLeft_bank, fComplement_bank, fIndex_bank, fDegree_bank, pre_bank] using hRightRun.2 r hc ha hb
  constructor
  · have ht0 : Routine.validTrace BernsteinInstruction.execute (BernsteinInstruction.ValidControl n)
        prelude state := ⟨trivial, trivial, trivial⟩
    have ht6 : Routine.validTrace BernsteinInstruction.execute (BernsteinInstruction.ValidControl n) finish pRight :=
      ⟨trivial, trivial, trivial, trivial, trivial⟩
    simp only [code, List.append_assoc, valid_append]
    exact ⟨ht0, hDegreeRun.1, hIndexRun.1, hComplementRun.1, hLeftRun.1, hRightRun.1, ht6⟩
  · change (run finish pRight).bank .coefficient = bernsteinScalarWeight n j x
    simpa [run, finish, BernsteinInstruction.execute, RegisterState.next, Instruction.execute,
      AtanhOperation.eval, Function.update_apply, pRight_bank, pLeft_bank, fComplement_bank, fIndex_bank,
      fDegree_bank, pre_bank] using combine_factors hj x

/-- The scalar coefficient program is a fixed finite-stack routine. Its exact
bit-time bound charges the loaded rational values and the degree-sized loops. -/
def inTime (solver : KhachiyanBinarySolver) (state : RegisterState Register) {n j B : ℕ}
    (hj : j ≤ n) (x : ℚ) (hDegree : state.bank .degree = (n : ℚ)) (hIndex : state.bank .index = (j : ℚ))
    (hPoint : state.bank .point = x) (hOne : state.bank .one = 1) (height : BankFits B state) :
    (Routine.sequence (BernsteinInstruction.compile solver) code).Runs (memory solver state)
      (memory solver (code.foldl (fun s op => BernsteinInstruction.execute op s) state))
      (code.length * BernsteinInstruction.phaseBudget solver n
        (BernsteinInstruction.scalarHeight n code.length B) + 1) :=
  BernsteinInstruction.sequenceInTime solver code state
    (BernsteinInstruction.scalarTrace_bounds code state height
      (code_refines state hj x hDegree hIndex hPoint hOne).1).1

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinWeight
