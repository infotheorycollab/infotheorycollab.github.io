import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTensorWeight

/-! # Fixed-dimensional tensor evaluation from canonical coordinate registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTensorWeight

open scoped BigOperators

structure InputFits {d n : ℕ} (s : RegisterState (Register d)) (digits : Fin d → Fin (n + 1))
    (point : Fin d → ℚ) : Prop where
  degree : s.bank (.inl .degree) = (n : ℚ)
  one : s.bank (.inl .one) = 1
  columns : ∀ i, s.bank (columnDigit i) = ((digits i).val : ℚ)
  points : ∀ i, s.bank (coordinate i) = point i

private theorem nextInputs {d n : ℕ} (i : Fin d) {s : RegisterState (Register d)}
    {digits : Fin d → Fin (n + 1)} {point : Fin d → ℚ} (inputs : InputFits s digits point) :
    InputFits (coordinateOutput i s) digits point := by
  have constants := coordinate_constants i s (Nat.le_of_lt_succ (digits i).isLt) (point i)
    inputs.degree (inputs.columns i) (inputs.points i) inputs.one
  refine ⟨constants.1, constants.2, ?_, ?_⟩
  · intro q
    exact (coordinate_parameters i s (.inr (.inr q)) Sum.inr_ne_inl).trans (inputs.columns q)
  · intro q
    exact (coordinate_parameters i s (.inr (.inl q)) Sum.inr_ne_inl).trans (inputs.points q)

def result {d : ℕ} (indices : List (Fin d)) (s : RegisterState (Register d)) : RegisterState (Register d) :=
  indices.foldl (fun state i => coordinateOutput i state) s

def resultWidth (n : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | k + 1, B => resultWidth n k (coordinateWidth n B)

def tensorTime (solver : KhachiyanBinarySolver) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, B => coordinateTime solver n B + tensorTime solver n k (coordinateWidth n B)

structure TensorExecution {d : ℕ} (solver : KhachiyanBinarySolver) (indices : List (Fin d))
    (initial : RegisterState (Register d)) (n B : ℕ) where
  run : (Routine.sequence (coordinateRoutine solver) indices).Runs (memory solver initial)
    (memory solver (result indices initial)) (tensorTime solver n indices.length B)
  outputFits : BankFits (resultWidth n indices.length B) (result indices initial)

/-- The static list of coordinate visits is the finite program, while each
scalar call reads its own data and executes its input-dependent inner loops. -/
noncomputable def tensorInTime {d n B : ℕ} (solver : KhachiyanBinarySolver) (indices : List (Fin d))
    (initial : RegisterState (Register d)) (digits : Fin d → Fin (n + 1)) (point : Fin d → ℚ)
    (inputs : InputFits initial digits point) (height : BankFits B initial) :
    TensorExecution solver indices initial n B := by
  induction indices generalizing initial B with
  | nil => exact ⟨Routine.idleInTime (memory solver initial), height⟩
  | cons i rest ih =>
    have first := coordinateExecution solver i initial (Nat.le_of_lt_succ (digits i).isLt) (point i)
      inputs.degree (inputs.columns i) (inputs.points i) inputs.one height
    have tail := ih (coordinateOutput i initial) (nextInputs i inputs) first.outputFits
    exact ⟨Routine.followedByInTime _ _ first.run tail.run, tail.outputFits⟩

theorem tensor_product {d n : ℕ} (indices : List (Fin d)) (initial : RegisterState (Register d))
    (digits : Fin d → Fin (n + 1)) (point : Fin d → ℚ) (inputs : InputFits initial digits point) :
    (result indices initial).bank product = initial.bank product *
      (indices.map (fun i => bernsteinScalarWeight n (digits i).val (point i))).prod := by
  induction indices generalizing initial with
  | nil => simp [result]
  | cons i rest ih =>
    change (result rest (coordinateOutput i initial)).bank product = _
    rw [ih (coordinateOutput i initial) (nextInputs i inputs),
      coordinate_accumulator i initial (Nat.le_of_lt_succ (digits i).isLt) (point i)
        inputs.degree (inputs.columns i) (inputs.points i) inputs.one,
      List.map_cons, List.prod_cons, mul_assoc]

/-- The full coordinate visit order gives the exact unit-column evaluation used
in the rational LP, starting from accumulator one. -/
theorem tensor_unitColumn {d n : ℕ} (initial : RegisterState (Register d))
    (digits : Fin d → Fin (n + 1)) (point : Fin d → ℚ) (inputs : InputFits initial digits point)
    (hAccumulator : initial.bank product = 1) :
    (result (List.finRange d) initial).bank product =
      bernsteinTensorMap (fun _ => n) point (bernsteinUnitColumn digits) := by
  rw [tensor_product (List.finRange d) initial digits point inputs, hAccumulator, one_mul]
  rw [← List.ofFn_eq_map, List.prod_ofFn]
  simp [bernsteinTensorMap, bernsteinUnitColumn, ite_mul]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTensorWeight
