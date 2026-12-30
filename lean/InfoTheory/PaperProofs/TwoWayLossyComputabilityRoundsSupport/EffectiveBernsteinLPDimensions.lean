import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPSerialization
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Compute the exact LP header dimensions from the Bernstein mesh counts -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinLPDimensions

inductive Register where
  | degree | grid | directions | one | two
  | columnBase | simplexBase | directionBase | variables | simplexPoints
  | leftDirections | rightDirections | directionsPerPoint | pointRows | constraints
  deriving DecidableEq

instance : Fintype Register :=
  ⟨{.degree, .grid, .directions, .one, .two, .columnBase, .simplexBase, .directionBase,
     .variables, .simplexPoints, .leftDirections, .rightDirections, .directionsPerPoint, .pointRows,
     .constraints}, by intro r; cases r <;> simp⟩

private def setup : List (Instruction Register) :=
  [⟨.add, .degree, .one, .columnBase⟩,
   ⟨.add, .grid, .one, .simplexBase⟩,
   ⟨.mul, .two, .directions, .directionBase⟩,
   ⟨.add, .directionBase, .one, .directionBase⟩]

private def fixedPower (source destination : Register) (exponent : ℕ) : List (Instruction Register) :=
  ⟨.mul, .one, .one, destination⟩ :: List.replicate exponent ⟨.mul, destination, source, destination⟩

private def combine : List (Instruction Register) :=
  [⟨.add, .leftDirections, .rightDirections, .directionsPerPoint⟩,
   ⟨.add, .directionsPerPoint, .one, .directionsPerPoint⟩,
   ⟨.mul, .simplexPoints, .directionsPerPoint, .pointRows⟩,
   ⟨.mul, .two, .variables, .constraints⟩,
   ⟨.add, .constraints, .pointRows, .constraints⟩]

/-- Alphabet sizes fix the instruction list. The canonical mesh counts are data. -/
def code (k l : ℕ) : List (Instruction Register) :=
  let d := (k - 1) + (l - 1)
  setup ++ fixedPower .columnBase .variables d ++ fixedPower .simplexBase .simplexPoints d ++
    fixedPower .directionBase .leftDirections (k - 1) ++
    fixedPower .directionBase .rightDirections (l - 1) ++ combine

private theorem repeated_product (source destination : Register) (h : source ≠ destination)
    (exponent : ℕ) (bank : Register → ℚ) :
    (List.replicate exponent (⟨.mul, destination, source, destination⟩ : Instruction Register)).foldl
        (fun b instruction => instruction.execute b) bank =
      Function.update bank destination (bank destination * bank source ^ exponent) := by
  induction exponent generalizing bank with
  | zero => simp
  | succ exponent ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp only [Instruction.execute, AtanhOperation.eval, Function.update_self, Function.update_of_ne h,
      Function.update_idem, pow_succ]
    congr 1
    ring

private theorem fixedPower_result (source destination : Register) (h : source ≠ destination)
    (exponent : ℕ) (bank : Register → ℚ) (one : bank .one = 1) :
    (fixedPower source destination exponent).foldl (fun b instruction => instruction.execute b) bank =
      Function.update bank destination (bank source ^ exponent) := by
  rw [fixedPower, List.foldl_cons, repeated_product source destination h]
  simp only [Instruction.execute, AtanhOperation.eval, Function.update_self,
    Function.update_of_ne h, Function.update_idem, one, one_mul]

/-- The machine writes exactly the variable count and the padded inequality count. -/
theorem counts_exact (k l n N J : ℕ) (initial : RegisterState Register)
    (hn : initial.bank .degree = (n : ℚ)) (hN : initial.bank .grid = (N : ℚ))
    (hJ : initial.bank .directions = (J : ℚ)) (hOne : initial.bank .one = 1)
    (hTwo : initial.bank .two = 2) :
    let out := (sequenceResult (code k l) initial).bank
    out .variables = (((n + 1) ^ ((k - 1) + (l - 1)) : ℕ) : ℚ) ∧
      out .constraints = (paddedBernsteinRowCount k l n N J : ℚ) := by
  let prepared := Function.update (Function.update (Function.update initial.bank .columnBase ((n : ℚ) + 1))
    .simplexBase ((N : ℚ) + 1)) .directionBase (2 * (J : ℚ) + 1)
  have hSetup : setup.foldl (fun b op => op.execute b) initial.bank = prepared := by
    funext r
    cases r <;> simp [prepared, setup, Instruction.execute, AtanhOperation.eval,
      hn, hN, hJ, hOne, hTwo]
  simp only [sequenceResult_bank, code, List.foldl_append, hSetup]
  rw [fixedPower_result .columnBase .variables (by decide) _ _ (by simp [prepared, hOne]),
    fixedPower_result .simplexBase .simplexPoints (by decide) _ _ (by simp [prepared, hOne]),
    fixedPower_result .directionBase .leftDirections (by decide) _ _ (by simp [prepared, hOne]),
    fixedPower_result .directionBase .rightDirections (by decide) _ _ (by simp [prepared, hOne])]
  constructor <;> simp [prepared, combine, Instruction.execute, AtanhOperation.eval,
    paddedBernsteinRowCount, hOne, hTwo] <;> push_cast <;> ring_nf <;> simp

/-- The arithmetic header program leaves these exact radix words available
for the subsequent row and column decoders. -/
structure Radices (out : RegisterState Register) (k l n N J : ℕ) : Prop where
  degree : out.bank .degree = (n : ℚ)
  grid : out.bank .grid = (N : ℚ)
  directions : out.bank .directions = (J : ℚ)
  one : out.bank .one = 1
  two : out.bank .two = 2
  columnBase : out.bank .columnBase = ((n + 1 : ℕ) : ℚ)
  simplexBase : out.bank .simplexBase = ((N + 1 : ℕ) : ℚ)
  directionBase : out.bank .directionBase = ((2 * J + 1 : ℕ) : ℚ)
  simplexPoints : out.bank .simplexPoints = (((N + 1) ^ ((k - 1) + (l - 1)) : ℕ) : ℚ)
  leftDirections : out.bank .leftDirections = (((2 * J + 1) ^ (k - 1) : ℕ) : ℚ)
  rightDirections : out.bank .rightDirections = (((2 * J + 1) ^ (l - 1) : ℕ) : ℚ)
  directionsPerPoint : out.bank .directionsPerPoint =
    ((1 + ((2 * J + 1) ^ (k - 1) + (2 * J + 1) ^ (l - 1)) : ℕ) : ℚ)

theorem radices_exact (k l n N J : ℕ) (initial : RegisterState Register)
    (hn : initial.bank .degree = (n : ℚ)) (hN : initial.bank .grid = (N : ℚ))
    (hJ : initial.bank .directions = (J : ℚ)) (hOne : initial.bank .one = 1)
    (hTwo : initial.bank .two = 2) :
    Radices (sequenceResult (code k l) initial) k l n N J := by
  let prepared := Function.update (Function.update (Function.update initial.bank .columnBase ((n : ℚ) + 1))
    .simplexBase ((N : ℚ) + 1)) .directionBase (2 * (J : ℚ) + 1)
  have hSetup : setup.foldl (fun b op => op.execute b) initial.bank = prepared := by
    funext r
    cases r <;> simp [prepared, setup, Instruction.execute, AtanhOperation.eval, hn, hN, hJ, hOne, hTwo]
  constructor <;> simp only [sequenceResult_bank, code, List.foldl_append, hSetup]
  all_goals
    rw [fixedPower_result .columnBase .variables (by decide) _ _ (by simp [prepared, hOne]),
      fixedPower_result .simplexBase .simplexPoints (by decide) _ _ (by simp [prepared, hOne]),
      fixedPower_result .directionBase .leftDirections (by decide) _ _ (by simp [prepared, hOne]),
      fixedPower_result .directionBase .rightDirections (by decide) _ _ (by simp [prepared, hOne])]
    simp [prepared, combine, Instruction.execute, AtanhOperation.eval, hn, hN, hJ, hOne, hTwo, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow]
  ring

/-- The binary header stage uses one fixed finite routine for each alphabet pair. -/
def countsInTime (solver : KhachiyanBinarySolver) (k l : ℕ) (initial : RegisterState Register) {B : ℕ}
    (inputFits : BankFits B initial) :
    (routine solver (code k l)).Runs (memory solver initial) (memory solver (sequenceResult (code k l) initial))
      ((code k l).length * stepBudget solver (listHeight (code k l).length B) + 1) :=
  fixedListInTime solver (code k l) initial inputFits

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinLPDimensions
