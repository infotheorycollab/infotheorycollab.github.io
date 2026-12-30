import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinHessianStencil
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRationalRegisterBounds

/-! # Fixed rational arithmetic for the scalar Hessian stencil -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinStencilArithmetic

open BernsteinHessianFactors

inductive Register where
  | degree | atZero | atOne | atTwo | one | two | difference | factor | result
  deriving DecidableEq

instance : Fintype Register :=
  ⟨{.degree, .atZero, .atOne, .atTwo, .one, .two, .difference, .factor, .result}, by intro r; cases r <;> simp⟩

inductive Order where
  | value | first | second

def order {d : ℕ} (r s i : Fin d) : Order :=
  if i = s then (if i = r then .second else .first) else if i = r then .first else .value

def degreeDrop {d : ℕ} (r s i : Fin d) : ℕ :=
  (if i = r then 1 else 0) + (if i = s then 1 else 0)

/-- Load the differentiated degree by subtracting a fixed literal. -/
theorem reduced_degree {d n : ℕ} (hn : 2 ≤ n) (r s i : Fin d) :
    (n : ℚ) - (degreeDrop r s i : ℚ) = (secondDegrees n r s i : ℚ) := by
  have drop_le : degreeDrop r s i ≤ n := by
    unfold degreeDrop
    split <;> split <;> omega
  rw [← Nat.cast_sub drop_le]
  congr 1
  by_cases hr : i = r <;> by_cases hs : i = s
  · have hsr : s = r := hs.symm.trans hr
    simp [degreeDrop, secondDegrees, Function.update_apply, hr, hs, hsr]
  · have hrs : r ≠ s := fun eq => hs (hr.trans eq)
    simp [degreeDrop, secondDegrees, hr, hrs, Ne.symm hrs]
  · have hsr : s ≠ r := fun h => hr (hs.trans h)
    simp [degreeDrop, secondDegrees, Function.update_apply, hr, hs, hsr]
  · simp [degreeDrop, secondDegrees, Function.update_apply, hr, hs]

def code : Order → List (Instruction Register)
  | .value => [⟨.mul, .one, .atZero, .result⟩]
  | .first => [⟨.sub, .atOne, .atZero, .difference⟩, ⟨.mul, .degree, .difference, .result⟩]
  | .second => [⟨.mul, .two, .atOne, .difference⟩, ⟨.sub, .atTwo, .difference, .difference⟩,
      ⟨.add, .difference, .atZero, .difference⟩, ⟨.sub, .degree, .one, .factor⟩,
      ⟨.mul, .degree, .factor, .factor⟩, ⟨.mul, .factor, .difference, .result⟩]

def weight (n : ℕ) (atZero atOne atTwo : ℚ) : Order → ℚ
  | .value => atZero
  | .first => (n : ℚ) * (atOne - atZero)
  | .second => (n : ℚ) * ((n : ℚ) - 1) * (atTwo - 2 * atOne + atZero)

theorem result_exact (kind : Order) (s : RegisterState Register) (n : ℕ) (w₀ w₁ w₂ : ℚ)
    (hDegree : s.bank .degree = (n : ℚ)) (hZero : s.bank .atZero = w₀) (hOne : s.bank .atOne = w₁)
    (hTwo : s.bank .atTwo = w₂) (one : s.bank .one = 1) (two : s.bank .two = 2) :
    (sequenceResult (code kind) s).bank .result = weight n w₀ w₁ w₂ kind := by
  cases kind <;>
    simp [code, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, hDegree, hZero, hOne, hTwo, one, two, weight]

/-- The exact scalar stencil uses the original degree as the multiplier and
evaluates its shifted weights at the differentiated degree. -/
theorem stencil_exact {d n : ℕ} (hn : 2 ≤ n) (r s i : Fin d) (column : ℕ) (x : ℚ) :
    let coeff := fun j => shiftedWeight (secondDegrees n r s i) column j x
    weight n (coeff 0) (coeff 1) (coeff 2) (order r s i) = stencilWeight n r s i column x := by
  have hn₁ : 1 ≤ n := by omega
  by_cases hs : i = s <;> by_cases hr : i = r
  · have hsr : s = r := hs.symm.trans hr
    simp [order, stencilWeight, hs, hsr, weight, Nat.cast_sub hn₁, Nat.cast_sub hn] <;> ring_nf <;> simp
  · have hsr : s ≠ r := fun same => hr (hs.trans same)
    simp [order, stencilWeight, hs, hr, hsr, weight, Nat.cast_sub hn₁]
  · have hrs : r ≠ s := fun eq => hs (hr.trans eq)
    simp [order, stencilWeight, hr, hrs, weight, Nat.cast_sub hn₁]
  · simp [order, stencilWeight, hs, hr, weight]

def inTime (solver : KhachiyanBinarySolver) (kind : Order) (s : RegisterState Register) {B : ℕ} (fits : BankFits B s) :
    (routine solver (code kind)).Runs (memory solver s) (memory solver (sequenceResult (code kind) s))
      ((code kind).length * stepBudget solver (listHeight (code kind).length B) + 1) :=
  fixedListInTime solver (code kind) s fits

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinStencilArithmetic

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinHessianFactors

open scoped BigOperators

theorem curvature_unit_stencil {d b n : ℕ} (hn : 2 ≤ n) (ι : Fin b → Fin d) (x : Fin d → ℚ) (v : Fin b → ℚ)
    (column : BernsteinLPColumn d n) :
    bernsteinCurvatureMap n hn ι x v (bernsteinUnitColumn column) =
      ∑ r, ∑ s, v r * v s * ∏ i, stencilWeight n (ι r) (ι s) i (column i).val (x i) := by
  simp [bernsteinCurvatureMap, LinearMap.sum_apply, hessian_unit_stencil hn]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinHessianFactors
