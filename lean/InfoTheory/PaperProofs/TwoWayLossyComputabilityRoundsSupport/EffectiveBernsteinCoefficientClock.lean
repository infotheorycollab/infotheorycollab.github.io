import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTensorPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCoefficientBranches
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinDecodePolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCurvaturePolynomial

/-! # Polynomial clocks and register bounds for objective and constraint coefficients -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {σ : Type}

open BernsteinFields
open BernsteinFieldBank (dimension)
open BernsteinFieldProgram (coefficientCost coefficientHeight)
open BernsteinRowContinuation (Mode)

private def signSteps (negative : Bool) : ℕ := if negative then 2 else 0

private noncomputable def signedBank (d : ℕ) (n B : MvPolynomial σ ℕ) (negative : Bool) : MvPolynomial σ ℕ :=
  height (signSteps negative) (tensorWidth n d B)

private theorem signedBank_eval (x : σ → ℕ) (d : ℕ) (n B : MvPolynomial σ ℕ) (negative : Bool) :
    MvPolynomial.eval x (signedBank d n B negative) =
      BernsteinTensorWeight.signedWidth d (MvPolynomial.eval x n) (MvPolynomial.eval x B) negative := by
  rw [signedBank, height_eval, tensorWidth_eval]
  cases negative <;> rfl

private noncomputable def signedClock (solver : KhachiyanBinarySolver) (d : ℕ) (n B : MvPolynomial σ ℕ)
    (negative : Bool) : MvPolynomial σ ℕ :=
  tensorCost solver n d B + (MvPolynomial.C (signSteps negative) * step solver (signedBank d n B negative) + 1)

private theorem signedClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (d : ℕ) (n B : MvPolynomial σ ℕ)
    (negative : Bool) : MvPolynomial.eval x (signedClock solver d n B negative) =
      BernsteinTensorWeight.signedTime solver d (MvPolynomial.eval x n) (MvPolynomial.eval x B) negative := by
  simp only [signedClock, map_add, map_mul, map_one, MvPolynomial.eval_C, step_eval, signedBank_eval, tensorCost_eval]
  cases negative <;> rfl

noncomputable def objectiveBank (d : ℕ) (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := B + signedBank d n (height 1 B) false

noncomputable def objectiveClock (solver : KhachiyanBinarySolver) (d : ℕ) (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  unrankClock solver d B + ((step solver (height 1 B) + 1) + signedClock solver d n (height 1 B) false)

@[simp] theorem objectiveBank_eval (x : σ → ℕ) (d : ℕ) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval x (objectiveBank d n B) = objectiveWidth d (MvPolynomial.eval x n) (MvPolynomial.eval x B) := by
  simp [objectiveBank, objectiveWidth, signedBank_eval]

@[simp] theorem objectiveClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (d : ℕ) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval x (objectiveClock solver d n B) =
      objectiveTime solver d (MvPolynomial.eval x n) (MvPolynomial.eval x B) := by
  simp [objectiveClock, objectiveTime, step_eval, signedClock_eval]

private noncomputable def simplexBank (d : ℕ) (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let initial := height 1 B
  let digits := height (BernsteinCoordinates.code d false).length initial
  initial + (digits + signedBank d n digits true)

private theorem simplexBank_eval_le (x : σ → ℕ) (k l : ℕ) (n B : MvPolynomial σ ℕ) :
    BernsteinFieldBank.simplexCoefficientWidth k l (MvPolynomial.eval x n) (MvPolynomial.eval x B) ≤
      MvPolynomial.eval x (simplexBank (dimension k l) n B) := by
  simp only [simplexBank, map_add, height_eval, signedBank_eval, BernsteinFieldBank.simplexCoefficientWidth,
    BernsteinSimplexCoefficient.width]
  apply Nat.add_le_add_left
  exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

private noncomputable def simplexClock (solver : KhachiyanBinarySolver) (d : ℕ) (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let initial := height 1 B
  let steps := (BernsteinCoordinates.code d false).length
  let digits := height steps initial
  (step solver initial + 1) + (MvPolynomial.C steps * step solver digits + 1 + signedClock solver d n digits true)

private theorem simplexClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (k l : ℕ) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval x (simplexClock solver (dimension k l) n B) =
      BernsteinFieldBank.simplexCoefficientTime solver k l (MvPolynomial.eval x n) (MvPolynomial.eval x B) := by
  simp [simplexClock, BernsteinFieldBank.simplexCoefficientTime, BernsteinSimplexCoefficient.time,
    step_eval, signedClock_eval]

private noncomputable def coordinateBank (m : ℕ) (direction : Bool) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  height (BernsteinCoordinates.code m direction).length B

private theorem coordinateBank_eval (x : σ → ℕ) (m : ℕ) (direction : Bool) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval x (coordinateBank m direction B) =
      BernsteinCurvatureCoordinates.coordinateWidth m direction (MvPolynomial.eval x B) := by
  simp [coordinateBank, BernsteinCurvatureCoordinates.coordinateWidth]

private noncomputable def coordinateClock (solver : KhachiyanBinarySolver) (m : ℕ) (direction : Bool)
    (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  MvPolynomial.C (BernsteinCoordinates.code m direction).length * step solver (coordinateBank m direction B) + 1

private theorem coordinateClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver)
    (m : ℕ) (direction : Bool) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval x (coordinateClock solver m direction B) =
      BernsteinCurvatureCoordinates.coordinateTime solver m direction (MvPolynomial.eval x B) := by
  simp [coordinateClock, BernsteinCurvatureCoordinates.coordinateTime, coordinateBank_eval, step_eval]

private noncomputable def rawCurvatureBank {d b : ℕ} (ι : Fin b → Fin d) (shift B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  curvatureBank ι shift (coordinateBank b true (coordinateBank d false B))

private theorem rawCurvatureBank_eval {d b n : ℕ} (x : σ → ℕ) (ι : Fin b → Fin d) (hn : 2 ≤ n)
    (shift B : MvPolynomial σ ℕ) (hShift : MvPolynomial.eval x shift = n - 2) :
    MvPolynomial.eval x (rawCurvatureBank ι shift B) =
      BernsteinCurvatureCoordinates.width ι n (MvPolynomial.eval x B) := by
  simp [rawCurvatureBank, curvatureBank_eval x ι hn hShift, coordinateBank_eval,
    BernsteinCurvatureCoordinates.width, BernsteinCurvatureCoordinates.readyWidth]

private noncomputable def rawCurvatureClock {d b : ℕ} (solver : KhachiyanBinarySolver) (ι : Fin b → Fin d)
    (shift B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let simplex := coordinateBank d false B
  coordinateClock solver d false B + (coordinateClock solver b true simplex +
    curvatureTime solver ι shift (coordinateBank b true simplex))

private theorem rawCurvatureClock_eval {d b n : ℕ} (x : σ → ℕ) (solver : KhachiyanBinarySolver)
    (ι : Fin b → Fin d) (hn : 2 ≤ n) (shift B : MvPolynomial σ ℕ) (hShift : MvPolynomial.eval x shift = n - 2) :
    MvPolynomial.eval x (rawCurvatureClock solver ι shift B) =
      BernsteinCurvatureCoordinates.time solver ι n (MvPolynomial.eval x B) := by
  simp [rawCurvatureClock, coordinateClock_eval, curvatureTime_eval solver x ι hn hShift,
    coordinateBank_eval, BernsteinCurvatureCoordinates.time, BernsteinCurvatureCoordinates.readyWidth]

noncomputable def coefficientBank (k l : ℕ) (n shift B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  height 2 (height 2 B) + simplexBank (dimension k l) n B +
    (rawCurvatureBank (BernsteinCurvatureBank.injection (k := k) (l := l) .left) shift B +
     rawCurvatureBank (BernsteinCurvatureBank.injection (k := k) (l := l) .right) shift B)

theorem coefficientBank_eval_le (x : σ → ℕ) (k l n : ℕ) (hn : 2 ≤ n) (degree shift B : MvPolynomial σ ℕ)
    (hDegree : MvPolynomial.eval x degree = n) (hShift : MvPolynomial.eval x shift = n - 2) :
    coefficientHeight k l n (MvPolynomial.eval x B) ≤ MvPolynomial.eval x (coefficientBank k l degree shift B) := by
  have simplex := simplexBank_eval_le x k l degree B
  rw [hDegree] at simplex
  simp only [coefficientBank, coefficientHeight, map_add, height_eval,
    rawCurvatureBank_eval x _ hn shift B hShift, boxCoefficientWidth]
  omega

noncomputable def coefficientBranchClock (solver : KhachiyanBinarySolver) (k l : ℕ) (n shift B : MvPolynomial σ ℕ) : Mode → MvPolynomial σ ℕ
  | .box => (2 * step solver (height 2 B) + 1) + (2 * step solver (height 2 (height 2 B)) + 1 + 3)
  | .plain => simplexClock solver (dimension k l) n B
  | .left => rawCurvatureClock solver (BernsteinCurvatureBank.injection (k := k) (l := l) .left) shift B
  | .right => rawCurvatureClock solver (BernsteinCurvatureBank.injection (k := k) (l := l) .right) shift B

theorem coefficientBranchClock_eval (x : σ → ℕ) (solver : KhachiyanBinarySolver) (k l n : ℕ) (hn : 2 ≤ n)
    (degree shift B : MvPolynomial σ ℕ) (hDegree : MvPolynomial.eval x degree = n) (hShift : MvPolynomial.eval x shift = n - 2)
    (mode : Mode) :
    MvPolynomial.eval x (coefficientBranchClock solver k l degree shift B mode) =
      coefficientCost solver k l n (MvPolynomial.eval x B) mode := by
  cases mode <;> simp [coefficientBranchClock, coefficientCost, boxCoefficientTime, step_eval,
    simplexClock_eval x solver k l, hDegree, rawCurvatureClock_eval x solver _ hn shift B hShift]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
