import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaIntervalDerivatives

/-! # Expression trees for the exact residual formulas -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory RootExpression

variable {n : ℕ}

private def inputMass (a b p : RootExpression n) : RootExpression n := (1 - p) * a + p * b

private def auxiliaryExpr (a b p : RootExpression n) : RootExpression n :=
  (inputMass a b p).entropy - ((1 - p) * a.entropy + p * b.entropy)

private def priorExpr (a b p : RootExpression n) : RootExpression n :=
  (b - a) * (inputMass a b p).slope + a.entropy - b.entropy

private def receiverExpr (p : RootExpression n) : RootExpression n := (p / 2).entropy - p

private def receiverPriorExpr (p : RootExpression n) : RootExpression n := (p / 2).slope / 2 - 1

/-- Arithmetic expressions for the four equations of the binary-symmetric auxiliary. -/
def fjRootExpressions : Fin 4 → RootExpression 4 :=
  let a := coordinate 0
  let r := coordinate 1
  let xL := coordinate 2
  let xR := coordinate 3
  let d := fun t => auxiliaryExpr a (1 - a) t - receiverExpr t
  let d' := fun t => priorExpr a (1 - a) t - receiverPriorExpr t
  let s := d r / r
  let L := fun t => -(d t) / 2 + s * t
  let L' := fun t => -(d' t) / 2 + s
  let R := fun t => d t / 2
  let R' := fun t => d' t / 2
  let wL := (xR - 1 / 2) / (xR - xL)
  let wR := (1 / 2 - xL) / (xR - xL)
  let dA := fun t => (1 - 2 * t) * (inputMass a (1 - a) t).slope - a.slope
  ![d' r - s, L' xL - R' xR, L' xL * (xR - xL) - (R xR - L xL),
    -wL * dA xL + 2 * wL * (xL / r) * dA r + wR * dA xR]

/-- Arithmetic expressions for the six equations of the two skew-mirror auxiliaries. -/
def fgkRootExpressions (weight : ℚ) : Fin 6 → RootExpression 6 :=
  let lam := constant weight
  let a := coordinate 0
  let b := coordinate 1
  let r := coordinate 2
  let xL := coordinate 3
  let xR := coordinate 4
  let bR := coordinate 5
  let d := fun t => auxiliaryExpr a b t - receiverExpr t
  let d' := fun t => priorExpr a b t - receiverPriorExpr t
  let s := d r / r
  let L := fun t => -((1 - lam) / 2) * d t + s * t
  let L' := fun t => -((1 - lam) / 2) * d' t + s
  let R := fun t => ((1 + lam) / 2) * d t
  let R' := fun t => ((1 + lam) / 2) * d' t
  let B := fun t => ((1 - lam) / 2) * auxiliaryExpr a b (1 - t) - ((1 + lam) / 2) * auxiliaryExpr a b t
  let B' := fun t => -((1 - lam) / 2) * priorExpr a b (1 - t) - ((1 + lam) / 2) * priorExpr a b t
  let wL := (xR - 1 / 2) / (xR - xL)
  let wR := (1 / 2 - xL) / (xR - xL)
  let uB := 1 / (2 * bR)
  let d₀ := fun t => (1 - t) * ((inputMass a b t).slope - a.slope)
  let d₁ := fun t => t * ((inputMass a b t).slope - b.slope)
  let derivative := fun dG : RootExpression 6 → RootExpression 6 => -(1 - lam) * wL * dG xL +
    2 * wL * (xL / r) * dG r + (1 + lam) * wR * dG xR +
    uB * ((1 - lam) * dG (1 - bR) - (1 + lam) * dG bR)
  ![d' r - s, L' xL - R' xR, L' xL * (xR - xL) - (R xR - L xL),
    B' bR * bR - B bR, derivative d₀, derivative d₁]

private theorem RootExpression.value_one (z : Fin n → ℝ) : (1 : RootExpression n).value z = 1 := by
  change (((1 : ℚ) : ℝ)) = 1
  norm_num

private theorem RootExpression.value_two (z : Fin n → ℝ) : (2 : RootExpression n).value z = 2 := by
  change (((2 : ℚ) : ℝ)) = 2
  norm_num

private theorem RootExpression.value_add (z : Fin n → ℝ) (e f : RootExpression n) :
    (e + f).value z = e.value z + f.value z := rfl

private theorem RootExpression.value_sub (z : Fin n → ℝ) (e f : RootExpression n) :
    (e - f).value z = e.value z - f.value z := rfl

private theorem RootExpression.value_mul (z : Fin n → ℝ) (e f : RootExpression n) :
    (e * f).value z = e.value z * f.value z := rfl

private theorem RootExpression.value_div (z : Fin n → ℝ) (e f : RootExpression n) :
    (e / f).value z = e.value z / f.value z := rfl

private theorem RootExpression.value_neg (z : Fin n → ℝ) (e : RootExpression n) :
    (-e).value z = -e.value z := rfl

/-- The four computable expression trees evaluate to the actual Lean residuals. -/
theorem fjRootExpressions_value (z : Fin 4 → ℝ) (i : Fin 4) :
    (fjRootExpressions i).value z = FJStationarity z i := by
  fin_cases i <;>
    simp only [fjRootExpressions, FJStationarity, Matrix.cons_val_zero, Matrix.cons_val_succ,
      inputMass, auxiliaryExpr, priorExpr, receiverExpr, receiverPriorExpr, RootExpression.value_add,
      RootExpression.value_sub, RootExpression.value_mul, RootExpression.value_div, RootExpression.value_neg,
      RootExpression.value_one, RootExpression.value_two, RootExpression.value] <;> rfl

/-- The weighted trees evaluate to the actual residuals, at exactly the same prior weight. -/
theorem fgkRootExpressions_value (weight : ℚ) (z : Fin 6 → ℝ) (i : Fin 6) :
    (fgkRootExpressions weight i).value z = FGKStationarity (weight : ℝ) z i := by
  fin_cases i <;>
    simp only [fgkRootExpressions, FGKStationarity, Matrix.cons_val_zero, Matrix.cons_val_succ,
      inputMass, auxiliaryExpr, priorExpr, receiverExpr, receiverPriorExpr, RootExpression.value_add,
      RootExpression.value_sub, RootExpression.value_mul, RootExpression.value_div, RootExpression.value_neg,
      RootExpression.value_one, RootExpression.value_two, RootExpression.value] <;> rfl

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fjRootExpressions_value,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkRootExpressions_value] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
