import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaEvaluation
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaIntervalDerivatives

/-! # Exact decimal enclosures for the stationary chord values -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory RootExpression RootInterval

private def auxiliaryChordExpression {n : ℕ} (g₀ g₁ t : RootExpression n) : RootExpression n :=
  .entropy ((1 - t) * g₀ + t * g₁) - ((1 - t) * .entropy g₀ + t * .entropy g₁)

private def receiverChordExpression {n : ℕ} (t : RootExpression n) : RootExpression n :=
  .entropy (t / 2) - t

/-- The scalar chord expression with two rows, four contacts and the tilt as
its seven real inputs. -/
def exactChordExpression : RootExpression 7 :=
  let g₀ := RootExpression.coordinate 0
  let g₁ := RootExpression.coordinate 1
  let rL := RootExpression.coordinate 2
  let xL := RootExpression.coordinate 3
  let xR := RootExpression.coordinate 4
  let bR := RootExpression.coordinate 5
  let lam := RootExpression.coordinate 6
  let g := auxiliaryChordExpression g₀ g₁
  let y := receiverChordExpression
  let d := fun t => g t - y t
  let half := (1 : RootExpression 7) / 2
  let wL := (xR - half) / (xR - xL)
  let wR := 1 - wL
  let uL := xL / rL
  let uB := 1 / (2 * bR)
  (1 + lam) * y half - wL * (1 - lam) * d xL + 2 * wL * uL * d rL +
    wR * (1 + lam) * d xR + uB * ((1 - lam) * g (1 - bR) - (1 + lam) * g bR)

private theorem eval_add {n : ℕ} (z : Fin n → ℝ) (e f : RootExpression n) :
    (e + f).value z = e.value z + f.value z := rfl
private theorem eval_sub {n : ℕ} (z : Fin n → ℝ) (e f : RootExpression n) :
    (e - f).value z = e.value z - f.value z := rfl
private theorem eval_mul {n : ℕ} (z : Fin n → ℝ) (e f : RootExpression n) :
    (e * f).value z = e.value z * f.value z := rfl
private theorem eval_div {n : ℕ} (z : Fin n → ℝ) (e f : RootExpression n) :
    (e / f).value z = e.value z / f.value z := rfl
private theorem eval_one {n : ℕ} (z : Fin n → ℝ) : (1 : RootExpression n).value z = 1 := by
  change (((1 : ℚ) : ℝ)) = 1
  norm_num
private theorem eval_two {n : ℕ} (z : Fin n → ℝ) : (2 : RootExpression n).value z = 2 := by
  change (((2 : ℚ) : ℝ)) = 2
  norm_num

private theorem exactChordExpression_value (cw : ChordWitness) (g₀ g₁ : ℝ) :
    exactChordExpression.value ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR, cw.lam] =
      cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo g₀ g₁) := by
  have hY : leftReceiverInfo = f_a (1 / 2) := by
    funext t
    unfold leftReceiverInfo f_a
    rw [Known.binaryEntropy_half, mul_one, show (1 / 2 : ℝ) * t = t / 2 by ring]
  rw [← hY]
  let z : Fin 7 → ℝ := ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR, cw.lam]
  change exactChordExpression.value z = _
  have h₀ : z 0 = g₀ := rfl
  have h₁ : z 1 = g₁ := rfl
  have hr : z 2 = cw.rL := rfl
  have hL : z 3 = cw.xL := rfl
  have hR : z 4 = cw.xR := rfl
  have hB : z 5 = cw.bR := rfl
  have hW : z 6 = cw.lam := rfl
  simp only [exactChordExpression, auxiliaryChordExpression, receiverChordExpression,
    eval_add, eval_sub, eval_mul, eval_div, eval_one, eval_two, RootExpression.value, h₀, h₁, hr, hL, hR, hB, hW,
    auxiliaryInfo, leftReceiverInfo, ChordWitness.C0, ChordWitness.auxiliaryChordValue, ChordWitness.wL,
    ChordWitness.wR, ChordWitness.uL1, ChordWitness.uB1]
  ring

/-- Successful arithmetic evaluation bounds the exact chord value without
rounding either its witness or its channel rows to rational inputs. -/
theorem exactChordExpression_interval_contains (cw : ChordWitness) (g₀ g₁ : ℝ)
    (X : Fin 7 → RootInterval) (hX : ∀ i, (X i).Contains (![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR, cw.lam] i))
    {V D : RootInterval} (hI : intervals X (fun _ => point 0) exactChordExpression = some (V, D)) :
    V.Contains (cw.C0 (f_a (1 / 2)) + cw.auxiliaryChordValue (auxiliaryInfo g₀ g₁)) := by
  rw [← exactChordExpression_value]
  exact (intervals_sound X (fun _ => point 0) _ (fun _ => 0) hX
    (fun _ => by simpa only [Rat.cast_zero] using point_contains 0) _ hI).1

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  let axioms ← Lean.collectAxioms ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.exactChordExpression_interval_contains
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "The exact chord interval theorem depends on disallowed axioms: {extra}"
