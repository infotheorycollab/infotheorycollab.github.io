import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCurvatureCoordinates
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCurvaturePolynomial

/-! # Polynomial budgets for Bernstein curvature evaluation from loaded grid digits -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {d b : ℕ}

private noncomputable def coordinateBank (m : ℕ) (direction : Bool) (B : Poly) : Poly :=
  MvPolynomial.C (2 ^ (BernsteinCoordinates.code m direction).length) * (B + 1)

private theorem coordinateBank_eval (inputs : Fin 2 → ℕ) (m : ℕ) (direction : Bool) (B : Poly) :
    MvPolynomial.eval inputs (coordinateBank m direction B) =
      BernsteinCurvatureCoordinates.coordinateWidth m direction (MvPolynomial.eval inputs B) := by
  simp [coordinateBank, BernsteinCurvatureCoordinates.coordinateWidth, listHeight]

private noncomputable def coordinateCost (solver : KhachiyanBinarySolver) (m : ℕ)
    (direction : Bool) (B : Poly) : Poly :=
  MvPolynomial.C (BernsteinCoordinates.code m direction).length * step solver (coordinateBank m direction B) + 1

private theorem coordinateCost_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ)
    (m : ℕ) (direction : Bool) (B : Poly) :
    MvPolynomial.eval inputs (coordinateCost solver m direction B) =
      BernsteinCurvatureCoordinates.coordinateTime solver m direction (MvPolynomial.eval inputs B) := by
  simp [coordinateCost, BernsteinCurvatureCoordinates.coordinateTime, coordinateBank_eval, step_eval]

/-- Register height after both coordinate stages and the curvature computation. -/
noncomputable def rawCurvatureBank (ι : Fin b → Fin d) (M B : Poly) : Poly :=
  curvatureBank ι M (coordinateBank b true (coordinateBank d false B))

theorem rawCurvatureBank_eval (inputs : Fin 2 → ℕ) (ι : Fin b → Fin d) {n : ℕ} (hn : 2 ≤ n)
    {M : Poly} (hm : MvPolynomial.eval inputs M = n - 2) (B : Poly) :
    MvPolynomial.eval inputs (rawCurvatureBank ι M B) =
      BernsteinCurvatureCoordinates.width ι n (MvPolynomial.eval inputs B) := by
  simp [rawCurvatureBank, curvatureBank_eval inputs ι hn hm, coordinateBank_eval,
    BernsteinCurvatureCoordinates.width, BernsteinCurvatureCoordinates.readyWidth]

/-- Transition budget including the conversion of both raw coordinate vectors. -/
noncomputable def rawCurvatureTime (solver : KhachiyanBinarySolver) (ι : Fin b → Fin d) (M B : Poly) : Poly :=
  let H := coordinateBank d false B
  coordinateCost solver d false B + (coordinateCost solver b true H +
    curvatureTime solver ι M (coordinateBank b true H))

theorem rawCurvatureTime_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ)
    (ι : Fin b → Fin d) {n : ℕ} (hn : 2 ≤ n) {M : Poly}
    (hm : MvPolynomial.eval inputs M = n - 2) (B : Poly) :
    MvPolynomial.eval inputs (rawCurvatureTime solver ι M B) =
      BernsteinCurvatureCoordinates.time solver ι n (MvPolynomial.eval inputs B) := by
  simp [rawCurvatureTime, coordinateCost_eval, curvatureTime_eval solver inputs ι hn hm, coordinateBank_eval,
    BernsteinCurvatureCoordinates.time, BernsteinCurvatureCoordinates.readyWidth]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
