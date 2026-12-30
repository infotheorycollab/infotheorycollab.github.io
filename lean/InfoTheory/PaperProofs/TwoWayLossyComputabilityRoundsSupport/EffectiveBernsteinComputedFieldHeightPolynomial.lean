import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinComputedFieldSetup
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinPrefixPolynomial

/-! # Exact polynomial clocks for physical field-height installation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix

open BernsteinTiming (Poly)

private noncomputable def heightLift (steps : ℕ) (B : Poly) : Poly := MvPolynomial.C (2 ^ steps) * (B + 1)

private theorem heightLift_eval (inputs : Fin 2 → ℕ) (steps : ℕ) (B : Poly) :
    MvPolynomial.eval inputs (heightLift steps B) = listHeight steps (MvPolynomial.eval inputs B) := by
  simp only [heightLift, listHeight, map_mul, map_add, map_one, MvPolynomial.eval_C]

noncomputable def affineHeightTimePolynomial (solver : KhachiyanBinarySolver) (c : BernsteinAffineHeight.Coefficients)
    (B : Poly) : Poly :=
  (5 * (4 * B + 8) + 1 + 4) +
    (5 * BernsteinTiming.step solver (heightLift 5 (B + MvPolynomial.C c.literalWidth)) + 1)

theorem affineHeightTimePolynomial_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ)
    (c : BernsteinAffineHeight.Coefficients) (B : Poly) :
    MvPolynomial.eval inputs (affineHeightTimePolynomial solver c B) =
      BernsteinAffineHeight.budget solver c (MvPolynomial.eval inputs B) := by
  simp only [affineHeightTimePolynomial, BernsteinAffineHeight.budget, BernsteinAffineHeight.stageWidth,
    LoadedBernsteinLiterals.budget, BernsteinTiming.step_eval, heightLift_eval,
    map_add, map_mul, map_ofNat, map_one, MvPolynomial.eval_C, Nat.reduceAdd]

noncomputable def beforeHeightWidthPolynomial (k l terminalSteps : ℕ) (B S : Poly) : Poly :=
  let h := heightPolynomial k l B S
  let pre := heightLift terminalSteps (h + heightLift 5 h)
  heightLift 16 (2 * heightLift 3 pre + 1)

theorem beforeHeightWidthPolynomial_eval (inputs : Fin 2 → ℕ) (k l terminalSteps : ℕ) (B S : Poly) :
    MvPolynomial.eval inputs (beforeHeightWidthPolynomial k l terminalSteps B S) =
      beforeHeightWidth k l terminalSteps (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs S) := by
  simp only [beforeHeightWidthPolynomial, beforeHeightWidth, LPFieldProducer.startMatrixWidth,
    BernsteinTerminalPrecision.width, BernsteinTerminalPrecision.precisionWidth, BernsteinTerminalPrecision.prepareWidth,
    heightLift_eval, heightPolynomial_eval, map_add, map_mul, map_ofNat, map_one]

noncomputable def computedFieldHeightPolynomial (k l terminalSteps extraSteps columnSteps : ℕ) (B S : Poly) : Poly :=
  MvPolynomial.C (afterMeshCapWidth k l terminalSteps extraSteps 1 1) * (B + S + 1) +
    MvPolynomial.C (minimumSetupHeight columnSteps)

theorem computedFieldHeightPolynomial_eval (inputs : Fin 2 → ℕ)
    (k l terminalSteps extraSteps columnSteps : ℕ) (B S : Poly) :
    MvPolynomial.eval inputs (computedFieldHeightPolynomial k l terminalSteps extraSteps columnSteps B S) =
      computedFieldHeight k l terminalSteps extraSteps columnSteps (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs S) := by
  simp only [computedFieldHeightPolynomial, computedFieldHeight_formula, map_add, map_mul, map_one,
    MvPolynomial.eval_C]

noncomputable def fieldHeightTimePolynomial (solver : KhachiyanBinarySolver)
    (k l terminalSteps extraSteps columnSteps : ℕ) (W : Poly) : Poly :=
  let width := heightLift 2 W
  (2 * BernsteinTiming.step solver width + 1) +
    affineHeightTimePolynomial solver (fieldHeightCoefficients k l terminalSteps extraSteps columnSteps) width

theorem fieldHeightTimePolynomial_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ)
    (k l terminalSteps extraSteps columnSteps : ℕ) (W : Poly) :
    MvPolynomial.eval inputs (fieldHeightTimePolynomial solver k l terminalSteps extraSteps columnSteps W) =
      fieldHeightTime solver k l terminalSteps extraSteps columnSteps (MvPolynomial.eval inputs W) := by
  simp only [fieldHeightTimePolynomial, fieldHeightTime, affineHeightTimePolynomial_eval,
    BernsteinTiming.step_eval, heightLift_eval, map_add, map_mul, map_ofNat, map_one]

variable {R : Type} {k l : ℕ}

noncomputable def computedSetupTimePolynomial (solver : KhachiyanBinarySolver) (L : ComputedSetupLayout k l R)
    (terminalSteps extraSteps columnSteps : ℕ) (B S : Poly) : Poly :=
  let C := heightLift extraSteps (beforeHeightWidthPolynomial k l terminalSteps B S)
  let H := computedFieldHeightPolynomial k l terminalSteps extraSteps columnSteps B S
  fieldHeightTimePolynomial solver k l terminalSteps extraSteps columnSteps C +
    setupTimePolynomial solver L.core (heightWord L.height) columnSteps H

theorem computedSetupTimePolynomial_eval (solver : KhachiyanBinarySolver) (inputs : Fin 2 → ℕ)
    (L : ComputedSetupLayout k l R) (terminalSteps extraSteps columnSteps : ℕ) (B S : Poly) :
    MvPolynomial.eval inputs (computedSetupTimePolynomial solver L terminalSteps extraSteps columnSteps B S) =
      computedSetupTime solver L terminalSteps extraSteps columnSteps (MvPolynomial.eval inputs B) (MvPolynomial.eval inputs S) := by
  simp only [computedSetupTimePolynomial, computedSetupTime, fieldHeightTimePolynomial_eval, heightLift_eval,
    beforeHeightWidthPolynomial_eval, computedFieldHeightPolynomial_eval, setupTimePolynomial_eval, map_add]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix
