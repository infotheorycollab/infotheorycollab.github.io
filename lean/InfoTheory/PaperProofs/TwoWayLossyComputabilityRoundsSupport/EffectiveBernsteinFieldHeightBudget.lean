import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinAffineHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinPrefixBank
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldSetupWidths
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPMatrixCounterStart
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalPrecision

/-! # A uniform numeric field width after counter and terminal preparation -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix

open BernsteinMeshRegisters

/-- This composes the certified header, counter, terminal setup, and precision
widths. The terminal preparation length is finite control, fixed at the alphabets. -/
def beforeHeightWidth (k l terminalSteps B S : ℕ) : ℕ :=
  BernsteinTerminalPrecision.width
    (listHeight terminalSteps (LPFieldProducer.startMatrixWidth (height k l B S)))

/-- Include the two additions which form the exact numeric mesh cap.
Extra fixed post-precision arithmetic can be charged before those additions. -/
def afterMeshCapWidth (k l terminalSteps extraSteps B S : ℕ) : ℕ :=
  listHeight 2 (listHeight extraSteps (beforeHeightWidth k l terminalSteps B S))

private theorem scale_add {a b A B t : ℕ} (ha : a ≤ A * t) (hb : b ≤ B * t) :
    a + b ≤ (A + B) * t := by
  rw [Nat.add_mul]
  exact Nat.add_le_add ha hb

private theorem scale_height {a A t : ℕ} (steps : ℕ) (ht : 1 ≤ t) (ha : a ≤ A * t) :
    listHeight steps a ≤ listHeight steps A * t := by
  unfold listHeight
  calc
    _ ≤ 2 ^ steps * (A * t + t) := Nat.mul_le_mul_left _ (Nat.add_le_add ha ht)
    _ = _ := by ring

private theorem scale_literal (a : ℕ) {t : ℕ} (ht : 1 ≤ t) : a ≤ a * t := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left a ht

private theorem scale_one {t : ℕ} (ht : 1 ≤ t) : (1 : ℕ) ≤ 1 * t := by simpa using ht

private theorem prefix_height_scale (k l B S : ℕ) :
    height k l B S ≤ height k l 1 1 * (B + S + 1) := by
  let T := B + S + 1
  have hT : 1 ≤ T := by unfold T; omega
  have hB : B ≤ 1 * T := by unfold T; omega
  have hS : S ≤ 1 * T := by unfold T; omega
  have initial := scale_add hB (scale_literal (literalHeight k l) hT)
  have degree := scale_height degreeBlock.length hT initial
  have afterDegree := scale_add (scale_add degree hS) (scale_one hT)
  have grid := scale_height gridBlock.length hT afterDegree
  have afterGrid := scale_add (scale_add grid hS) (scale_one hT)
  have afterDirections := scale_add (scale_add afterGrid hS) (scale_one hT)
  exact scale_height (BernsteinLPDimensions.code k l).length hT (scale_height 5 hT afterDirections)

theorem afterMeshCapWidth_scale (k l terminalSteps extraSteps B S : ℕ) :
    afterMeshCapWidth k l terminalSteps extraSteps B S ≤
      afterMeshCapWidth k l terminalSteps extraSteps 1 1 * (B + S + 1) := by
  let T := B + S + 1
  have hT : 1 ≤ T := by unfold T; omega
  have hPrefix := prefix_height_scale k l B S
  have counter := scale_add hPrefix (scale_height 5 hT hPrefix)
  have tPrep := scale_height terminalSteps hT counter
  have prepare := scale_height 3 hT tPrep
  have double := Nat.mul_le_mul_left 2 prepare
  rw [← Nat.mul_assoc] at double
  have precision := scale_add double (scale_one hT)
  have terminal := scale_height 16 hT precision
  exact scale_height 2 hT (scale_height extraSteps hT terminal)

def fieldHeightCoefficients (k l terminalSteps extraSteps columnSteps : ℕ) : BernsteinAffineHeight.Coefficients :=
  let factor := afterMeshCapWidth k l terminalSteps extraSteps 1 1
  ⟨factor, factor, factor + minimumSetupHeight columnSteps⟩

def computedFieldHeight (k l terminalSteps extraSteps columnSteps B S : ℕ) : ℕ :=
  (fieldHeightCoefficients k l terminalSteps extraSteps columnSteps).eval B S

theorem computedFieldHeight_formula (k l terminalSteps extraSteps columnSteps B S : ℕ) :
    computedFieldHeight k l terminalSteps extraSteps columnSteps B S =
      afterMeshCapWidth k l terminalSteps extraSteps 1 1 * (B + S + 1) + minimumSetupHeight columnSteps := by
  simp only [computedFieldHeight, fieldHeightCoefficients, BernsteinAffineHeight.Coefficients.eval]
  ring

theorem afterMeshCapWidth_le_computed (k l terminalSteps extraSteps columnSteps B S : ℕ) :
    afterMeshCapWidth k l terminalSteps extraSteps B S ≤
      computedFieldHeight k l terminalSteps extraSteps columnSteps B S := by
  rw [computedFieldHeight_formula]
  exact (afterMeshCapWidth_scale ..).trans (Nat.le_add_right _ _)

theorem minimumSetupHeight_le_computed (k l terminalSteps extraSteps columnSteps B S : ℕ) :
    minimumSetupHeight columnSteps ≤ computedFieldHeight k l terminalSteps extraSteps columnSteps B S := by
  rw [computedFieldHeight_formula]
  exact Nat.le_add_left _ _

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix
