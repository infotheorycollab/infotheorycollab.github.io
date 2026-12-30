import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateAlgorithm
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPComputedCertificate
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryInputHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBudgetBitBounds

/-! # Sizes of the programs submitted by the executable estimator -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
namespace RationalTwoWayInput

/-- All dual penalty pairs visited by the estimator. -/
def penaltyGrid (I : RationalTwoWayInput) : Finset (ℚ × ℚ) :=
  rationalDualGrid I.penaltyCutoff I.interiorBudget.1 I.Dmax I.tolerance ×ˢ
    rationalDualGrid I.penaltyCutoff I.interiorBudget.2 I.Dmax I.tolerance

theorem penaltyCutoff_height (I : RationalTwoWayInput) :
    BernsteinRatHeight I.penaltyCutoff (I.k * I.l) := by
  unfold penaltyCutoff rationalDualCutoff
  rw [← Nat.cast_one, ← Nat.cast_max]
  apply BernsteinRatHeight.natCast
  exact max_le Nat.one_le_two_pow (((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    Nat.lt_two_pow_self.le).trans Nat.lt_two_pow_self.le)

private theorem envelopeTolerance_height (I : RationalTwoWayInput) {B : ℕ}
    (hK : BernsteinRatHeight ((I.k * I.l : ℕ) : ℚ) B) (hγ : BernsteinRatHeight I.tolerance B) :
    BernsteinRatHeight I.envelopeTolerance (2 * B + 3) := by
  have h8 : BernsteinRatHeight (8 : ℚ) 3 := BernsteinRatHeight.natCast (n := 8) (by decide)
  exact (hγ.div (h8.mul hK)).mono (by omega)

/-- Common bit-height budget for scalar data and dual grid coordinates. -/
def gridOperandHeight (I : RationalTwoWayInput) (S : ℕ) : ℕ :=
  2 * S + 26 * (I.binaryEncoding.length + I.k * I.l + 1) + 82

theorem gridOperand_heights (I : RationalTwoWayInput) {S : ℕ} {g : ℚ × ℚ}
    (hg : g ∈ I.penaltyGrid)
    (hs₁ : rationalDualSubdivisions I.penaltyCutoff I.interiorBudget.1 I.Dmax I.tolerance ≤ S)
    (hs₂ : rationalDualSubdivisions I.penaltyCutoff I.interiorBudget.2 I.Dmax I.tolerance ≤ S) :
    BernsteinRatHeight g.1 (I.gridOperandHeight S) ∧
      BernsteinRatHeight g.2 (I.gridOperandHeight S) ∧
      BernsteinRatHeight I.envelopeTolerance (I.gridOperandHeight S) ∧
      BernsteinRatHeight I.interiorBudget.1 (I.gridOperandHeight S) ∧
      BernsteinRatHeight I.interiorBudget.2 (I.gridOperandHeight S) := by
  let B := I.binaryEncoding.length + I.k * I.l + 1
  have hB0 : I.binaryEncoding.length ≤ B := by dsimp only [B]; omega
  have hBK : I.k * I.l ≤ B := by dsimp only [B]; omega
  have hK : BernsteinRatHeight ((I.k * I.l : ℕ) : ℚ) B :=
    BernsteinRatHeight.natCast (hBK.trans Nat.lt_two_pow_self.le)
  have hM := I.penaltyCutoff_height.mono (show I.k * I.l ≤ 12 * B + 41 from by omega)
  obtain ⟨hp, hd₁, hd₂, hD₁, hD₂, hγ⟩ := I.binaryInput_heights
  have hγB := hγ.mono hB0
  obtain ⟨hD'₁, hD'₂⟩ := I.interiorBudget_height hK (fun z => (hp z).mono hB0)
    (fun x x' => (hd₁ x x').mono hB0) (fun y y' => (hd₂ y y').mono hB0)
    (hD₁.mono hB0) (hD₂.mono hB0) hγB
  obtain ⟨hg₁, hg₂⟩ := Finset.mem_product.mp hg
  have h1 := rationalDualGrid_height hM hD'₁ (hs₁.trans Nat.lt_two_pow_self.le) hg₁
  have h2 := rationalDualGrid_height hM hD'₂ (hs₂.trans Nat.lt_two_pow_self.le) hg₂
  have hε := I.envelopeTolerance_height hK hγB
  change BernsteinRatHeight g.1 (2 * S + 26 * B + 82) ∧
    BernsteinRatHeight g.2 (2 * S + 26 * B + 82) ∧
    BernsteinRatHeight I.envelopeTolerance (2 * S + 26 * B + 82) ∧
    BernsteinRatHeight I.interiorBudget.1 (2 * S + 26 * B + 82) ∧
    BernsteinRatHeight I.interiorBudget.2 (2 * S + 26 * B + 82)
  exact ⟨h1.mono (by omega), h2.mono (by omega), hε.mono (by omega),
    hD'₁.mono (by omega), hD'₂.mono (by omega)⟩

/-- One polynomial width budget for every matrix coefficient, including dummy rows. -/
def gridProgramBitWidth (I : RationalTwoWayInput) (S : ℕ) : ℕ :=
  4 * bernsteinLPHeightPolynomial ((I.k - 1) + (I.l - 1))
    (I.k + I.l + 3 * S + 2 + bernsteinComputedInputHeight I.k I.l S (I.gridOperandHeight S)) + 7

theorem programAt_sizes (I : RationalTwoWayInput) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    {S : ℕ} {g : ℚ × ℚ} (hg : g ∈ I.penaltyGrid) (hγ : 0 < I.tolerance)
    (hs₁ : rationalDualSubdivisions I.penaltyCutoff I.interiorBudget.1 I.Dmax I.tolerance ≤ S)
    (hs₂ : rationalDualSubdivisions I.penaltyCutoff I.interiorBudget.2 I.Dmax I.tolerance ≤ S)
    (hn : (I.meshesAt g).n + 1 ≤ S) (hN : (I.meshesAt g).N + 1 ≤ S)
    (hJ : 2 * (I.meshesAt g).J + 1 ≤ S) :
    let d := (I.k - 1) + (I.l - 1)
    (I.programAt g).numVariables ≤ S ^ d ∧
      (I.programAt g).numConstraints ≤ 2 * S ^ d + S ^ d * (1 + 2 * S ^ d) ∧
      (I.programAt g).maxBitLength ≤ I.gridProgramBitWidth S := by
  obtain ⟨hl₁, hl₂, hεB, _, _⟩ := I.gridOperand_heights hg hs₁ hs₂
  obtain ⟨hp, hd₁, hd₂, _, _, _⟩ := I.binaryInput_heights
  have hB : I.binaryEncoding.length ≤ I.gridOperandHeight S := by unfold gridOperandHeight; omega
  have hε : 0 < I.envelopeTolerance := by
    have hk : 0 < I.k := by simpa using (Fintype.card_pos : 0 < Fintype.card (Fin I.k))
    have hl : 0 < I.l := by simpa using (Fintype.card_pos : 0 < Fintype.card (Fin I.l))
    unfold envelopeTolerance
    positivity
  refine ⟨Nat.pow_le_pow_left hn _, paddedBernsteinRowCount_le hn hN hJ, ?_⟩
  exact bernsteinComputedMatrix_width (I.meshesAt_degree g) (fun z => (hp z).mono hB)
    (fun x x' => (hd₁ x x').mono hB) (fun y y' => (hd₂ y y').mono hB)
    hl₁ hl₂ I.penaltyCutoff_height hε hεB (by omega) (by omega) (by omega)

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
