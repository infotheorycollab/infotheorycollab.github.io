import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateSolverBudget
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateExecution

/-! # Arithmetic budget for reducing the exact dual grid replies -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory
open scoped BigOperators
namespace RationalTwoWayInput

/-- Height budget for the grid reply, penalty coordinates and cut-set estimate. -/
def gridFoldOperandHeight (I : RationalTwoWayInput) (solver : KhachiyanBinarySolver) (S : ℕ) : ℕ :=
  let B := I.binaryEncoding.length
  I.k * I.l + residualEntropyHeight I.k I.l (B + 5) (B + I.k * I.l) +
    I.gridOperandHeight S + I.gridReplyHeightCap solver S

theorem GridMeshBound.fold_budget {I : RationalTwoWayInput} {S : ℕ} (h : I.GridMeshBound S)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (solver : KhachiyanBinarySolver)
    (hk : 0 < I.k) (hl : 0 < I.l) (hdim : 1 ≤ (I.k - 1) + (I.l - 1))
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    let out := rationalDualPostprocess (I.k * I.l : ℕ) (cutSetApproximation I.tolerance I.p)
      I.penaltyCutoff I.Dmax I.tolerance I.interiorBudget (fun g => (solver.execute (I.programAt g)).getD 0)
    let B := I.gridFoldOperandHeight solver S
    BernsteinRatHeight out.value (7 * B + 3) ∧ (∀ s ∈ out.steps, s.heightBound (7 * B + 3)) ∧
      out.steps.length ≤ 6 + 7 * S ^ 2 ∧ ∀ prefactor degree : ℕ,
      (out.steps.map (RationalPostStep.bitCharge prefactor degree)).sum ≤
        (6 + 7 * S ^ 2) * (prefactor * (4 * (7 * B + 3) + 8) ^ degree) := by
  let B := I.gridFoldOperandHeight solver S
  let K : ℚ := (I.k * I.l : ℕ)
  let CP := cutSetApproximation I.tolerance I.p
  have hM : 0 < I.penaltyCutoff := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨hD₁, hD₂⟩ := I.interiorBudget_pos hk hl hD hγ
  obtain ⟨hp, _, _, _, _, hγB⟩ := I.binaryInput_heights
  have hK0 : BernsteinRatHeight K (I.k * I.l) := BernsteinRatHeight.natCast Nat.lt_two_pow_self.le
  have hK : BernsteinRatHeight K B := hK0.mono (by dsimp only [B, gridFoldOperandHeight]; omega)
  have hCP0 := cutSetApproximation_height hγ hp hγB
  simp only [Fintype.card_fin] at hCP0
  have hCP : BernsteinRatHeight CP B := hCP0.mono (by dsimp only [B, gridFoldOperandHeight]; omega)
  have hs₁ := (Nat.le_succ _).trans h.axis₁
  have hs₂ := (Nat.le_succ _).trans h.axis₂
  have hzero : (0, 0) ∈ I.penaltyGrid := Finset.mem_product.mpr
    ⟨rationalDualGrid_zero _ _ _ _, rationalDualGrid_zero _ _ _ _⟩
  obtain ⟨_, _, _, hD'₁, hD'₂⟩ := I.gridOperand_heights hzero hs₁ hs₂
  have hdata : I.gridOperandHeight S ≤ B := by dsimp only [B, gridFoldOperandHeight]; omega
  have hreply : ∀ g ∈ I.penaltyGrid, BernsteinRatHeight g.1 B ∧ BernsteinRatHeight g.2 B ∧
      BernsteinRatHeight ((solver.execute (I.programAt g)).getD 0) B := by
    intro g hg
    obtain ⟨ha, hb, _⟩ := I.gridOperand_heights hg hs₁ hs₂
    have hOut := h.reply_height_bound solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1 hg
    obtain ⟨hF, hB, _⟩ := I.programAt_correct solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1 g hg
    simp only [solver.execute_eq _ hF hB, Option.getD_some]
    exact ⟨ha.mono hdata, hb.mono hdata, hOut.mono (by dsimp only [B, gridFoldOperandHeight]; omega)⟩
  obtain ⟨hv, hs, hlen, hcost⟩ := rationalDualPostprocess_height_and_steps
    (fun g => (solver.execute (I.programAt g)).getD 0) hM hD₁ hD₂ hK hCP (hD'₁.mono hdata) (hD'₂.mono hdata) hreply
  have hcard : 6 + 7 * I.penaltyGrid.card ≤ 6 + 7 * S ^ 2 := by have hG := h.grid_card; omega
  exact ⟨hv, hs, hlen.le.trans hcard, fun p d => (hcost p d).trans (Nat.mul_le_mul_right _ hcard)⟩

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
