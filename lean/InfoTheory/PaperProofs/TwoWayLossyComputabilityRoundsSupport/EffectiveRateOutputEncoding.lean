import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRatePostprocessBudget

/-! # Exact length bound on the reduced rational rate output -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
open scoped BigOperators
namespace RationalTwoWayInput

/-- The final rational code has polynomial tape length under the same scale
that controls the ordered solver batch and its rational fold. -/
theorem GridMeshBound.rate_output_length {I : RationalTwoWayInput} {S : ℕ}
    (h : I.GridMeshBound S) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (solver : KhachiyanBinarySolver)
    (hk : 0 < I.k) (hl : 0 < I.l) (hdim : 1 ≤ (I.k - 1) + (I.l - 1))
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    (encodeRational (I.solveByMachine solver)).length ≤ 4 * (7 * I.gridFoldOperandHeight solver S + 3) + 7 := by
  have hn : ¬(I.k = 1 ∧ I.l = 1) := by omega
  have hout := (h.fold_budget solver hk hl hdim hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1).1
  rw [encodeRational_length]
  change bernsteinRatBitLength (I.solveByMachine solver) ≤ _
  simp only [RationalTwoWayInput.solveByMachine, dif_pos hk, dif_pos hl, if_neg hn]
  exact hout.bitLength_le

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
