import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateSolverBudget
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinMatrixIntermediateHeight

/-! # Uniform work and register bounds for the executed Bernstein coefficient formulas -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

private theorem matrixEntryOperations_mono {d n n' : ℕ} (h : n ≤ n') :
    ArithmeticWork.matrixEntryOperations d n ≤ ArithmeticWork.matrixEntryOperations d n' := by
  unfold ArithmeticWork.matrixEntryOperations
  gcongr

namespace RationalTwoWayInput

/-- Bound arithmetic counts and every recorded operand of a coefficient calculation
at any program submitted by the rate estimator. -/
theorem GridMeshBound.matrix_coefficient_budget {I : RationalTwoWayInput} {S : ℕ}
    (h : I.GridMeshBound S) {g : ℚ × ℚ} (hg : g ∈ I.penaltyGrid)
    (r : BernsteinLPRow I.k I.l (I.meshesAt g).n (I.meshesAt g).N (I.meshesAt g).J)
    (c : BernsteinLPColumn ((I.k - 1) + (I.l - 1)) (I.meshesAt g).n) :
    let d := (I.k - 1) + (I.l - 1)
    let hn := I.meshesAt_degree g
    (ArithmeticWork.matrixCoefficient hn r c).steps ≤ ArithmeticWork.matrixEntryOperations d S ∧
      ∀ q ∈ (ArithmeticHeightTrace.matrixCoefficient hn r c).registers,
        bernsteinRatBitLength q ≤ 4 * ArithmeticHeightTrace.matrixTraceWidth d S (3 * S + 1) + 7 := by
  obtain ⟨hn, hN, hJ⟩ := h.mesh g hg
  let n := (I.meshesAt g).n
  let d := (I.k - 1) + (I.l - 1)
  have hn' : n ≤ S := (Nat.le_succ _).trans hn
  have hN' : (I.meshesAt g).N ≤ 2 ^ S := ((Nat.le_succ _).trans hN).trans Nat.lt_two_pow_self.le
  have hJ' : 2 * (I.meshesAt g).J ≤ 2 ^ S := ((Nat.le_succ _).trans hJ).trans Nat.lt_two_pow_self.le
  refine ⟨(ArithmeticWork.matrixCoefficient_bound (I.meshesAt_degree g) r c).trans
    (matrixEntryOperations_mono hn'), fun q hq => ?_⟩
  have h := ArithmeticHeightTrace.matrixCoefficient_register_bits (I.meshesAt_degree g) hN' hJ' r c q hq
  have hm : ArithmeticHeightTrace.matrixTraceWidth d n (3 * S + 1) ≤
      ArithmeticHeightTrace.matrixTraceWidth d S (3 * S + 1) :=
    ArithmeticHeightTrace.matrixTraceWidth_mono hn' le_rfl
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _)

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
