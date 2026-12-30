import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalBinaryRounding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalEntropyEvaluation

/-! # Execute the rational entropy enclosure with binary arithmetic -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Execute the joint and marginal entropy computation using the binary
rational operations and logarithm evaluation. -/
def residualEntropyBinary {k l : ℕ} (bits : ℕ) (w : Fin k → Fin l → ℚ) : ℚ :=
  (residualEntropyEvaluationUsing AtanhArithmeticStep.valueBinary rationalBinaryLog2Evaluation
    (fun _ _ => []) bits w).1

theorem residualEntropyBinary_eq {k l : ℕ} (bits : ℕ) (w : Fin k → Fin l → ℚ) :
    residualEntropyBinary bits w = residualEntropyUpper bits w :=
  residualEntropyEvaluationUsing_value_eq _ _ _ (funext AtanhArithmeticStep.valueBinary_eq)
    (funext fun n => funext (rationalBinaryLog2Evaluation_eq n)) bits w

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
