import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaKktChordSigns
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaRootParameterIntervals

/-! # Concrete rational KKT sign certificates for the stationary root boxes -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open RootExpression

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem singleKktExactSigns (j : Fin 4) : positiveOnBox singleKktParameterBox (singleChordSignExpressions j) = true := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem pairKktExactSigns (weighted : Bool) (j : Fin 7) :
    positiveOnBox (pairKktParameterBox weighted) (pairChordSignExpressions j) = true := by
  cases weighted <;> fin_cases j <;> decide +kernel

theorem singleKkt_signs_in_optimizerBox (cw : ChordWitness) {a : ℝ}
    (hz : ![a, cw.rL, cw.xL, cw.xR] ∈ optimizerBox fjOptimizerCenter) :
    let c := kktSymmetricCoefficient cw.kktSinglePriors cw.kktSingleWeights
    let N := cw.kktSingleSymmetricNumerator
    c 1 < 0 ∧ c 2 ≤ 0 ∧ 0 < N (1 / 4) ∧ N (1 / 2) < 0 :=
  singleChord_signs_of_exact_intervals cw singleKktParameterBox (singleKktParameterBox_contains cw hz) singleKktExactSigns

theorem pairKkt_signs_in_optimizerBox (weighted : Bool) (cw : ChordWitness) {g₀ g₁ : ℝ}
    (hLam : cw.lam = if weighted then certifiedBsscLam else 0)
    (hz : ![g₀, g₁, cw.rL, cw.xL, cw.xR, cw.bR] ∈ optimizerBox
      (if weighted then fgkWeightedOptimizerCenter else fgkOptimizerCenter)) :
    let c := kktOddsCoefficient cw.kktPairPriors cw.kktPairWeights
    let N := cw.kktPairOddsNumerator
    0 ≤ c 0 ∧ 0 ≤ c 1 ∧ 0 ≤ c 3 ∧ 0 ≤ c 4 ∧ 0 < N (1 / 4) ∧ N (1 / 2) < 0 ∧ 0 < N (3 / 4) :=
  pairChord_signs_of_exact_intervals cw (pairKktParameterBox weighted)
    (pairKktParameterBox_contains weighted cw hLam hz) (pairKktExactSigns weighted)

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.singleKkt_signs_in_optimizerBox,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.pairKkt_signs_in_optimizerBox] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
