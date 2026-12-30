import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaRootCertificate
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ExactInfimaRootDifferentiability

/-! # The three concrete roots in the manuscript's respective dyadic boxes -/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

def fjRationalCenter (i : Fin 4) : ℚ :=
  (![1899541071104318420906016725920504, 7770212940013706296469226203840865,
    2369858280302781113101300440290833, 8832457440171964276055004475353115] : Fin 4 → ℚ) i / 10 ^ 34

private def fgkRationalCenter (i : Fin 6) : ℚ :=
  (![1731364536730636063765266150647774, 7931315808307996667916480141150878,
    7764473310138594434162174286176492, 2315410233447750932870451890739258,
    8857441562744197633487238800890681, 7679885103426581973351995480235801] : Fin 6 → ℚ) i / 10 ^ 34

private def fgkWeightedRationalCenter (i : Fin 6) : ℚ :=
  (![1730467336792762509713234357137952, 7930383575764052684323241686350808,
    7764456603584789023924117579455944, 2315151418995840865452279449145826,
    8857298837415034140752420730830687, 7704539345573205349745942358935441] : Fin 6 → ℚ) i / 10 ^ 34

private def weightedLambda : ℚ := 86714198190487 / (5 * 10 ^ 17)

private theorem fjCenter_eq : (fun i => (fjRationalCenter i : ℝ)) = fjOptimizerCenter := by
  funext i
  fin_cases i <;> norm_num [fjRationalCenter, fjOptimizerCenter]

private theorem fgkCenter_eq : (fun i => (fgkRationalCenter i : ℝ)) = fgkOptimizerCenter := by
  funext i
  fin_cases i <;> norm_num [fgkRationalCenter, fgkOptimizerCenter]

private theorem fgkWeightedCenter_eq :
    (fun i => (fgkWeightedRationalCenter i : ℝ)) = fgkWeightedOptimizerCenter := by
  funext i
  fin_cases i <;> norm_num [fgkWeightedRationalCenter, fgkWeightedOptimizerCenter]

private theorem weightedLambda_eq : (weightedLambda : ℝ) = certifiedBsscLam := by
  norm_num [weightedLambda, certifiedBsscLam]

/-- The verified interval comparison at the four-coordinate center gives the
exact one-auxiliary root. -/
theorem fjOptimizerBox_exact_root_of_certificate
    (hCert : RootIntervalCertificate fjRootExpressions fjPreconditionerNumerators fjRationalCenter) :
    ∃! z, z ∈ optimizerBox fjOptimizerCenter ∧ FJStationarity z = 0 := by
  have hDiff (z : Fin 4 → ℝ) (hz : z ∈ optimizerBox (fun i => (fjRationalCenter i : ℝ))) :
      DifferentiableAt ℝ FJStationarity z := by
    rw [fjCenter_eq] at hz
    obtain ⟨hProb, hL, hR, hRX⟩ := fjOptimizerBox_open_and_ordered hz
    exact FJStationarity_differentiableAt hProb (hL.trans (hR.trans hRX))
  simpa only [fjCenter_eq] using optimizerBox_root_of_interval_certificate FJStationarity fjRootExpressions
    fjPreconditionerNumerators fjRationalCenter fjRootExpressions_value hDiff hCert

/-- The corresponding zero-weight six-coordinate certificate gives the exact
two-auxiliary root of the unweighted objective. -/
theorem fgkOptimizerBox_exact_root_of_certificate
    (hCert : RootIntervalCertificate (fgkRootExpressions 0) fgkPreconditionerNumerators fgkRationalCenter) :
    ∃! z, z ∈ optimizerBox fgkOptimizerCenter ∧ FGKStationarity 0 z = 0 := by
  have hDiff (z : Fin 6 → ℝ) (hz : z ∈ optimizerBox (fun i => (fgkRationalCenter i : ℝ))) :
      DifferentiableAt ℝ (FGKStationarity 0) z := by
    rw [fgkCenter_eq] at hz
    obtain ⟨hProb, _, hL, hR, hRX, _⟩ := fgkOptimizerBox_open_and_ordered false hz
    exact FGKStationarity_differentiableAt 0 hProb (hL.trans (hR.trans hRX))
  have hExpr (z : Fin 6 → ℝ) (i : Fin 6) :
      ((fgkRootExpressions 0) i).value z = FGKStationarity 0 z i := by
    simpa only [Rat.cast_zero] using fgkRootExpressions_value 0 z i
  simpa only [fgkCenter_eq] using optimizerBox_root_of_interval_certificate (FGKStationarity 0) _
    fgkPreconditionerNumerators fgkRationalCenter hExpr hDiff hCert

/-- The positive-weight certificate gives the exact root at the printed
rational tilt. -/
theorem fgkWeightedOptimizerBox_exact_root_of_certificate
    (hCert : RootIntervalCertificate (fgkRootExpressions weightedLambda)
      fgkWeightedPreconditionerNumerators fgkWeightedRationalCenter) :
    ∃! z, z ∈ optimizerBox fgkWeightedOptimizerCenter ∧ FGKStationarity certifiedBsscLam z = 0 := by
  have hDiff (z : Fin 6 → ℝ) (hz : z ∈ optimizerBox (fun i => (fgkWeightedRationalCenter i : ℝ))) :
      DifferentiableAt ℝ (FGKStationarity certifiedBsscLam) z := by
    rw [fgkWeightedCenter_eq] at hz
    obtain ⟨hProb, _, hL, hR, hRX, _⟩ := fgkOptimizerBox_open_and_ordered true hz
    exact FGKStationarity_differentiableAt certifiedBsscLam hProb (hL.trans (hR.trans hRX))
  have hExpr (z : Fin 6 → ℝ) (i : Fin 6) :
      ((fgkRootExpressions weightedLambda) i).value z = FGKStationarity certifiedBsscLam z i := by
    simpa only [weightedLambda_eq] using fgkRootExpressions_value weightedLambda z i
  simpa only [fgkWeightedCenter_eq] using optimizerBox_root_of_interval_certificate (FGKStationarity certifiedBsscLam) _
    fgkWeightedPreconditionerNumerators fgkWeightedRationalCenter hExpr hDiff hCert

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fjOptimizerBox_exact_root_of_certificate,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkOptimizerBox_exact_root_of_certificate,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.fgkWeightedOptimizerBox_exact_root_of_certificate] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
