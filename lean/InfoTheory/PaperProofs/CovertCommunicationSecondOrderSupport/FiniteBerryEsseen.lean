import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceCDF
import InfoTheory.External.ProbabilityApproximation.FiniteProduct

/-! The checked finite-product Berry–Esseen bound supplies the manuscript's
strict-CDF premise with universal constant 30. -/

open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

open InfoTheory.Problems.CovertCommunicationSecondOrder

universe u

private theorem strict_gaussian_cdf (t : ℝ) :
    stdNormalCDF t = (gaussianReal 0 1).real (Iio t) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ (by norm_num)]
  have hf : gaussianPdf1D 1 = gaussianPDFReal 0 1 :=
    funext (gaussianPdf1D_eq_gaussianPDFReal (by norm_num))
  change (∫ x, (Iic t).indicator (gaussianPdf1D 1) x) = _
  rw [integral_indicator measurableSet_Iic, hf, ENNReal.toReal_ofReal]
  · exact setIntegral_congr_set Iio_ae_eq_Iic.symm
  · exact integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x

/-- The exact Petrov premise of the manuscript follows from the verified
finite product theorem, including the strict inequality at each threshold. -/
theorem petrov_berryEsseen_finite : PetrovBerryEsseenFiniteIID.{u} := by
  refine ⟨30, by norm_num, ?_⟩
  intro Z _ P f hf n hn hv t
  have h := InfoTheory.External.ProbabilityApproximation.finite_product_left_cdf_bound
    P f hf n hn hv t
  simpa only [finiteMean, scoreCDFLeft, strict_gaussian_cdf] using h

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``petrov_berryEsseen_finite
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "petrov_berryEsseen_finite depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
