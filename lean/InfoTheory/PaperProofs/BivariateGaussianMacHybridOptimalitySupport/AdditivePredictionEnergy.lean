import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConditionalEnergy
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-! Independent centered noise adds its energy to the signal and its prediction residual. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

section
variable {Ω A : Type*} [m₀ : MeasurableSpace Ω] [mA : MeasurableSpace A]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem integral_sq_add_of_indep {L Z : Ω → ℝ} (hL : MemLp L 2 μ)
    (hZ : MemLp Z 2 μ) (hIndep : IndepFun L Z μ) (hZero : ∫ z, Z z ∂μ = 0) :
    (∫ z, (L z + Z z) ^ 2 ∂μ) = (∫ z, L z ^ 2 ∂μ) + ∫ z, Z z ^ 2 ∂μ := by
  have hPair := hIndep.integral_fun_mul_eq_mul_integral
    hL.aestronglyMeasurable hZ.aestronglyMeasurable
  have hCross : (∫ z, L z * Z z ∂μ) = 0 := by rw [hPair, hZero, mul_zero]
  have hInt : Integrable (fun z => L z * Z z) μ :=
    memLp_one_iff_integrable.mp (hL.mul hZ)
  have hSum : Integrable (fun z => L z ^ 2 + Z z ^ 2) μ :=
    hL.integrable_sq.add hZ.integrable_sq
  have hTwice : Integrable (fun z => 2 * (L z * Z z)) μ := hInt.const_mul 2
  calc
    _ = ∫ z, (L z ^ 2 + Z z ^ 2) + 2 * (L z * Z z) ∂μ := by
      congr 1
      funext z
      ring
    _ = _ := by
      rw [integral_add hSum hTwice, integral_add hL.integrable_sq hZ.integrable_sq,
        integral_const_mul, hCross, mul_zero, add_zero]

/-- Conditional noise does not change the predicted part of the power.
The residual power is therefore total output power minus the energy predicted
from the observed variable. -/
theorem integral_additive_predictionEnergy {W : Ω → A} {L Z : Ω → ℝ}
    (hW : Measurable W) (hZm : Measurable Z)
    (hL : MemLp L 2 μ) (hZ : MemLp Z 2 μ)
    (hIndep : IndepFun (fun z => (W z, L z)) Z μ)
    (hZero : ∫ z, Z z ∂μ = 0) :
    let m := mA.comap W
    let Y := L + Z
    (∫ z, Y z ^ 2 ∂μ) = (∫ z, L z ^ 2 ∂μ) + (∫ z, Z z ^ 2 ∂μ) ∧
    (∫ z, (Y z - μ[Y | m] z) ^ 2 ∂μ) =
      (∫ z, Y z ^ 2 ∂μ) - (∫ z, μ[L | m] z ^ 2 ∂μ) := by
  intro m Y
  have hLZ : IndepFun L Z μ := hIndep.comp measurable_snd measurable_id
  refine ⟨integral_sq_add_of_indep (m₀ := m₀) (μ := μ) hL hZ hLZ hZero, ?_⟩
  have hZW : IndepFun Z W μ := hIndep.symm.comp measurable_id measurable_fst
  have hMeasZ : StronglyMeasurable[MeasurableSpace.comap Z inferInstance] Z :=
    (Measurable.of_comap_le le_rfl : Measurable[MeasurableSpace.comap Z inferInstance] Z).stronglyMeasurable
  have hNoisePred : μ[Z | m] =ᵐ[μ] fun _ => 0 := by
    simpa only [hZero] using condExp_indep_eq (μ := μ) hZm.comap_le hW.comap_le hMeasZ hZW
  have hPred : μ[Y | m] =ᵐ[μ] μ[L | m] := by
    filter_upwards [condExp_add (hL.integrable one_le_two) (hZ.integrable one_le_two) m,
      hNoisePred] with z hz hz'
    change μ[L + Z | m] z = _
    rw [hz, Pi.add_apply, hz', add_zero]
  have hPredSq : (fun z => μ[Y | m] z ^ 2) =ᵐ[μ] fun z => μ[L | m] z ^ 2 := by
    filter_upwards [hPred] with z hz
    rw [hz]
  have hEq := integral_predictionEnergy (μ := μ) hW.comap_le (hL.add hZ)
  change (∫ z, Y z ^ 2 ∂μ) =
    (∫ z, (Y z - μ[Y | m] z) ^ 2 ∂μ) + ∫ z, μ[Y | m] z ^ 2 ∂μ at hEq
  rw [integral_congr_ae hPredSq] at hEq
  linarith

end
end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
