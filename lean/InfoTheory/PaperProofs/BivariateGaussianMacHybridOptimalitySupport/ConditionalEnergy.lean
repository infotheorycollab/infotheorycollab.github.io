import Mathlib.Probability.CondVar

/-! Quadratic loss and conditional means on the underlying probability space. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

section
variable {Ω : Type*} {m₀ m : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
  [IsProbabilityMeasure μ]

/-- A square-integrable, observable factor pairs to zero with a prediction residual. -/
theorem integral_predictionResidual_mul {X G : Ω → ℝ} (hm : m ≤ m₀)
    (hX : MemLp X 2 μ) (hG : MemLp G 2 μ) (hObs : StronglyMeasurable[m] G) :
    ∫ ω, (X ω - μ[X | m] ω) * G ω ∂μ = 0 := by
  have hMean := hX.condExp (m := m) one_le_two
  have hProd : Integrable (X * G) μ := memLp_one_iff_integrable.mp (hX.mul hG)
  have hProdMean : Integrable (μ[X | m] * G) μ :=
    memLp_one_iff_integrable.mp (hMean.mul hG)
  have hPull := condExp_mul_of_stronglyMeasurable_right hObs hProd (hX.integrable one_le_two)
  have hEq : ∫ ω, (X * G) ω ∂μ = ∫ ω, (μ[X | m] * G) ω ∂μ :=
    (integral_condExp (μ := μ) (f := X * G) hm).symm.trans (integral_congr_ae hPull)
  change ∫ ω, ((X - μ[X | m]) * G) ω ∂μ = 0
  rw [sub_mul, integral_sub' hProd hProdMean, hEq, sub_self]

/-- The exact decomposition of mean squared loss for an observable reconstruction. -/
theorem integral_predictionError_sq {X G : Ω → ℝ} (hm : m ≤ m₀)
    (hX : MemLp X 2 μ) (hG : MemLp G 2 μ) (hObs : StronglyMeasurable[m] G) :
    (∫ ω, (X ω - G ω) ^ 2 ∂μ) =
      (∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ) +
        ∫ ω, (μ[X | m] ω - G ω) ^ 2 ∂μ := by
  let R : Ω → ℝ := X - μ[X | m]
  let V : Ω → ℝ := μ[X | m] - G
  have hMean := hX.condExp (m := m) one_le_two
  have hR : MemLp R 2 μ := hX.sub hMean
  have hV : MemLp V 2 μ := hMean.sub hG
  have hObsV : StronglyMeasurable[m] V := stronglyMeasurable_condExp.sub hObs
  have hRV : Integrable (R * V) μ := memLp_one_iff_integrable.mp (hR.mul hV)
  have hOrth : ∫ ω, R ω * V ω ∂μ = 0 :=
    integral_predictionResidual_mul hm hX hV hObsV
  calc
    (∫ ω, (X ω - G ω) ^ 2 ∂μ) =
        ∫ ω, (R ω ^ 2 + V ω ^ 2) + 2 * (R ω * V ω) ∂μ := by
      congr 1
      funext ω
      dsimp [R, V]
      ring
    _ = _ := by
      have hSum : Integrable (fun ω => R ω ^ 2 + V ω ^ 2) μ :=
        hR.integrable_sq.add hV.integrable_sq
      have hTwice : Integrable (fun ω => 2 * (R ω * V ω)) μ := hRV.const_mul 2
      rw [integral_add hSum hTwice, integral_add hR.integrable_sq hV.integrable_sq,
        integral_const_mul, hOrth, mul_zero, add_zero]
      rfl

/-- In particular, the conditional mean minimizes the expected squared error. -/
theorem integral_predictionResidual_sq_le {X G : Ω → ℝ} (hm : m ≤ m₀)
    (hX : MemLp X 2 μ) (hG : MemLp G 2 μ) (hObs : StronglyMeasurable[m] G) :
    (∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ) ≤ ∫ ω, (X ω - G ω) ^ 2 ∂μ := by
  rw [integral_predictionError_sq hm hX hG hObs]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

/-- Total energy is the sum of conditional-mean and residual energies. -/
theorem integral_predictionEnergy {X : Ω → ℝ} (hm : m ≤ m₀) (hX : MemLp X 2 μ) :
    (∫ ω, X ω ^ 2 ∂μ) =
      (∫ ω, (X ω - μ[X | m] ω) ^ 2 ∂μ) + ∫ ω, μ[X | m] ω ^ 2 ∂μ := by
  simpa using (integral_predictionError_sq hm hX
    (memLp_const (0 : ℝ)) stronglyMeasurable_const)

end
end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
