import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.PosteriorAlgebra

/-! Matrix regression identities for independent standard observation noise. -/

noncomputable section

open Matrix
open scoped Matrix

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- The posterior residual loading is orthogonal to the observations and has
Gram matrix equal to the inverse posterior precision. -/
theorem gaussian_regression_gram {i j k : Type*}
    [Fintype i] [Fintype j] [Fintype k] [DecidableEq i] [DecidableEq j]
    (prior : Matrix i k ℝ) (noise : Matrix j k ℝ) (design : Matrix j i ℝ)
    (cov precision posterior : Matrix i i ℝ)
    (hPrior : prior * priorᵀ = cov) (hOrthogonal : prior * noiseᵀ = 0)
    (hNoise : noise * noiseᵀ = 1) (hInverse : precision * cov = 1)
    (hPosterior : posterior * (precision + designᵀ * design) = 1) :
    let obs := design * prior + noise
    let residual := prior - (posterior * designᵀ) * obs
    residual * obsᵀ = 0 ∧ residual * residualᵀ = posterior := by
  intro obs residual
  have hOrthogonal' : noise * priorᵀ = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hOrthogonal
  have hPriorObs : prior * obsᵀ = cov * designᵀ := by
    simp [obs, Matrix.transpose_mul, Matrix.mul_add, ← Matrix.mul_assoc, hPrior, hOrthogonal]
  have hObsPrior : obs * priorᵀ = design * cov := by
    simp [obs, Matrix.add_mul, Matrix.mul_assoc, hPrior, hOrthogonal']
  have hObs : obs * obsᵀ = (design * cov) * designᵀ + 1 := by
    calc
      _ = (obs * priorᵀ) * designᵀ + obs * noiseᵀ := by
        conv_lhs => rw [show obsᵀ = priorᵀ * designᵀ + noiseᵀ by
          simp [obs, Matrix.transpose_mul]]
        rw [Matrix.mul_add, Matrix.mul_assoc]
      _ = _ := by
        rw [hObsPrior]
        simp [obs, Matrix.add_mul, Matrix.mul_assoc, hNoise, hOrthogonal]
  have hCov : cov = posterior + (posterior * designᵀ) * (design * cov) := by
    have h := congrArg (fun t : Matrix i i ℝ => t * cov) hPosterior
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hInverse] using h.symm
  have hResidualObs : residual * obsᵀ = 0 := by
    change (prior - (posterior * designᵀ) * obs) * obsᵀ = 0
    rw [Matrix.sub_mul, Matrix.mul_assoc (posterior * designᵀ), hPriorObs, hObs,
      Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc (posterior * designᵀ),
      ← Matrix.add_mul]
    rw [add_comm ((posterior * designᵀ) * (design * cov)) posterior, ← hCov, sub_self]
  refine ⟨hResidualObs, ?_⟩
  calc
    _ = residual * priorᵀ := by
      conv_lhs => rw [show residualᵀ = priorᵀ - obsᵀ * (posterior * designᵀ)ᵀ by
        simp [residual, Matrix.transpose_mul]]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hResidualObs, Matrix.zero_mul, sub_zero]
    _ = cov - (posterior * designᵀ) * (design * cov) := by
      change (prior - (posterior * designᵀ) * obs) * priorᵀ = _
      rw [Matrix.sub_mul, Matrix.mul_assoc (posterior * designᵀ), hObsPrior, hPrior]
    _ = posterior := sub_eq_iff_eq_add.mpr hCov

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
