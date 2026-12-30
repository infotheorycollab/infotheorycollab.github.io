import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ScalarGaussianReadouts
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ScalarRegressionInformation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! An orthogonal Gaussian readout residual gives an exact regression law. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

theorem gaussian_readout_scalar_law {i k : Type*} [Fintype i] [Fintype k]
    (rows : Matrix i k ℝ) (j : i) :
    (stdGaussian (EuclideanSpace ℝ k)).map (fun z => gaussianReadouts rows z j) =
      gaussianReal 0 ((rows * rowsᵀ) j j).toNNReal := by
  rw [((gaussianReadouts_gaussian rows).eval j).map_eq_gaussianReal,
    gaussianReadouts_mean, ← covariance_self
      ((gaussianReadouts_gaussian rows).eval j).aemeasurable, gaussianReadouts_covariance]

/-- Use an explicitly orthogonal regression matrix to obtain independence
between the observation and the scalar residual. -/
def gaussian_readout_regression {i k : Type*} [Fintype i] [Fintype k]
    (predictors : Matrix i k ℝ) (target : Matrix (Fin 1) k ℝ) (β : Matrix (Fin 1) i ℝ)
    (hOrth : (target - β * predictors) * predictorsᵀ = 0)
    (hVar : 0 < ((target - β * predictors) * (target - β * predictors)ᵀ) 0 0) :
    GaussianScalarRegression (stdGaussian (EuclideanSpace ℝ k))
      (gaussianReadouts predictors) (fun z => gaussianReadouts target z 0) where
  mean := fun w => (β *ᵥ w) 0
  noise := fun z => gaussianReadouts (target - β * predictors) z 0
  variance := ((target - β * predictors) * (target - β * predictors)ᵀ) 0 0
  variance_pos := hVar
  measurable_mean := Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)
  measurable_noise := (measurable_pi_apply 0).comp
    (gaussianReadouts (target - β * predictors)).continuous.measurable
  independent_noise := (gaussianReadouts_independent _ _ hOrth).symm.comp measurable_id
    (measurable_pi_apply 0)
  noise_law := gaussian_readout_scalar_law _ 0
  mean_memLp := by
    have h := ((gaussianReadouts_gaussian (β * predictors)).eval 0).memLp_two
    convert h using 1
    funext z
    change (β *ᵥ gaussianReadouts predictors z) 0 = gaussianReadouts (β * predictors) z 0
    simp only [gaussianReadouts_eq_mulVec, mulVec_mulVec]
  observation := by
    funext z
    simp only [Function.comp_apply, Pi.add_apply, gaussianReadouts_eq_mulVec, sub_mulVec,
      ← mulVec_mulVec, Pi.sub_apply]
    abel

/-- The scalar Schur complement is the variance of the independent residual. -/
theorem gaussian_readout_regression_of_gram {i k : Type*} [Fintype i] [DecidableEq i] [Fintype k]
    (predictors : Matrix i k ℝ) (target : Matrix (Fin 1) k ℝ)
    (hDet : (predictors * predictorsᵀ).det ≠ 0)
    (hVar : 0 < (target * targetᵀ -
      target * predictorsᵀ * (predictors * predictorsᵀ)⁻¹ * (predictors * targetᵀ)) 0 0) :
    ∃ r : GaussianScalarRegression (stdGaussian (EuclideanSpace ℝ k))
        (gaussianReadouts predictors) (fun z => gaussianReadouts target z 0),
      r.variance = (target * targetᵀ -
        target * predictorsᵀ * (predictors * predictorsᵀ)⁻¹ * (predictors * targetᵀ)) 0 0 := by
  let β := target * predictorsᵀ * (predictors * predictorsᵀ)⁻¹
  let R := target - β * predictors
  have hUnit := isUnit_iff_ne_zero.mpr hDet
  have hOrth : R * predictorsᵀ = 0 := by
    rw [show R = target - β * predictors from rfl, Matrix.sub_mul, Matrix.mul_assoc]
    rw [show β * (predictors * predictorsᵀ) = target * predictorsᵀ from
      Matrix.nonsing_inv_mul_cancel_right (predictors * predictorsᵀ) (target * predictorsᵀ) hUnit]
    exact sub_self _
  have hCov : R * Rᵀ = target * targetᵀ - β * (predictors * targetᵀ) := by
    rw [show Rᵀ = targetᵀ - predictorsᵀ * βᵀ by
      simp only [R, Matrix.transpose_sub, Matrix.transpose_mul]]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hOrth, Matrix.zero_mul, sub_zero]
    rw [show R = target - β * predictors from rfl, Matrix.sub_mul, Matrix.mul_assoc]
  have hPositive : 0 < (R * Rᵀ) 0 0 := by rwa [hCov]
  exact ⟨gaussian_readout_regression predictors target β hOrth hPositive,
    congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) hCov⟩

/-- Divide the joint Gram determinant by the predictor Gram determinant
to obtain the exact positive residual variance. -/
theorem gaussian_readout_regression_of_joint_det {i k : Type*} [Fintype i] [DecidableEq i] [Fintype k]
    (P : Matrix i k ℝ) (T : Matrix (Fin 1) k ℝ)
    (hPred : 0 < (P * Pᵀ).det)
    (hJoint : 0 < (Matrix.fromBlocks (T * Tᵀ) (T * Pᵀ) (P * Tᵀ) (P * Pᵀ)).det) :
    ∃ r : GaussianScalarRegression (stdGaussian (EuclideanSpace ℝ k))
        (gaussianReadouts P) (fun z => gaussianReadouts T z 0),
      r.variance = (Matrix.fromBlocks (T * Tᵀ) (T * Pᵀ) (P * Tᵀ) (P * Pᵀ)).det /
        (P * Pᵀ).det := by
  letI := Matrix.invertibleOfIsUnitDet (P * Pᵀ) (isUnit_iff_ne_zero.mpr hPred.ne')
  have hDet := Matrix.det_fromBlocks₂₂ (T * Tᵀ) (T * Pᵀ) (P * Tᵀ) (P * Pᵀ)
  rw [Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one] at hDet
  have hVar : (T * Tᵀ - T * Pᵀ * (P * Pᵀ)⁻¹ * (P * Tᵀ)) 0 0 =
      (Matrix.fromBlocks (T * Tᵀ) (T * Pᵀ) (P * Tᵀ) (P * Pᵀ)).det / (P * Pᵀ).det := by
    apply (eq_div_iff hPred.ne').mpr
    rw [mul_comm]
    exact hDet.symm
  obtain ⟨r, hr⟩ := gaussian_readout_regression_of_gram P T hPred.ne'
    (hVar.symm ▸ div_pos hJoint hPred)
  exact ⟨r, hr.trans hVar⟩

/-- A row selection gives a regression from the Gram determinant of all
rows and the Gram determinant of the predictor rows. -/
theorem gaussian_readout_regression_partition {i j k : Type*}
    [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j] [Fintype k]
    (rows : Matrix i k ℝ) (e : Fin 1 ⊕ j ≃ i) (hJoint : 0 < (rows * rowsᵀ).det)
    (hPred : 0 < ((rows * rowsᵀ).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det) :
    let P : Matrix j k ℝ := fun r c => rows (e (Sum.inr r)) c
    let T : Matrix (Fin 1) k ℝ := fun r c => rows (e (Sum.inl r)) c
    ∃ r : GaussianScalarRegression (stdGaussian (EuclideanSpace ℝ k))
        (gaussianReadouts P) (fun z => gaussianReadouts T z 0),
      r.variance = (rows * rowsᵀ).det / ((rows * rowsᵀ).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det := by
  intro P T
  let G := rows * rowsᵀ
  have hBlocks : Matrix.fromBlocks (T * Tᵀ) (T * Pᵀ) (P * Tᵀ) (P * Pᵀ) =
      G.submatrix e e := by
    ext r c
    cases r <;> cases c <;> rfl
  have hDet : (Matrix.fromBlocks (T * Tᵀ) (T * Pᵀ) (P * Tᵀ) (P * Pᵀ)).det = G.det := by
    rw [hBlocks, Matrix.det_submatrix_equiv_self]
  exact hDet ▸ gaussian_readout_regression_of_joint_det P T hPred (hDet.symm ▸ hJoint)

theorem gaussian_readout_regression_on_one {k : Type*} [Fintype k]
    (rows : Matrix (Fin 2) k ℝ) (hPred : 0 < (rows * rowsᵀ) 1 1)
    (hJoint : 0 < (rows * rowsᵀ).det) :
    ∃ r : GaussianScalarRegression (stdGaussian (EuclideanSpace ℝ k))
        (fun z => gaussianReadouts rows z 1) (fun z => gaussianReadouts rows z 0),
      r.variance = (rows * rowsᵀ).det / (rows * rowsᵀ) 1 1 := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  let G := rows * rowsᵀ
  have hDet : (G.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det = G 1 1 := by
    rw [Matrix.det_fin_one]
    rfl
  obtain ⟨r, hr⟩ := gaussian_readout_regression_partition rows e hJoint (hDet.symm ▸ hPred)
  let e₁ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  exact ⟨r.reindex e₁, hr.trans (congrArg (fun a => G.det / a) hDet)⟩

theorem gaussian_readout_regression_on_two {k : Type*} [Fintype k]
    (rows : Matrix (Fin 3) k ℝ)
    (hPred : 0 < (rows * rowsᵀ) 1 1 * (rows * rowsᵀ) 2 2 -
      (rows * rowsᵀ) 1 2 * (rows * rowsᵀ) 2 1) (hJoint : 0 < (rows * rowsᵀ).det) :
    ∃ r : GaussianScalarRegression (stdGaussian (EuclideanSpace ℝ k))
        (fun z => (gaussianReadouts rows z 1, gaussianReadouts rows z 2))
        (fun z => gaussianReadouts rows z 0),
      r.variance = (rows * rowsᵀ).det /
        ((rows * rowsᵀ) 1 1 * (rows * rowsᵀ) 2 2 - (rows * rowsᵀ) 1 2 * (rows * rowsᵀ) 2 1) := by
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv
  let G := rows * rowsᵀ
  have hDet : (G.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).det =
      G 1 1 * G 2 2 - G 1 2 * G 2 1 := by
    rw [Matrix.det_fin_two]
    rfl
  obtain ⟨r, hr⟩ := gaussian_readout_regression_partition rows e hJoint (hDet.symm ▸ hPred)
  let e₂ : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.piFinTwo (fun _ => ℝ)
  exact ⟨r.reindex e₂, hr.trans (congrArg (fun a => G.det / a) hDet)⟩

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
