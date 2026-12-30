import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianPosteriorRegression

/-! Conditioning a Gaussian pair on a single scalar linear observation. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- The Schur complement of the scalar variance in a three-variable covariance. -/
def scalarObservationSchur (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => G i.castSucc j.castSucc - G i.castSucc 2 * G 2 j.castSucc / G 2 2

theorem scalarObservationSchur_det (G : Matrix (Fin 3) (Fin 3) ℝ) (hVar : G 2 2 ≠ 0) :
    G 2 2 * (scalarObservationSchur G).det = G.det := by
  have h₀ : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have h₁ : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  simp only [scalarObservationSchur, Matrix.det_fin_two, Matrix.det_fin_three, h₀, h₁]
  field_simp [hVar]
  ring

theorem gaussian_scalar_observation_covariance {k : Type*} [Fintype k]
    (rows : Matrix (Fin 3) k ℝ) (hVar : (rows * rowsᵀ) 2 2 ≠ 0) (i j : Fin 2) :
    let μ := stdGaussian (EuclideanSpace ℝ k)
    let U := gaussianReadouts (fun (i : Fin 2) c => rows i.castSucc c)
    let Y := gaussianReadouts (fun (_ : Fin 1) c => rows 2 c)
    let m := MeasurableSpace.comap Y inferInstance
    let R (a : Fin 2) := fun z => U z a - μ[fun z => U z a | m] z
    μ[R i * R j | m] =ᵐ[μ] fun _ => scalarObservationSchur (rows * rowsᵀ) i j := by
  let G := rows * rowsᵀ
  let U : Matrix (Fin 2) k ℝ := fun i c => rows i.castSucc c
  let Y : Matrix (Fin 1) k ℝ := fun _ c => rows 2 c
  let β : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => G i.castSucc 2 / G 2 2
  let R := U - β * Y
  have hCross (i : Fin 2) : (U * Yᵀ) i 0 = G i.castSucc 2 := rfl
  have hNoise : (Y * Yᵀ) 0 0 = G 2 2 := rfl
  have hOrthogonal : R * Yᵀ = 0 := by
    ext i j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [show R = U - β * Y from rfl, Matrix.sub_mul, Matrix.mul_assoc, Matrix.sub_apply, hCross]
    have hProduct : (β * (Y * Yᵀ)) i 0 = β i 0 * (Y * Yᵀ) 0 0 := by
      rw [Matrix.mul_apply, Fin.sum_univ_one]
    rw [hProduct, hNoise]
    change G i.castSucc 2 - (G i.castSucc 2 / G 2 2) * G 2 2 = 0
    rw [div_mul_cancel₀ _ hVar, sub_self]
  have hSchur : R * Rᵀ = scalarObservationSchur G := by
    ext r s
    have hCrossZero : ((R * Yᵀ) * βᵀ) r s = 0 := by rw [hOrthogonal, Matrix.zero_mul]; rfl
    rw [show Rᵀ = Uᵀ - Yᵀ * βᵀ by simp only [R, Matrix.transpose_sub, Matrix.transpose_mul],
      Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.sub_apply, hCrossZero, sub_zero]
    rw [show R = U - β * Y from rfl, Matrix.sub_mul, Matrix.mul_assoc, Matrix.sub_apply]
    have hProduct : (β * (Y * Uᵀ)) r s = β r 0 * (Y * Uᵀ) 0 s := by
      rw [Matrix.mul_apply, Fin.sum_univ_one]
    rw [hProduct]
    change G r.castSucc s.castSucc - G r.castSucc 2 / G 2 2 * G 2 s.castSucc = _
    rw [div_mul_eq_mul_div]
    rfl
  have h := gaussian_posterior_covariance U Y β hOrthogonal i j
  simpa only [R, G, hSchur] using h

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
