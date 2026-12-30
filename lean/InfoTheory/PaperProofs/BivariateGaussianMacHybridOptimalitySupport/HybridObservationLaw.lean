import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.GaussianPosteriorRegression
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.PosteriorRegressionAlgebra

/-! The hybrid Gaussian observations obtained after subtracting the digital terms. -/

noncomputable section

open Matrix
open scoped Matrix ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

/-- The first two independent standard Gaussian coordinates generate the source modes. -/
def hybridModeRows (ρ : ℝ) : Matrix (Fin 2) (Fin 5) ℝ :=
  !![Real.sqrt (a ρ), 0, 0, 0, 0; 0, Real.sqrt (b ρ), 0, 0, 0]

/-- The remaining coordinates are the two quantizer noises and the channel noise. -/
def hybridNoiseRows : Matrix (Fin 3) (Fin 5) ℝ :=
  !![0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

private def halfRoot : ℝ := (Real.sqrt 2)⁻¹

private theorem hybrid_a_pos {ρ : ℝ} (h : 0 < ρ) : 0 < a ρ := by
  unfold a
  positivity

private theorem hybrid_b_pos {ρ : ℝ} (h : ρ < 1) : 0 < b ρ := by
  unfold b
  linarith

/-- Load the three observations (U_1,U_2,Y') from the sum and difference modes. -/
def hybridDesign (q₁ q₂ g₁ g₂ : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![Real.sqrt q₁ * halfRoot, Real.sqrt q₁ * halfRoot;
     Real.sqrt q₂ * halfRoot, -Real.sqrt q₂ * halfRoot;
     (g₁ + g₂) * halfRoot, (g₁ - g₂) * halfRoot]

def hybridObservationRows (ρ q₁ q₂ g₁ g₂ : ℝ) : Matrix (Fin 3) (Fin 5) ℝ :=
  hybridDesign q₁ q₂ g₁ g₂ * hybridModeRows ρ + hybridNoiseRows

private theorem hybrid_mode_gram {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    hybridModeRows ρ * (hybridModeRows ρ)ᵀ = Matrix.diagonal ![a ρ, b ρ] := by
  have ha := Real.mul_self_sqrt (hybrid_a_pos h₀).le
  have hb := Real.mul_self_sqrt (hybrid_b_pos h₁).le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hybridModeRows, Matrix.mul_apply, Fin.sum_univ_succ, ha, hb]

private theorem hybrid_mode_noise_cross (ρ : ℝ) :
    hybridModeRows ρ * hybridNoiseRowsᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hybridModeRows, hybridNoiseRows, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem hybrid_noise_gram : hybridNoiseRows * hybridNoiseRowsᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hybridNoiseRows, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem hybrid_prior_inverse {ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) :
    Matrix.diagonal ![(a ρ)⁻¹, (b ρ)⁻¹] * Matrix.diagonal ![a ρ, b ρ] =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [(hybrid_a_pos h₀).ne', (hybrid_b_pos h₁).ne']

theorem hybrid_observation_precision (ρ q₁ q₂ g₁ g₂ : ℝ)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    Matrix.diagonal ![(a ρ)⁻¹, (b ρ)⁻¹] +
      (hybridDesign q₁ q₂ g₁ g₂)ᵀ * hybridDesign q₁ q₂ g₁ g₂ =
      posteriorPrecision ρ q₁ q₂ g₁ g₂ := by
  have hk : halfRoot ^ 2 = 1 / 2 := by
    rw [halfRoot, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hGram (x y g h : ℝ) :
      (x * halfRoot) ^ 2 + (y * halfRoot) ^ 2 + ((g + h) * halfRoot) ^ 2 =
        (x ^ 2 + y ^ 2 + (g + h) ^ 2) / 2 := by
    simp only [mul_pow, hk]
    ring
  have hCross (x y g h : ℝ) :
      x * halfRoot * (x * halfRoot) + -(y * halfRoot * (y * halfRoot)) +
        (g + h) * halfRoot * ((g - h) * halfRoot) =
      (x ^ 2 - y ^ 2 + g ^ 2 - h ^ 2) / 2 := by
    calc
      _ = (x ^ 2 - y ^ 2 + g ^ 2 - h ^ 2) * halfRoot ^ 2 := by ring
      _ = _ := by rw [hk]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [posteriorPrecision, hybridDesign, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.add_apply, one_div]
  · rw [← pow_two, ← pow_two, ← pow_two, hGram, Real.sq_sqrt hq₁, Real.sq_sqrt hq₂]
    ring
  · rw [hCross, Real.sq_sqrt hq₁, Real.sq_sqrt hq₂]
    ring
  · rw [mul_comm ((g₁ - g₂) * halfRoot) ((g₁ + g₂) * halfRoot),
      hCross, Real.sq_sqrt hq₁, Real.sq_sqrt hq₂]
    ring
  · have hMinus := hGram (Real.sqrt q₁) (Real.sqrt q₂) g₁ (-g₂)
    simp only [← sub_eq_add_neg] at hMinus
    rw [← pow_two, ← pow_two, ← pow_two, hMinus, Real.sq_sqrt hq₁, Real.sq_sqrt hq₂]
    ring

theorem hybrid_observation_residual_gram {ρ p q₁ q₂ g₁ g₂ : ℝ}
    (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) (hh : hybridThreshold ρ ≤ p)
    (h₁q : 0 ≤ q₁) (h₂q : 0 ≤ q₂) (hK₁ : q₁ + g₁^2 = K₀ ρ p)
    (hK₂ : q₂ + g₂^2 = K₀ ρ p) (hg : g₁ * g₂ = γ ρ p) :
    let P := Matrix.diagonal ![a ρ / u ρ p, b ρ / tStar ρ p]
    let O := hybridObservationRows ρ q₁ q₂ g₁ g₂
    let K := P * (hybridDesign q₁ q₂ g₁ g₂)ᵀ
    let R := hybridModeRows ρ - K * O
    R * Oᵀ = 0 ∧ R * Rᵀ = P := by
  intro P O K R
  let Λ := posteriorPrecision ρ q₁ q₂ g₁ g₂
  have hInverse : Λ⁻¹ = P := (posterior_matrix_identities h₀ h₁ hp hh hK₁ hK₂ hg).1
  have hu : 0 < u ρ p := by
    unfold u C
    exact Real.sqrt_pos.mpr
      (div_pos (mul_pos (hybrid_a_pos h₀) (mul_pos (hybrid_a_pos h₀) (by positivity)))
        (hybrid_b_pos h₁))
  have hNonzero : Λ⁻¹ ≠ 0 := by
    intro h
    have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) (hInverse.symm.trans h)
    exact (div_ne_zero (hybrid_a_pos h₀).ne' hu.ne') (by simpa [P] using hEntry)
  have hPosterior : P * Λ = 1 := by
    rcases Λ.nonsing_inv_cancel_or_zero with h | h
    · rw [← hInverse]
      exact h.1
    · exact (hNonzero h).elim
  have hDesign := hybrid_observation_precision ρ q₁ q₂ g₁ g₂ h₁q h₂q
  exact gaussian_regression_gram (hybridModeRows ρ) hybridNoiseRows
    (hybridDesign q₁ q₂ g₁ g₂) (Matrix.diagonal ![a ρ, b ρ])
    (Matrix.diagonal ![(a ρ)⁻¹, (b ρ)⁻¹]) P
    (hybrid_mode_gram h₀ h₁) (hybrid_mode_noise_cross ρ) hybrid_noise_gram
    (hybrid_prior_inverse h₀ h₁) (by rw [hDesign]; exact hPosterior)

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
