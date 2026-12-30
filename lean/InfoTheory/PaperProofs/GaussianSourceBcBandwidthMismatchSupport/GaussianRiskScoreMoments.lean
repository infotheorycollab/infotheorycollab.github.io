import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalLikelihoodDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPolynomialMoments

/-! Polynomial bounds for the Gaussian score under the finite-dimensional prior. -/

noncomputable section

open MeasureTheory Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn sqn_nonneg)

/-- A quadratic exponential prior moment supplies the polynomial moments
used when bounding the squared posterior score. -/
theorem diagonalGaussian_prior_sqn_pow_integrable {d : ℕ} {μ : Measure (Fin d → ℝ)}
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (m : ℕ) : Integrable (fun u => sqn u ^ m) μ := by
  simpa only [zero_mul, exp_zero, mul_one] using
    integrable_sqn_pow_mul_exp hExp ha m

/-- Every squared product of two coordinates is bounded by the square of the
total input energy. -/
theorem diagonalGaussian_prior_coordinate_prod_sq_integrable {d : ℕ} {μ : Measure (Fin d → ℝ)}
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (i j : Fin d) : Integrable (fun u => (u i * u j) ^ 2) μ := by
  refine (diagonalGaussian_prior_sqn_pow_integrable ha hExp 2).mono'
    (((measurable_pi_apply i).mul (measurable_pi_apply j)).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun u => ?_)
  have hCoord (l : Fin d) : u l ^ 2 ≤ sqn u :=
    Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ l)
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, pow_two (sqn u)]
  exact mul_le_mul (hCoord i) (hCoord j) (sq_nonneg _) (sqn_nonneg _)

/-- The squared score grows at most quadratically in the squared norm of the
input. The bound holds for every fixed observation and positive chosen gain. -/
theorem diagonalGaussianScore_sq_le_sqn {d : ℕ} {γ : Fin d → ℝ} {i : Fin d}
    (hi : 0 < γ i) (y u : Fin d → ℝ) :
    (diagonalGaussianScore γ y u i) ^ 2 ≤
      (y i ^ 2 / (2 * γ i)) * sqn u + sqn u ^ 2 / 2 := by
  have hCoord : u i ^ 2 ≤ sqn u :=
    Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  have hResidual : (y i - sqrt (γ i) * u i) ^ 2 ≤
      2 * y i ^ 2 + 2 * (γ i * u i ^ 2) := by
    have h := sq_nonneg (y i + sqrt (γ i) * u i)
    have hPower : (sqrt (γ i) * u i) ^ 2 = γ i * u i ^ 2 := by
      rw [mul_pow, sq_sqrt hi.le]
    linarith only [show (y i - sqrt (γ i) * u i) ^ 2 ≤
      2 * y i ^ 2 + 2 * (sqrt (γ i) * u i) ^ 2 by nlinarith only [h], hPower]
  have hDen : (2 * sqrt (γ i)) ^ 2 = 4 * γ i := by
    rw [mul_pow, sq_sqrt hi.le]
    norm_num
  have hSquare : u i ^ 2 * u i ^ 2 ≤ sqn u ^ 2 := by
    rw [pow_two (sqn u)]
    exact mul_le_mul hCoord hCoord (sq_nonneg _) (sqn_nonneg _)
  have hCoef : 0 ≤ y i ^ 2 / (2 * γ i) := by positivity
  calc
    _ = (u i ^ 2 * (y i - sqrt (γ i) * u i) ^ 2) / (4 * γ i) := by
      unfold diagonalGaussianScore diagonalGaussianDrift
      rw [div_pow, mul_pow, hDen]
      ring
    _ ≤ (u i ^ 2 * (2 * y i ^ 2 + 2 * (γ i * u i ^ 2))) / (4 * γ i) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hResidual (sq_nonneg _)) (by positivity)
    _ = (y i ^ 2 / (2 * γ i)) * u i ^ 2 + (u i ^ 2 * u i ^ 2) / 2 := by
      field_simp [hi.ne']
      <;> ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hCoord hCoef)
      (div_le_div_of_nonneg_right hSquare (by norm_num))

/-- The score and its product with any input coordinate have finite second
moments under a quadratically exponential prior, at every fixed observation. -/
theorem diagonalGaussianScore_coordinate_sq_integrable {d : ℕ} {μ : Measure (Fin d → ℝ)}
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    {γ : Fin d → ℝ} {i : Fin d} (hi : 0 < γ i) (j : Fin d) (y : Fin d → ℝ) :
    Integrable (fun u => (diagonalGaussianScore γ y u i) ^ 2) μ ∧
      Integrable (fun u => (u j * diagonalGaussianScore γ y u i) ^ 2) μ := by
  let C := y i ^ 2 / (2 * γ i)
  have hCoef : 0 ≤ C := by dsimp [C]; positivity
  have hScoreM : Measurable (fun u => diagonalGaussianScore γ y u i) := by
    unfold diagonalGaussianScore diagonalGaussianDrift
    exact ((measurable_const.sub ((measurable_pi_apply i).const_mul _)).mul
      (measurable_pi_apply i)).div_const _
  have hPow (m : ℕ) := diagonalGaussian_prior_sqn_pow_integrable ha hExp m
  have hBound (u : Fin d → ℝ) := diagonalGaussianScore_sq_le_sqn hi y u
  have hFirst : Integrable (fun u => sqn u) μ := by simpa only [pow_one] using hPow 1
  constructor
  · refine ((hFirst.const_mul C).add ((hPow 2).div_const 2)).mono'
      (hScoreM.pow_const 2).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hBound u
  · refine (((hPow 2).const_mul C).add ((hPow 3).div_const 2)).mono'
      (((measurable_pi_apply j).mul hScoreM).pow_const 2).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have hCoord : u j ^ 2 ≤ sqn u :=
      Finset.single_le_sum (fun p _ => sq_nonneg (u p)) (Finset.mem_univ j)
    refine (mul_le_mul hCoord (hBound u) (sq_nonneg _) (sqn_nonneg _)).trans_eq ?_
    simp only [Pi.add_apply, C]
    ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
