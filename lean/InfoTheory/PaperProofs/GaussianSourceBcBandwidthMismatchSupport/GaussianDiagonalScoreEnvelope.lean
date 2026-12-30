import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalLikelihoodDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianScoreEnvelope

/-! The likelihood-weighted square of the SNR score has an integrable Gaussian envelope. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_pos pk sqn sqn_nonneg)

/-- An upper bound on all diagonal SNR coordinates controls the squared drift.
Negative coordinates make the corresponding square root vanish. -/
theorem diagonalGaussianDrift_sq_le {d : ℕ} {γ : Fin d → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hγ : ∀ i, γ i ≤ L) (u : Fin d → ℝ) :
    sqn (diagonalGaussianDrift γ u) ≤ L * sqn u := by
  unfold sqn
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change (Real.sqrt (γ i) * u i) ^ 2 ≤ L * u i ^ 2
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases hi : 0 ≤ γ i
  · rw [Real.sq_sqrt hi]
    exact hγ i
  · simpa only [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hi), zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hL

/-- A positive lower bound on the differentiated SNR and an upper bound on
all SNRs give one estimate for the squared score times the unit likelihood. -/
theorem diagonalGaussianScore_sq_mul_likelihood_le {d : ℕ} {γ : Fin d → ℝ} {L δ ε : ℝ}
    (hL : 0 ≤ L) (hγ : ∀ i, γ i ≤ L) (i : Fin d) (hδ : 0 < δ) (hγi : δ ≤ γ i)
    (hε : 0 ≤ ε) (hε₁ : ε < 1) (y u : Fin d → ℝ) :
    (diagonalGaussianScore γ y u i) ^ 2 * gd 1 (y - diagonalGaussianDrift γ u) ≤
      (sqn u / δ) * Real.exp (pk d 1) * Real.exp (-(ε / 4) * sqn y) *
        Real.exp ((ε / (4 * (1 - ε))) * (L * sqn u)) := by
  let z := diagonalGaussianDrift γ u
  let C := Real.exp (pk d 1)
  let A := Real.exp (-(ε / 4) * sqn y)
  let a := ε / (4 * (1 - ε))
  have ha : 0 ≤ a := div_nonneg hε (mul_nonneg (by norm_num) (sub_nonneg.mpr hε₁.le))
  have hi : 0 < γ i := hδ.trans_le hγi
  have hDen : (2 * Real.sqrt (γ i)) ^ 2 = 4 * γ i := by
    rw [mul_pow, Real.sq_sqrt hi.le]
    norm_num
  have hBound : u i ^ 2 / (4 * γ i) ≤ sqn u / (4 * δ) := by
    have hCoord : u i ^ 2 ≤ sqn u :=
      Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
    exact (div_le_div_of_nonneg_right hCoord (by positivity)).trans
      (div_le_div_of_nonneg_left (sqn_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hγi (by norm_num)))
  have hEnv := gaussianLikelihood_residualSq_le_exp_envelope hε hε₁ y z i
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (diagonalGaussianDrift_sq_le hL hγ u) ha)
  calc
    _ = (u i ^ 2 / (4 * γ i)) * ((y i - z i) ^ 2 * gd 1 (y - z)) := by
      unfold diagonalGaussianScore
      rw [div_pow, mul_pow, hDen]
      unfold z
      ring
    _ ≤ (sqn u / (4 * δ)) * ((1 + (y i - z i) ^ 2) * gd 1 (y - z)) := by
      apply mul_le_mul hBound
      · exact mul_le_mul_of_nonneg_right (by linarith) (gd_pos zero_lt_one _).le
      · exact mul_nonneg (sq_nonneg _) (gd_pos zero_lt_one _).le
      · exact div_nonneg (sqn_nonneg _) (by positivity)
    _ ≤ (sqn u / (4 * δ)) * (4 * C * A * Real.exp (a * sqn z)) :=
      mul_le_mul_of_nonneg_left hEnv (div_nonneg (sqn_nonneg _) (by positivity))
    _ ≤ (sqn u / (4 * δ)) * (4 * C * A * Real.exp (a * (L * sqn u))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by positivity))
        (div_nonneg (sqn_nonneg _) (by positivity))
    _ = _ := by dsimp only [C, A, a]; field_simp [hδ.ne'] <;> ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
