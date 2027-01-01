import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalScoreEnvelope
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPolynomialMoments

/-! Common decay bounds for the Gaussian evidence and its gain derivative. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_pos pk sqn sqn_nonneg)

/-- The evidence and its SNR derivative have common Gaussian decay over an
upper-bounded gain box with the differentiated gain bounded away from zero. -/
theorem gaussianDiagonalEvidence_score_le_exp_envelope {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] {a L δ ε : ℝ}
    (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hRate : ε / (4 * (1 - ε)) * L < a) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : Fin d → ℝ, (∀ j, γ j ≤ L) → δ ≤ γ i →
      ∀ y, gaussianObservationEvidence μ (diagonalGaussianDrift γ) 1 y ≤ C * exp (-(ε / 4) * sqn y) ∧
        |∫ u, diagonalGaussianScore γ y u i * gd 1 (y - diagonalGaussianDrift γ u) ∂μ| ≤
          C * exp (-(ε / 4) * sqn y) := by
  let θ := ε / (4 * (1 - ε))
  let R (u : Fin d → ℝ) := (4 + sqn u / δ) * exp ((θ * L) * sqn u)
  let C := exp (pk d 1) * ∫ u, R u ∂μ
  have hR₀ (u : Fin d → ℝ) : 0 ≤ R u :=
    mul_nonneg (add_nonneg (by norm_num) (div_nonneg (sqn_nonneg _) hδ.le)) (exp_pos _).le
  have hR : Integrable R μ := by
    have hG₀ : Integrable (fun u => exp ((θ * L) * sqn u)) μ := by
      simpa only [pow_zero, one_mul] using integrable_sqn_pow_mul_exp hExp hRate 0
    have hG₁ : Integrable (fun u => sqn u * exp ((θ * L) * sqn u)) μ := by
      simpa only [pow_one] using integrable_sqn_pow_mul_exp hExp hRate 1
    unfold R
    simp_rw [add_mul, div_mul_eq_mul_div]
    exact (hG₀.const_mul _).add (hG₁.div_const _)
  refine ⟨C, mul_nonneg (exp_pos _).le (integral_nonneg hR₀), ?_⟩
  intro γ hγ hγi y
  let D := diagonalGaussianDrift γ
  let G (u : Fin d → ℝ) := gd 1 (y - D u)
  let V := exp (pk d 1) * exp (-(ε / 4) * sqn y)
  let score (u : Fin d → ℝ) := diagonalGaussianScore γ y u i
  have hθ : 0 ≤ θ := div_nonneg hε.le (mul_nonneg (by norm_num) (sub_nonneg.mpr hε₁.le))
  have hG₀ (u : Fin d → ℝ) : 0 ≤ G u := (gd_pos zero_lt_one _).le
  have hGD (u : Fin d → ℝ) : G u ≤ (4 * V) * exp ((θ * L) * sqn u) := by
    have hLow : G u ≤ (1 + (y i - D u i) ^ 2) * G u := by
      conv_lhs => rw [← one_mul (G u)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (hG₀ u)
    have hExpLe := exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (diagonalGaussianDrift_sq_le hL hγ u) hθ)
    have hV₀ : 0 ≤ 4 * V := by
      dsimp only [V]
      positivity
    exact hLow.trans ((gaussianLikelihood_residualSq_le_exp_envelope hε.le hε₁ y (D u) i).trans (by
      simpa only [V, θ, D, mul_assoc] using (mul_le_mul_of_nonneg_left hExpLe hV₀)))
  have hScoreSq (u : Fin d → ℝ) : score u ^ 2 * G u ≤
      (sqn u / δ) * V * exp ((θ * L) * sqn u) := by
    simpa only [score, G, D, V, θ, mul_assoc] using
      diagonalGaussianScore_sq_mul_likelihood_le hL hγ i hδ hγi hε.le hε₁ y u
  have hCombined (u : Fin d → ℝ) : (1 + score u ^ 2) * G u ≤ V * R u := by
    rw [add_mul, one_mul]
    exact (add_le_add (hGD u) (hScoreSq u)).trans_eq (by dsimp only [R]; ring)
  have hOne (u : Fin d → ℝ) : G u ≤ V * R u := by
    calc
      G u ≤ (1 + score u ^ 2) * G u := by
        conv_lhs => rw [← one_mul (G u)]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (hG₀ u)
      _ ≤ _ := hCombined u
  have hScore (u : Fin d → ℝ) : |score u * G u| ≤ V * R u := by
    rw [abs_mul, abs_of_nonneg (hG₀ u)]
    refine (mul_le_mul_of_nonneg_right ?_ (hG₀ u)).trans (hCombined u)
    nlinarith only [sq_nonneg (|score u| - 1 / 2), sq_abs (score u)]
  have hBound (F : (Fin d → ℝ) → ℝ) (hF₀ : ∀ u, 0 ≤ F u) (hF : ∀ u, F u ≤ V * R u) :
      (∫ u, F u ∂μ) ≤ C * exp (-(ε / 4) * sqn y) := by
    calc
      _ ≤ ∫ u, V * R u ∂μ := integral_mono_of_nonneg (ae_of_all _ hF₀) (hR.const_mul V) (ae_of_all _ hF)
      _ = _ := by rw [integral_const_mul]; dsimp only [C, V]; ring
  exact ⟨hBound G hG₀ hOne, abs_integral_le_integral_abs.trans (hBound _ (fun _ => abs_nonneg _) hScore)⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
