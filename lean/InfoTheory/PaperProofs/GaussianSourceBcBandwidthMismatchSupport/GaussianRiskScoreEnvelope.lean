import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalScoreEnvelope
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorScoreDomination
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRiskScoreMoments
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorRiskDerivative

/-! A uniform Gaussian envelope for the diagonal-coordinate MMSE derivative integrand. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_pos pk sqn sqn_nonneg)

/-- Derivative integrand for the expected squared posterior mean of coordinate j. -/
def diagonalGaussianWeightedMeanSquare_score {d : ℕ} (μ : Measure (Fin d → ℝ))
    (γ y : Fin d → ℝ) (i j : Fin d) : ℝ :=
  let D := diagonalGaussianDrift γ
  let p := gaussianObservationEvidence μ D 1 y
  let q := gaussianObservationPosterior μ D 1 y
  let m := ∫ u, u j ∂q
  let g (u : Fin d → ℝ) := diagonalGaussianScore γ y u i
  p * (2 * m * (∫ u, u j * g u ∂q) - m ^ 2 * ∫ u, g u ∂q)

/-- A compact positive interval for the differentiated gain and an upper
bound on all gains give a common integrable envelope in observation space. -/
theorem diagonalGaussianWeightedMeanSquare_score_le_envelope {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hPrior : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ)
    {a L δ ε : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (hL : 0 ≤ L) (hδ : 0 < δ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hRate : ε / (4 * (1 - ε)) * L < a)
    (i j : Fin d) :
    ∃ B : (Fin d → ℝ) → ℝ, Integrable B ∧
      ∀ γ : Fin d → ℝ, (∀ l, γ l ≤ L) → δ ≤ γ i →
      ∀ y : Fin d → ℝ, |diagonalGaussianWeightedMeanSquare_score μ γ y i j| ≤ B y ∧
        |diagonalGaussianWeightedMeanSquare μ (fun u => u j) γ y| ≤ B y := by
  let θ := ε / (4 * (1 - ε))
  let E (y : Fin d → ℝ) := exp (pk d 1) * exp (-(ε / 4) * sqn y)
  let R (u : Fin d → ℝ) := (sqn u + sqn u ^ 2) * exp ((θ * L) * sqn u)
  have hR : Integrable R μ := by
    have hR₁ := integrable_sqn_pow_mul_exp hExp hRate 1
    have hR₂ := integrable_sqn_pow_mul_exp hExp hRate 2
    refine (hR₁.add hR₂).congr (ae_of_all _ fun u => ?_)
    simp only [Pi.add_apply, R, θ, add_mul, pow_one]
  have hE : Integrable E :=
    (integrable_exp_neg_mul_sqn (n := d) (show 0 < ε / 4 by positivity)).const_mul _
  refine ⟨fun y => ((3 : ℝ) * (4 + δ⁻¹) * ∫ u, R u ∂μ) * E y, hE.const_mul _, ?_⟩
  intro γ hγ hγi y
  let D := diagonalGaussianDrift γ
  let f (u : Fin d → ℝ) := u j
  let g (u : Fin d → ℝ) := diagonalGaussianScore γ y u i
  let ℓ (u : Fin d → ℝ) := gd 1 (y - D u)
  let C := (4 + δ⁻¹) * E y
  have hTheta : 0 ≤ θ := div_nonneg hε.le (by linarith)
  have hC : 0 ≤ C := by dsimp only [C, E]; positivity
  have hG : Measurable g := by
    unfold g diagonalGaussianScore diagonalGaussianDrift
    exact ((measurable_const.sub ((measurable_pi_apply i).const_mul _)).mul
      (measurable_pi_apply i)).div_const _
  have hD : Measurable D := diagonalGaussianDrift_measurable γ
  have hD₂ : Integrable (fun u => sqn (D u)) μ := by
    unfold sqn
    exact integrable_finsetSum Finset.univ fun l _ =>
      ((hPrior l).const_smul (sqrt (γ l))).integrable_sq
  obtain ⟨hg₂, hfg₂⟩ := diagonalGaussianScore_coordinate_sq_integrable ha hExp
    (hδ.trans_le hγi) j y
  have hf₄ : Integrable (fun u => (f u ^ 2) ^ 2) μ := by
    refine (diagonalGaussian_prior_sqn_pow_integrable ha hExp 2).mono'
      (((measurable_pi_apply j).pow_const 2).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    have hj : f u ^ 2 ≤ sqn u :=
      Finset.single_le_sum (fun l _ => sq_nonneg (u l)) (Finset.mem_univ j)
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_two (f u ^ 2), pow_two (sqn u)]
    exact mul_le_mul hj hj (sq_nonneg _) (sqn_nonneg _)
  have hMoment := gaussianObservation_posteriorMeanSquare_score_le_weightedMoments μ
    hD hD₂ y (measurable_pi_apply j) hG (hPrior j).integrable_sq hf₄ hg₂ hfg₂
  have hLikelihood (u : Fin d → ℝ) : ℓ u ≤ 4 * E y * exp ((θ * L) * sqn u) := by
    have hExpLe := exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (diagonalGaussianDrift_sq_le hL hγ u) hTheta)
    have hLow : ℓ u ≤ (1 + (y i - D u i) ^ 2) * ℓ u := by
      conv_lhs => rw [← one_mul (ℓ u)]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (gd_pos zero_lt_one _).le
    have hScale : 0 ≤ 4 * E y := by dsimp only [E]; positivity
    refine hLow.trans ((gaussianLikelihood_residualSq_le_exp_envelope hε.le hε₁ y (D u) i).trans ?_)
    simpa only [E, θ, D, mul_assoc] using (mul_le_mul_of_nonneg_left hExpLe hScale)
  have hScore (u : Fin d → ℝ) : g u ^ 2 * ℓ u ≤
      (sqn u / δ) * E y * exp ((θ * L) * sqn u) := by
    simpa only [g, ℓ, D, E, θ, mul_assoc] using
      diagonalGaussianScore_sq_mul_likelihood_le hL hγ i hδ hγi hε.le hε₁ y u
  have hTerms (u : Fin d → ℝ) :
      f u ^ 2 * ℓ u ≤ C * R u ∧ (f u * g u) ^ 2 * ℓ u ≤ C * R u ∧
      (f u ^ 2) ^ 2 * ℓ u ≤ C * R u ∧ g u ^ 2 * ℓ u ≤ C * R u := by
    have hU : 0 ≤ sqn u := sqn_nonneg _
    have hf : f u ^ 2 ≤ sqn u :=
      Finset.single_le_sum (fun l _ => sq_nonneg (u l)) (Finset.mem_univ j)
    have hff : (f u ^ 2) ^ 2 ≤ sqn u ^ 2 := by
      rw [pow_two (f u ^ 2), pow_two (sqn u)]
      exact mul_le_mul hf hf (sq_nonneg _) hU
    have hE₀ : 0 ≤ E y := by dsimp only [E]; positivity
    have hExp₀ : 0 ≤ exp ((θ * L) * sqn u) := (exp_pos _).le
    have hl : 0 ≤ ℓ u := (gd_pos zero_lt_one _).le
    have hPoly (m : ℝ) (hm : m ≤ sqn u + sqn u ^ 2) :
        m * (4 * E y * exp ((θ * L) * sqn u)) ≤ C * R u := by
      refine (mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_
      dsimp only [C, R]
      have hScale : 4 * E y ≤ (4 + δ⁻¹) * E y :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.mpr hδ.le)) hE₀
      calc
        _ = (4 * E y) * ((sqn u + sqn u ^ 2) * exp ((θ * L) * sqn u)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hScale (by positivity)
    have hScorePoly (m : ℝ) (hm₀ : 0 ≤ m) (hm : m ≤ sqn u + sqn u ^ 2) :
        (m / δ) * E y * exp ((θ * L) * sqn u) ≤ C * R u := by
      have hScale : δ⁻¹ * E y ≤ (4 + δ⁻¹) * E y :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hE₀
      calc
        _ = (δ⁻¹ * E y) * (m * exp ((θ * L) * sqn u)) := by rw [div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul hScale (mul_le_mul_of_nonneg_right hm hExp₀)
          (mul_nonneg hm₀ hExp₀) hC
    refine ⟨(mul_le_mul hf (hLikelihood u) hl hU).trans (hPoly _ (by linarith only [sq_nonneg (sqn u)])),
      ?_, (mul_le_mul hff (hLikelihood u) hl (sq_nonneg _)).trans (hPoly _ (by linarith)),
      (hScore u).trans (hScorePoly _ hU (by linarith only [sq_nonneg (sqn u)]))⟩
    rw [mul_pow, mul_assoc]
    refine (mul_le_mul hf (hScore u) (mul_nonneg (sq_nonneg _) hl) hU).trans ?_
    calc
      _ = (sqn u ^ 2 / δ) * E y * exp ((θ * L) * sqn u) := by ring
      _ ≤ _ := hScorePoly _ (sq_nonneg _) (by linarith)
  have hIntegrals (T : (Fin d → ℝ) → ℝ) (hT : ∀ u, 0 ≤ T u) (hb : ∀ u, T u ≤ C * R u) :
      (∫ u, T u ∂μ) ≤ C * ∫ u, R u ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ hT) (hR.const_mul C) (ae_of_all _ hb)
  have hNonneg (u : Fin d → ℝ) : 0 ≤ ℓ u := (gd_pos zero_lt_one _).le
  have h₁ := hIntegrals (fun u => f u ^ 2 * ℓ u) (fun u => mul_nonneg (sq_nonneg _) (hNonneg u))
    (fun u => (hTerms u).1)
  have h₂ := hIntegrals (fun u => (f u * g u) ^ 2 * ℓ u)
    (fun u => mul_nonneg (sq_nonneg _) (hNonneg u)) (fun u => (hTerms u).2.1)
  have h₃ := hIntegrals (fun u => (f u ^ 2) ^ 2 * ℓ u)
    (fun u => mul_nonneg (sq_nonneg _) (hNonneg u)) (fun u => (hTerms u).2.2.1)
  have h₄ := hIntegrals (fun u => g u ^ 2 * ℓ u)
    (fun u => mul_nonneg (sq_nonneg _) (hNonneg u)) (fun u => (hTerms u).2.2.2)
  have hR₀ : 0 ≤ ∫ u, R u ∂μ :=
    integral_nonneg fun u => mul_nonneg (add_nonneg (sqn_nonneg _) (sq_nonneg _)) (exp_pos _).le
  have hIdentity : 3 * (C * ∫ u, R u ∂μ) =
      ((3 : ℝ) * (4 + δ⁻¹) * ∫ u, R u ∂μ) * E y := by dsimp only [C]; ring
  refine ⟨hMoment.trans ((show _ ≤ 3 * (C * ∫ u, R u ∂μ) by
    linarith only [h₁, h₂, h₃, h₄]).trans_eq hIdentity), ?_⟩
  have hp := gaussianObservationEvidence_pos μ hD hD₂ zero_lt_one y
  change |(∫ u, f u * ℓ u ∂μ) ^ 2 / gaussianObservationEvidence μ D 1 y| ≤ _
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hp.le)]
  have hSquare := gaussianObservation_mean_square_le_weighted_second μ hD hD₂ zero_lt_one
    (measurable_pi_apply j) (hPrior j).integrable_sq y
  have h₁' : (∫ u, f u ^ 2 * ℓ u ∂μ) ≤ 3 * (C * ∫ u, R u ∂μ) := by
    linarith only [h₁, mul_nonneg hC hR₀]
  exact hSquare.trans (h₁'.trans_eq hIdentity)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
