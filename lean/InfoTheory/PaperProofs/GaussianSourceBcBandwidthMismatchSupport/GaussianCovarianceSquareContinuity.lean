import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRiskFluxIntegrability

/-! Continuity of the expected conditional covariance squares in the gains. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd pk sqn sqn_nonneg)

/-- The covariance squares giving the diagonal MMSE partial derivatives are
continuous jointly in the gains on any bounded upper-gain box. -/
theorem continuousOn_diagonalGaussian_expectedCovarianceSquare {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hPrior : ∀ l : Fin d, MemLp (fun u : Fin d → ℝ => u l) 2 μ)
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hExp : Integrable (fun u => exp (a * sqn u)) μ) (i j : Fin d) :
    ContinuousOn (fun γ => ∫ y, diagonalGaussianWeightedCovarianceSquare μ (fun u => u j) γ y i)
      {γ : Fin d → ℝ | ∀ l, γ l ≤ L} := by
  let S := {γ : Fin d → ℝ | ∀ l, γ l ≤ L}
  let D (γ : S) := diagonalGaussianDrift (γ : Fin d → ℝ)
  let F (γ : S) := fun y => diagonalGaussianWeightedCovarianceSquare μ (fun u => u j) γ y i
  let ε := a / (a + L + 1)
  let θ := ε / (2 * (1 - ε))
  let R (u : Fin d → ℝ) := sqn u ^ 2 * exp ((θ * L) * sqn u)
  let E (y : Fin d → ℝ) := exp (pk d 1) * exp (-(ε / 2) * sqn y)
  have hDen : 0 < a + L + 1 := by positivity
  have hε : 0 < ε := div_pos ha hDen
  have hε₁ : ε < 1 := (div_lt_one hDen).2 (by linarith)
  have hθ₀ : 0 ≤ θ := div_nonneg hε.le (by linarith)
  have hRate : θ * L < a := by
    have hGap : 0 < 1 - ε := sub_pos.mpr hε₁
    have hOne : 1 - ε = (L + 1) / (a + L + 1) := by
      apply (eq_div_iff hDen.ne').mpr
      dsimp only [ε]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hDen.ne']
      ring
    have hBound : θ * L ≤ a / 2 := by
      dsimp only [θ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) hGap)]
      calc
        ε * L ≤ ε * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        _ = (a / 2) * (2 * (1 - ε)) := by
          rw [hOne]
          dsimp only [ε]
          ring
    exact hBound.trans_lt (by linarith)
  have hR : Integrable R μ := integrable_sqn_pow_mul_exp hExp hRate 2
  have hE : Integrable E :=
    (integrable_exp_neg_mul_sqn (show 0 < ε / 2 by positivity)).const_mul _
  have hDm (γ : S) : Measurable (D γ) := diagonalGaussianDrift_measurable _
  have hDc (u : Fin d → ℝ) : Continuous (fun γ : S => D γ u) := by
    apply continuous_pi
    intro l
    exact (continuous_sqrt.comp ((continuous_apply l).comp continuous_subtype_val)).mul continuous_const
  have hD₂ (γ : S) : Integrable (fun u => sqn (D γ u)) μ := by
    unfold sqn
    exact integrable_finsetSum Finset.univ fun l _ =>
      ((hPrior l).const_smul (sqrt ((γ : Fin d → ℝ) l))).integrable_sq
  have hFourth (l : Fin d) : Integrable (fun u : Fin d → ℝ => (u l ^ 2) ^ 2) μ := by
    simpa only [← pow_two] using diagonalGaussian_prior_coordinate_prod_sq_integrable ha hExp l l
  have hSqrt (y : Fin d → ℝ) : Continuous (fun γ : S => F γ y) := by
    let p (γ : S) := gaussianObservationEvidence μ (D γ) 1 y
    let q (γ : S) := gaussianObservationPosterior μ (D γ) 1 y
    have hp : Continuous p := by
      simpa only [p, gaussianObservationEvidence, one_mul] using
        continuous_gaussianObservation_weightedIntegral hDm hDc zero_lt_one
          (integrable_const (1 : ℝ)) y
    have hQ (f : (Fin d → ℝ) → ℝ) (hf : Integrable f μ) :
        Continuous (fun γ : S => ∫ u, f u ∂q γ) := by
      have hEq : (fun γ : S => ∫ u, f u ∂q γ) = fun γ : S =>
          (∫ u, f u * gd 1 (y - D γ u) ∂μ) / p γ :=
        funext fun γ => gaussianObservationPosterior_integral_eq_ratio μ (hDm γ) (hD₂ γ) zero_lt_one f y
      rw [hEq]
      exact continuous_gaussianObservation_normalizedMoment μ hDm hDc hD₂ zero_lt_one hf y
    have hj := hQ _ ((hPrior j).integrable (by norm_num))
    have hi := hQ _ ((hPrior i).integrable (by norm_num))
    have hji := hQ _ ((hPrior j).integrable_mul (hPrior i))
    exact hp.mul ((hji.sub (hj.mul hi)).pow 2)
  have hFMeas (γ : S) : Measurable (F γ) :=
    measurable_diagonalGaussianWeightedCovarianceSquare μ (measurable_pi_apply j) _ i (hD₂ γ)
  have hBound (γ : S) (y : Fin d → ℝ) : ‖F γ y‖ ≤ (4 * ∫ u, R u ∂μ) * E y := by
    let K (u : Fin d → ℝ) := gd 1 (y - D γ u)
    have hγ := γ.property
    have hK (u : Fin d → ℝ) : K u ≤ E y * exp ((θ * L) * sqn u) := by
      refine (gaussianLikelihood_le_exp_envelope hε.le hε₁ y (D γ u)).trans ?_
      change E y * exp (θ * sqn (D γ u)) ≤ E y * exp ((θ * L) * sqn u)
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (diagonalGaussianDrift_sq_le hL hγ u) hθ₀))
        (by dsimp only [E]; positivity)
    have hp := gaussianObservationEvidence_pos μ (hDm γ) (hD₂ γ) zero_lt_one y
    have hF₀ : 0 ≤ F γ y := mul_nonneg hp.le (sq_nonneg _)
    rw [Real.norm_of_nonneg hF₀]
    have hPointwise := diagonalGaussianWeightedCovarianceSquare_le_fourthMoments μ
      (measurable_pi_apply j) (hPrior j).integrable_sq (hFourth j) γ y i (hD₂ γ)
      (hPrior i).integrable_sq (hFourth i)
      (diagonalGaussian_prior_coordinate_prod_sq_integrable ha hExp j i)
    have hCoord (u : Fin d → ℝ) (l : Fin d) : u l ^ 2 ≤ sqn u :=
      Finset.single_le_sum (fun q _ => sq_nonneg (u q)) (Finset.mem_univ l)
    have hInt (T : (Fin d → ℝ) → ℝ) (hT₀ : ∀ u, 0 ≤ T u) (hT : ∀ u, T u ≤ sqn u ^ 2) :
        (∫ u, T u * K u ∂μ) ≤ E y * ∫ u, R u ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg
        (ae_of_all _ fun u => mul_nonneg (hT₀ u) (GaussianIcWeakGainSumrate.gd_pos zero_lt_one _).le)
        (hR.const_mul (E y)) (ae_of_all _ fun u => ?_)
      calc
        _ ≤ sqn u ^ 2 * (E y * exp ((θ * L) * sqn u)) :=
          mul_le_mul (hT u) (hK u) (GaussianIcWeakGainSumrate.gd_pos zero_lt_one _).le (sq_nonneg _)
        _ = _ := by dsimp only [R]; ring
    have hPoly (l m : Fin d) (u : Fin d → ℝ) : (u l * u m) ^ 2 ≤ sqn u ^ 2 := by
      rw [mul_pow, pow_two (sqn u)]
      exact mul_le_mul (hCoord u l) (hCoord u m) (sq_nonneg _) (sqn_nonneg _)
    have h₁ := hInt (fun u => (u j * u i) ^ 2) (fun _ => sq_nonneg _) (hPoly j i)
    have h₂ := hInt (fun u => (u j ^ 2) ^ 2) (fun _ => sq_nonneg _)
      (fun u => by simpa only [← pow_two] using hPoly j j u)
    have h₃ := hInt (fun u => (u i ^ 2) ^ 2) (fun _ => sq_nonneg _)
      (fun u => by simpa only [← pow_two] using hPoly i i u)
    exact hPointwise.trans (by linarith only [h₁, h₂, h₃])
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro γ
  exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun γ' =>
    (hFMeas γ').aestronglyMeasurable) (Eventually.of_forall fun γ' => ae_of_all _ (hBound γ'))
    (hE.const_mul _) (ae_of_all _ fun y => (hSqrt y).continuousAt)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
