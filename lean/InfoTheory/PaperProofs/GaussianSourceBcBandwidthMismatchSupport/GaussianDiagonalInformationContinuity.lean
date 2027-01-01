import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalInformationGradient

/-! Boundary continuity of the mutual information of a diagonal Gaussian channel. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn sqn_nonneg h0 pk)

/-- The diagonal Gaussian mutual information is continuous on bounded
gain boxes, including their zero-gain boundaries. -/
theorem continuousOn_diagonalGaussianJointInformation {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ)
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hExp : Integrable (fun u => exp (a * sqn u)) μ) :
    ContinuousOn (diagonalGaussianJointInformation μ) {γ | ∀ i, γ i ≤ L} := by
  let S := {γ : Fin d → ℝ | ∀ i, γ i ≤ L}
  let D (γ : S) := diagonalGaussianDrift (γ : Fin d → ℝ)
  let p (γ : S) := gaussianObservationEvidence μ (D γ) 1
  let F (γ : S) (y : Fin d → ℝ) := p γ y * log (p γ y)
  let ε := a / (a + L + 1)
  let θ := ε / (2 * (1 - ε))
  let K := |pk d 1| + L * ∫ u, sqn u ∂μ
  have hDen : 0 < a + L + 1 := by positivity
  have hε : 0 < ε := div_pos ha hDen
  have hε₁ : ε < 1 := (div_lt_one hDen).mpr (by linarith)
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
  have hDm (γ : S) : Measurable (D γ) := diagonalGaussianDrift_measurable _
  have hDc (u : Fin d → ℝ) : Continuous (fun γ : S => D γ u) := by
    apply continuous_pi
    intro j
    exact (continuous_sqrt.comp ((continuous_apply j).comp continuous_subtype_val)).mul continuous_const
  have hM (γ : S) : Integrable (fun u => sqn (D γ u)) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun j _ => ((hCoord j).const_smul (sqrt ((γ : Fin d → ℝ) j))).integrable_sq
  have hU : Integrable (fun u : Fin d → ℝ => sqn u) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun j _ => (hCoord j).integrable_sq
  have hK : 0 ≤ K := by
    have hInt : 0 ≤ ∫ u, sqn u ∂μ := integral_nonneg (fun u => sqn_nonneg _)
    dsimp only [K]
    positivity
  have hLog (γ : S) (y : Fin d → ℝ) : |log (p γ y)| ≤ K + sqn y := by
    have hEnergy : (∫ u, sqn (D γ u) ∂μ) ≤ L * ∫ u, sqn u ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono (hM γ) (hU.const_mul L) (diagonalGaussianDrift_sq_le hL γ.property)
    have h := gaussianObservation_abs_logEvidence_le μ (hDm γ) (hM γ) y
    change |log (p γ y)| ≤ _ at h
    dsimp only [K]
    linarith only [h, hEnergy]
  let R := ∫ u, exp ((θ * L) * sqn u) ∂μ
  let C := exp (pk d 1) * R
  have hR : Integrable (fun u => exp ((θ * L) * sqn u)) μ := by
    simpa only [pow_zero, one_mul] using integrable_sqn_pow_mul_exp hExp hRate 0
  have hC : 0 ≤ C := mul_nonneg (exp_pos _).le (integral_nonneg (fun _ => (exp_pos _).le))
  have hθ₀ : 0 ≤ θ := div_nonneg hε.le (mul_pos (by norm_num) (sub_pos.mpr hε₁)).le
  have hDensity (γ : S) (y : Fin d → ℝ) : p γ y ≤ C * exp (-(ε / 2) * sqn y) := by
    let B := exp (pk d 1) * exp (-(ε / 2) * sqn y)
    change (∫ u, GaussianIcWeakGainSumrate.gd 1 (y - D γ u) ∂μ) ≤ _
    calc
      _ ≤ ∫ u, B * exp ((θ * L) * sqn u) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun u =>
          (GaussianIcWeakGainSumrate.gd_pos zero_lt_one _).le) (hR.const_mul B) (ae_of_all _ fun u => ?_)
        have hE : exp (θ * sqn (D γ u)) ≤ exp ((θ * L) * sqn u) := by
          rw [mul_assoc]
          exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (diagonalGaussianDrift_sq_le hL γ.property u) hθ₀)
        exact (gaussianLikelihood_le_exp_envelope hε.le hε₁ y (D γ u)).trans
          (mul_le_mul_of_nonneg_left hE (mul_nonneg (exp_pos _).le (exp_pos _).le))
      _ = _ := by rw [integral_const_mul]; dsimp only [B, C, R]; ring
  have hEnv : Integrable (fun y : Fin d → ℝ => C * ((K + sqn y) * exp (-(ε / 2) * sqn y))) := by
    have hPrior : Integrable (fun y : Fin d → ℝ => exp (-(ε / 4) * sqn y)) :=
      integrable_exp_neg_mul_sqn (show 0 < ε / 4 by positivity)
    have hY₀ : Integrable (fun y : Fin d → ℝ => exp (-(ε / 2) * sqn y)) :=
      integrable_exp_neg_mul_sqn (show 0 < ε / 2 by positivity)
    have hY₁ : Integrable (fun y : Fin d → ℝ => sqn y * exp (-(ε / 2) * sqn y)) := by
      simpa only [pow_one] using integrable_sqn_pow_mul_exp hPrior (by linarith : -(ε / 2) < -(ε / 4)) 1
    refine (((hY₀.const_mul K).add hY₁).const_mul C).congr (ae_of_all _ fun y => ?_)
    change C * (K * exp (-(ε / 2) * sqn y) + sqn y * exp (-(ε / 2) * sqn y)) =
      C * ((K + sqn y) * exp (-(ε / 2) * sqn y))
    ring
  have hBound (γ : S) (y : Fin d → ℝ) : ‖F γ y‖ ≤ C * ((K + sqn y) * exp (-(ε / 2) * sqn y)) := by
    have hp₀ : 0 ≤ p γ y := (gaussianObservationEvidence_pos μ (hDm γ) (hM γ) zero_lt_one y).le
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp₀]
    exact (mul_le_mul (hDensity γ y) (hLog γ y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hFMeas (γ : S) : Measurable (F γ) :=
    let hp := gaussianObservationEvidence_measurable μ (hDm γ) 1
    hp.mul (measurable_log.comp hp)
  have hFC (y : Fin d → ℝ) : Continuous (fun γ : S => F γ y) := by
    have hP : Continuous (fun γ : S => p γ y) := by
      simpa only [p, gaussianObservationEvidence, one_mul] using
        continuous_gaussianObservation_weightedIntegral hDm hDc zero_lt_one
          (integrable_const (1 : ℝ)) y
    exact hP.mul (hP.log fun γ => (gaussianObservationEvidence_pos μ (hDm γ) (hM γ) zero_lt_one y).ne')
  have hIntegral : Continuous (fun γ : S => ∫ y, F γ y) := by
    rw [continuous_iff_continuousAt]
    intro γ
    exact tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun γ' => (hFMeas γ').aestronglyMeasurable)
      (Eventually.of_forall fun γ' => ae_of_all _ (hBound γ')) hEnv
      (ae_of_all _ fun y => (hFC y).continuousAt)
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun γ : S => diagonalGaussianJointInformation μ γ)
  have hEntropy : Continuous (fun γ : S => -(∫ y, F γ y) - GaussianIcWeakGainSumrate.h0 d 1) :=
    hIntegral.neg.sub continuous_const
  refine hEntropy.congr (fun γ => ?_)
  exact (gaussianObservation_jointInformation_eq_evidenceEntropy μ (hDm γ) (hM γ) zero_lt_one).symm

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
