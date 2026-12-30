import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalPosterior
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianMmseContinuity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRiskIdentity
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPolynomialMoments

/-! Boundary continuity of MMSE for a finite-dimensional diagonal Gaussian channel. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory Topology ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd sqn sqn_nonneg measurable_sqn)

/-- A compact bound on the coordinate SNRs and a quadratic exponential
moment of the prior suffice for continuity of its integrated posterior MMSE. -/
theorem continuousOn_diagonalGaussian_expectedVariance {d : ℕ}
    (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν] (j : Fin d)
    (hPrior : ∀ i : Fin d, MemLp (fun u : Fin d → ℝ => u i) 2 ν)
    {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hExp : Integrable (fun u => Real.exp (a * sqn u)) ν) :
    ContinuousOn (fun γ : Fin d → ℝ =>
      let J := gaussianObservationJoint ν (diagonalGaussianDrift γ) 1
      let H := MeasurableSpace.comap (Prod.snd : (Fin d → ℝ) × (Fin d → ℝ) → _) inferInstance
      letI : MeasurableSpace ((Fin d → ℝ) × (Fin d → ℝ)) := Prod.instMeasurableSpace
      ∫ p, (J[(fun p => (p.1 j) ^ 2) | H] p - (J[(fun p => p.1 j) | H] p) ^ 2) ∂J)
      {γ | ∀ i, γ i ≤ L} := by
  let S := {γ : Fin d → ℝ | ∀ i, γ i ≤ L}
  let D (γ : S) := diagonalGaussianDrift (γ : Fin d → ℝ)
  let f (u : Fin d → ℝ) := u j
  let ε := a / (a + L + 1)
  have hSum : 0 < a + L + 1 := by positivity
  have hε : 0 < ε := div_pos ha hSum
  have hε₁ : ε < 1 := (div_lt_one hSum).2 (by linarith)
  let θ := ε / (2 * (1 - ε))
  have hθ : 0 ≤ θ := div_nonneg hε.le (by linarith)
  have hRate : θ * L ≤ a / 2 := by
    have hGap : 0 < 1 - ε := sub_pos.mpr hε₁
    have hOne : 1 - ε = (L + 1) / (a + L + 1) := by
      apply (eq_div_iff hSum.ne').mpr
      dsimp only [ε]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hSum.ne']
      ring
    dsimp only [θ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (by norm_num) hGap)]
    calc
      ε * L ≤ ε * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = (a / 2) * (2 * (1 - ε)) := by
        rw [hOne]
        dsimp only [ε]
        ring
  have hDriftM (γ : S) : Measurable (D γ) := diagonalGaussianDrift_measurable _
  have hDriftC (u : Fin d → ℝ) : Continuous (fun γ : S => D γ u) := by
    apply continuous_pi
    intro i
    exact (Real.continuous_sqrt.comp ((continuous_apply i).comp continuous_subtype_val)).mul continuous_const
  have hDriftBound (γ : S) (u : Fin d → ℝ) : sqn (D γ u) ≤ L * sqn u := by
    unfold sqn
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change (Real.sqrt ((γ : Fin d → ℝ) i) * u i) ^ 2 ≤ L * u i ^ 2
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    by_cases h : 0 ≤ (γ : Fin d → ℝ) i
    · rw [Real.sq_sqrt h]
      exact γ.property i
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), zero_pow (by norm_num)]
      exact hL
  have hDriftInt (γ : S) : Integrable (fun u => sqn (D γ u)) ν := by
    unfold sqn
    exact integrable_finsetSum Finset.univ fun i _ =>
      ((hPrior i).const_smul (Real.sqrt ((γ : Fin d → ℝ) i))).integrable_sq
  have hExpDom : Integrable (fun u => f u ^ 2 * Real.exp (θ * (L * sqn u))) ν := by
    have hf : Measurable f := measurable_pi_apply j
    have hMeas : Measurable (fun u => f u ^ 2 * Real.exp (θ * (L * sqn u))) :=
      (hf.pow_const 2).mul (Real.measurable_exp.comp ((measurable_sqn.const_mul L).const_mul θ))
    have hDom : Integrable (fun u => sqn u * Real.exp ((a / 2) * sqn u)) ν := by
      simpa only [pow_one] using integrable_sqn_pow_mul_exp hExp (by linarith : a / 2 < a) 1
    refine hDom.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    have hU : 0 ≤ sqn u := sqn_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hj : f u ^ 2 ≤ sqn u := Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ j)
    have hE : Real.exp (θ * (L * sqn u)) ≤ Real.exp ((a / 2) * sqn u) := by
      rw [← mul_assoc]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hRate hU)
    exact mul_le_mul hj hE (Real.exp_pos _).le hU
  have hCont := continuous_gaussianObservation_meanSquareIntegral ν hDriftM hDriftC hDriftInt
    (measurable_pi_apply j) ((hPrior j).integrable (by norm_num)) (hPrior j).integrable_sq
    hε hε₁ (fun γ => ae_of_all _ (hDriftBound γ)) hExpDom
  rw [continuousOn_iff_continuous_domRestrict]
  have hForm (γ : S) := gaussianObservation_expectedVariance_eq_weightedMoments ν
    (hDriftM γ) (hDriftInt γ) zero_lt_one (measurable_pi_apply j) (hPrior j)
  exact (continuous_const.sub hCont).congr (fun γ => (hForm γ).symm)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
