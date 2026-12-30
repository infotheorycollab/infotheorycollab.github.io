import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianAveragedRiskDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorRiskFlux

/-! The covariance-square target and observation flux in the integrated MMSE derivative. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_pos sqn)

private theorem gaussianObservation_likelihoodMoment_integrable {A : Type*} [MeasurableSpace A]
    {d : ℕ} (μ : Measure A) [IsProbabilityMeasure μ]
    {D : A → Fin d → ℝ} (hD : Measurable D)
    {f : A → ℝ} (hf : Integrable f μ) :
    Integrable (fun y => ∫ u, f u * gd 1 (y - D u) ∂μ) := by
  let J := gaussianObservationJoint μ D 1
  let K (p : A × (Fin d → ℝ)) := gd 1 (p.2 - D p.1)
  have hDensity := gaussianObservationJoint_hasDens μ hD zero_lt_one
  have hF : Integrable (f ∘ Prod.fst) J :=
    (gaussianObservationJoint_fst_preserving μ hD 1).integrable_comp_of_integrable hf
  change Integrable (f ∘ Prod.fst) (gaussianObservationJoint μ D 1) at hF
  rw [hDensity.eq] at hF
  have h := (integrable_withDensity_iff_integrable_smul' hDensity.meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hF
  have hJ : Integrable (fun p => f p.1 * K p) (μ.prod volume) := by
    refine h.congr (ae_of_all _ fun p => ?_)
    change (ENNReal.ofReal (K p)).toReal * f p.1 = f p.1 * K p
    rw [ENNReal.toReal_ofReal (gd_pos zero_lt_one _).le, mul_comm]
  exact hJ.integral_prod_right

/-- The square of the conditional covariance of the test coordinate and the
varied coordinate, weighted by the observation density. -/
def diagonalGaussianWeightedCovarianceSquare {d : ℕ}
    (μ : Measure (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ)
    (γ y : Fin d → ℝ) (i : Fin d) : ℝ :=
  let D := diagonalGaussianDrift γ
  let p := gaussianObservationEvidence μ D 1 y
  let q := gaussianObservationPosterior μ D 1 y
  p * ((∫ u, f u * u i ∂q) - (∫ u, f u ∂q) * (∫ u, u i ∂q)) ^ 2

theorem measurable_diagonalGaussianWeightedCovarianceSquare {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f) (γ : Fin d → ℝ) (i : Fin d)
    (hMoment : Integrable (fun u => sqn (diagonalGaussianDrift γ u)) μ) :
    Measurable (fun y => diagonalGaussianWeightedCovarianceSquare μ f γ y i) := by
  let D := diagonalGaussianDrift γ
  let p := gaussianObservationEvidence μ D 1
  let q := gaussianObservationPosterior μ D 1
  let g (u : Fin d → ℝ) := u i
  have hD := diagonalGaussianDrift_measurable γ
  have hp := gaussianObservationEvidence_measurable μ hD 1
  have hgm : Measurable g := measurable_pi_apply i
  have hQ (F : (Fin d → ℝ) → ℝ) (hF : Measurable F) :
      Measurable (fun y => ∫ u, F u ∂q y) := by
    have hEq : (fun y => ∫ u, F u ∂q y) =
        fun y => (∫ u, F u * gd 1 (y - D u) ∂μ) / p y :=
      funext (gaussianObservationPosterior_integral_eq_ratio μ hD hMoment zero_lt_one F)
    rw [hEq]
    exact (measurable_diagonalGaussian_likelihoodMoment μ γ (hF.comp measurable_snd)).div hp
  exact hp.mul (((hQ (f * g) (hfm.mul hgm)).sub ((hQ f hfm).mul (hQ g hgm))).pow_const 2)

/-- Posterior Jensen bounds the density-weighted covariance square by
likelihood-weighted fourth moments without inverse powers of the evidence. -/
theorem diagonalGaussianWeightedCovarianceSquare_le_fourthMoments {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f)
    (hf₂ : Integrable (fun u => f u ^ 2) μ) (hf₄ : Integrable (fun u => (f u ^ 2) ^ 2) μ)
    (γ y : Fin d → ℝ) (i : Fin d)
    (hMoment : Integrable (fun u => sqn (diagonalGaussianDrift γ u)) μ)
    (hg₂ : Integrable (fun u => u i ^ 2) μ)
    (hg₄ : Integrable (fun u => (u i ^ 2) ^ 2) μ)
    (hfg₂ : Integrable (fun u => (f u * u i) ^ 2) μ) :
    let K (u : Fin d → ℝ) := gd 1 (y - diagonalGaussianDrift γ u)
    diagonalGaussianWeightedCovarianceSquare μ f γ y i ≤
      2 * (∫ u, (f u * u i) ^ 2 * K u ∂μ) +
        (∫ u, (f u ^ 2) ^ 2 * K u ∂μ) + (∫ u, (u i ^ 2) ^ 2 * K u ∂μ) := by
  intro K
  let D := diagonalGaussianDrift γ
  let p := gaussianObservationEvidence μ D 1 y
  let q := gaussianObservationPosterior μ D 1 y
  let g (u : Fin d → ℝ) := u i
  have hD : Measurable D := diagonalGaussianDrift_measurable γ
  have hgm : Measurable g := measurable_pi_apply i
  have hp := gaussianObservationEvidence_pos μ hD hMoment zero_lt_one y
  letI : IsProbabilityMeasure q := gaussianObservationPosterior_isProbability μ hD hMoment zero_lt_one y
  have hTilt (F : (Fin d → ℝ) → ℝ) :
      (∫ u, F u * K u ∂μ) = p * ∫ u, F u ∂q := by
    rw [gaussianObservationPosterior_integral_eq_ratio μ hD hMoment zero_lt_one F y]
    change _ = p * (_ / p)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  have hLp (F : (Fin d → ℝ) → ℝ) (hF : Measurable F)
      (hInt : Integrable (fun u => F u ^ 2) μ) : MemLp F 2 q :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr
      (gaussianObservationPosterior_integrable μ hD hMoment zero_lt_one hInt y)
  let m := ∫ u, f u ∂q
  let a := ∫ u, g u ∂q
  let b := ∫ u, f u * g u ∂q
  have hb := integral_mean_sq_le_integral_sq (hLp (f * g) (hfm.mul hgm) hfg₂)
  have hm := integral_mean_sq_le_integral_sq (hLp f hfm hf₂)
  have ha := integral_mean_sq_le_integral_sq (hLp g hgm hg₂)
  have hm₄ := (pow_le_pow_left₀ (sq_nonneg m) hm 2).trans
    (integral_mean_sq_le_integral_sq (hLp (fun u => f u ^ 2) (hfm.pow_const 2) hf₄))
  have ha₄ := (pow_le_pow_left₀ (sq_nonneg a) ha 2).trans
    (integral_mean_sq_le_integral_sq (hLp (fun u => g u ^ 2) (hgm.pow_const 2) hg₄))
  have hCovSq : (b - m * a) ^ 2 ≤ 2 * (∫ u, (f u * g u) ^ 2 ∂q) +
      (∫ u, (f u ^ 2) ^ 2 ∂q) + (∫ u, (g u ^ 2) ^ 2 ∂q) := by
    change b ^ 2 ≤ ∫ u, (f u * g u) ^ 2 ∂q at hb
    change (m ^ 2) ^ 2 ≤ _ at hm₄
    change (a ^ 2) ^ 2 ≤ _ at ha₄
    nlinarith only [hb, hm₄, ha₄, sq_nonneg (b + m * a), sq_nonneg (m ^ 2 - a ^ 2)]
  change p * (b - m * a) ^ 2 ≤ _
  rw [hTilt (fun u => (f u * g u) ^ 2), hTilt (fun u => (f u ^ 2) ^ 2),
    hTilt (fun u => (g u ^ 2) ^ 2)]
  linarith only [mul_le_mul_of_nonneg_left hCovSq hp.le]

/-- Prior fourth moments control both the integrable covariance-square target
and the auxiliary flux used to integrate the score by parts. -/
theorem diagonalGaussianRiskFlux_and_covarianceSquare_integrable {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {f : (Fin d → ℝ) → ℝ} (hfm : Measurable f)
    (hf₂ : Integrable (fun u => f u ^ 2) μ) (hf₄ : Integrable (fun u => (f u ^ 2) ^ 2) μ)
    (γ : Fin d → ℝ) (i : Fin d)
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ)
    (hg₄ : Integrable (fun u => (u i ^ 2) ^ 2) μ)
    (hfg₂ : Integrable (fun u => (f u * u i) ^ 2) μ) :
    Integrable (fun y => diagonalGaussianRiskFlux μ f γ y i) ∧
      Integrable (fun y => diagonalGaussianWeightedCovarianceSquare μ f γ y i) := by
  let D := diagonalGaussianDrift γ
  let K (y u : Fin d → ℝ) := gd 1 (y - D u)
  let p := gaussianObservationEvidence μ D 1
  let q := gaussianObservationPosterior μ D 1
  let g (u : Fin d → ℝ) := u i
  have hD : Measurable D := diagonalGaussianDrift_measurable γ
  have hD₂ : Integrable (fun u => sqn (D u)) μ := by
    unfold sqn
    exact integrable_finsetSum Finset.univ fun j _ =>
      ((hCoord j).const_smul (sqrt (γ j))).integrable_sq
  have hgm : Measurable g := measurable_pi_apply i
  have hTilt (F : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
      (∫ u, F u * K y u ∂μ) = p y * ∫ u, F u ∂q y := by
    rw [gaussianObservationPosterior_integral_eq_ratio μ hD hD₂ zero_lt_one F y]
    change _ = p y * (_ / p y)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _
      (gaussianObservationEvidence_pos μ hD hD₂ zero_lt_one y).ne']
  have hKMeas (F : (Fin d → ℝ) → ℝ) (hF : Measurable F) :
      Measurable (fun y => ∫ u, F u * K y u ∂μ) :=
    measurable_diagonalGaussian_likelihoodMoment μ γ (hF.comp measurable_snd)
  have hpM := gaussianObservationEvidence_measurable μ hD 1
  have hQMeas (F : (Fin d → ℝ) → ℝ) (hF : Measurable F) :
      Measurable (fun y => ∫ u, F u ∂q y) := by
    have hEq : (fun y => ∫ u, F u ∂q y) =
        fun y => (∫ u, F u * K y u ∂μ) / p y :=
      funext (gaussianObservationPosterior_integral_eq_ratio μ hD hD₂ zero_lt_one F)
    rw [hEq]
    exact (hKMeas F hF).div hpM
  have hmM := hQMeas f hfm
  have hWeighted (F : (Fin d → ℝ) → ℝ) (hF : Integrable F μ) :
      Integrable (fun y => ∫ u, F u * K y u ∂μ) := gaussianObservation_likelihoodMoment_integrable μ hD hF
  have hwF := hWeighted _ hf₂
  have hwFg := hWeighted _ hfg₂
  have hwF₄ := hWeighted _ hf₄
  have hwG := hWeighted _ (hCoord i).integrable_sq
  have hwG₄ := hWeighted _ hg₄
  constructor
  · have hFlux : Measurable (fun y => diagonalGaussianRiskFlux μ f γ y i) :=
      (((hmM.const_mul 2).mul (hKMeas (f * g) (hfm.mul hgm))).sub
        ((hmM.pow_const 2).mul (hKMeas g hgm)))
    refine ((hwF.add hwFg).add ((hwF₄.add hwG).div_const 2)).mono'
      hFlux.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    have hh := gaussianObservation_posteriorMeanSquare_score_le_weightedMoments μ hD hD₂ y
      hfm hgm hf₂ hf₄ (hCoord i).integrable_sq hfg₂
    unfold diagonalGaussianRiskFlux
    dsimp only
    rw [hTilt (fun u => f u * g u), hTilt g]
    convert hh using 1
    congr 1
    ring
  · have hCov := measurable_diagonalGaussianWeightedCovarianceSquare μ hfm γ i hD₂
    refine (((hwFg.const_mul 2).add hwF₄).add hwG₄).mono'
      hCov.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have hpy : 0 ≤ p y := (gaussianObservationEvidence_pos μ hD hD₂ zero_lt_one y).le
    have hCov₀ : 0 ≤ diagonalGaussianWeightedCovarianceSquare μ f γ y i :=
      mul_nonneg hpy (sq_nonneg _)
    rw [Real.norm_of_nonneg hCov₀]
    exact diagonalGaussianWeightedCovarianceSquare_le_fourthMoments μ hfm hf₂ hf₄ γ y i hD₂
      (hCoord i).integrable_sq hg₄ hfg₂

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
