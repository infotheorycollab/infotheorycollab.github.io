import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEntropyFluxIntegrability
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodCrossMoment
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCoordinateIntegral
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservationInformation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianRiskIdentity

/-! The coordinate Gaussian I–MMSE relation for the actual likelihood experiment. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd dens H h0 sqn continuous_gd)

/-- The additive Gaussian information is the entropy of the observation
evidence under Lebesgue integration, minus the noise entropy. -/
theorem gaussianObservation_jointInformation_eq_evidenceEntropy {A : Type*} [MeasurableSpace A]
    {d : ℕ} (μ : Measure A) [IsProbabilityMeasure μ] {D : A → Fin d → ℝ}
    (hD : Measurable D) (hD₂ : Integrable (fun u => sqn (D u)) μ)
    {N : ℝ} (hN : 0 < N) :
    let J := gaussianObservationJoint μ D N
    let p := gaussianObservationEvidence μ D N
    (klDiv J (μ.prod J.snd)).toReal = -(∫ y, p y * log (p y)) - h0 d N := by
  intro J p
  have hInfo := (gaussianObservation_jointInformation_eq_entropyDiff μ hD hD₂ hN).2
  have hOut := gaussianObservationJoint_snd_eq_out μ hD N
  have hObs := gaussianObservationMarginal_hasDens μ hD hD₂ hN
  have hp := gaussianObservationEvidence_measurable μ hD N
  have hEq (y : Fin d → ℝ) : dens (μ.map D) N y = p y := by
    unfold dens p gaussianObservationEvidence
    exact integral_map hD.aemeasurable
      (((continuous_gd (n := d) N).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  change (klDiv J (μ.prod (J.map Prod.snd))).toReal = _ at hInfo ⊢
  rw [hInfo, H, ← hOut, hObs.eq]
  simp_rw [hEq]
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun y => ENNReal.toReal_ofReal (gaussianObservationEvidence_pos μ hD hD₂ hN y).le,
    smul_eq_mul]
  rfl

/-- The flux-adjusted entropy-risk expression is exactly one half of the
expected conditional variance in the selected coordinate. -/
theorem diagonalGaussianEntropyRiskExpression_integral_eq_half_variance {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ) {a : ℝ}
    (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (γ : Fin d → ℝ) (i : Fin d) (hi : 0 < γ i) :
    let J := gaussianObservationJoint μ (diagonalGaussianDrift γ) 1
    let H := MeasurableSpace.comap (Prod.snd : (Fin d → ℝ) × (Fin d → ℝ) → _) inferInstance
    (∫ y, diagonalGaussianEntropyRiskExpression μ γ y i) =
      (∫ p, (J[(fun p => (p.1 i) ^ 2) | H] p - (J[(fun p => p.1 i) | H] p) ^ 2) ∂J) / 2 := by
  intro J H
  let D := diagonalGaussianDrift γ
  let p := gaussianObservationEvidence μ D 1
  let q := gaussianObservationPosterior μ D 1
  let N (y : Fin d → ℝ) := ∫ u, u i * gd 1 (y - D u) ∂μ
  let M (y : Fin d → ℝ) := ∫ u, u i ∂q y
  let W (y : Fin d → ℝ) := N y ^ 2 / p y
  let X (y : Fin d → ℝ) := y i * N y
  let F (y : Fin d → ℝ) := diagonalGaussianEntropyRiskExpression μ γ y i
  let g := sqrt (γ i)
  have hg : 0 < g := sqrt_pos.mpr hi
  have hGain : 2 * g ≠ 0 := mul_ne_zero (by norm_num) hg.ne'
  have hD := diagonalGaussianDrift_measurable γ
  have hD₂ : Integrable (fun u => sqn (D u)) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun j _ => ((hCoord j).const_smul (sqrt (γ j))).integrable_sq
  have hp (y : Fin d → ℝ) := gaussianObservationEvidence_pos μ hD hD₂ zero_lt_one y
  have hTilt (y : Fin d → ℝ) : M y = N y / p y :=
    gaussianObservationPosterior_integral_eq_ratio μ hD hD₂ zero_lt_one (fun u => u i) y
  have hPoint (y : Fin d → ℝ) : F y = (X y - g * W y) / (2 * g) := by
    change p y * M y * (y i - g * M y) / (2 * g) = _
    rw [hTilt]
    dsimp only [X, W]
    have hp₀ : p y ≠ 0 := (hp y).ne'
    field_simp [hp₀, hGain]
    <;> ring
  obtain ⟨hX, hCross⟩ := gaussianDiagonalLikelihood_observation_mul_firstMoment μ γ i (hCoord i)
  have hF : Integrable F := (gaussianDiagonalEntropyFlux_and_risk_integrable μ hCoord ha hExp γ i hi).2
  have hW : Integrable W := by
    refine ((hX.sub (hF.const_mul (2 * g))).div_const g).congr (ae_of_all _ fun y => ?_)
    change (X y - 2 * g * F y) / g = W y
    rw [hPoint]
    field_simp [hg.ne']
    <;> ring
  have hRisk := gaussianObservation_expectedVariance_eq_weightedMoments μ hD hD₂ zero_lt_one
    (measurable_pi_apply i) (hCoord i)
  change (∫ z, J[(fun z => z.1 i ^ 2) | H] z - (J[(fun z => z.1 i) | H] z) ^ 2 ∂J) =
    (∫ u, u i ^ 2 ∂μ) - ∫ y, W y at hRisk
  change (∫ y, F y) = _
  rw [hRisk]
  simp_rw [hPoint]
  have hXI : Integrable X := hX
  have hXVal : (∫ y, X y) = g * ∫ u, u i ^ 2 ∂μ := hCross
  rw [integral_div, integral_sub hXI (hW.const_mul g), integral_const_mul, hXVal]
  field_simp [hg.ne']
  <;> ring

/-- On the actual diagonal likelihood experiment the derivative of mutual
information in a positive SNR coordinate is half its normalized posterior
variance, with expectation taken under the observation law. -/
theorem hasDerivAt_diagonalGaussian_jointInformation {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hCoord : ∀ j : Fin d, MemLp (fun u : Fin d → ℝ => u j) 2 μ) {a : ℝ}
    (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ)
    (γ : Fin d → ℝ) (i : Fin d) (hi : 0 < γ i) :
    let J := gaussianObservationJoint μ (diagonalGaussianDrift γ) 1
    let H := MeasurableSpace.comap (Prod.snd : (Fin d → ℝ) × (Fin d → ℝ) → _) inferInstance
    HasDerivAt (fun r =>
      let J' := gaussianObservationJoint μ (diagonalGaussianDrift (Function.update γ i r)) 1
      (klDiv J' (μ.prod J'.snd)).toReal)
      ((∫ p, (J[(fun p => (p.1 i) ^ 2) | H] p - (J[(fun p => p.1 i) | H] p) ^ 2) ∂J) / 2) (γ i) := by
  intro J H
  let P (r : ℝ) := gaussianObservationEvidence μ (diagonalGaussianDrift (Function.update γ i r)) 1
  let F (r : ℝ) (y : Fin d → ℝ) := -(P r y * log (P r y))
  let direct (y : Fin d → ℝ) := -diagonalGaussianEvidenceEntropy_score μ γ y i
  let target (y : Fin d → ℝ) := diagonalGaussianEntropyRiskExpression μ γ y i
  let flux (y : Fin d → ℝ) := diagonalGaussianEntropyFlux μ γ y i
  have hD₂ (r : ℝ) : Integrable (fun u => sqn (diagonalGaussianDrift (Function.update γ i r) u)) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun j _ =>
      ((hCoord j).const_smul (sqrt (Function.update γ i r j))).integrable_sq
  obtain ⟨hScoreInt, hRaw⟩ := hasDerivAt_diagonalGaussian_averagedEvidence_mul_log μ hCoord ha hExp γ i hi
  obtain ⟨hFlux, hTarget⟩ := gaussianDiagonalEntropyFlux_and_risk_integrable μ hCoord ha hExp γ i hi
  have hRaw' : HasDerivAt (fun r => ∫ y, F r y) (∫ y, direct y) (γ i) := by
    simp only [F, direct, integral_neg]
    exact hRaw.neg
  have hFactor : -(2 * sqrt (γ i)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (by norm_num) (sqrt_pos.mpr hi).ne')
  have hDirect : Integrable direct := hScoreInt.neg
  have h := hasDerivAt_integral_eq_of_coordinateFlux i hFactor hDirect hTarget hFlux hRaw'
    (fun y => by simpa only [target, direct, flux, Pi.neg_apply, sub_neg_eq_add] using
      hasDerivAt_diagonalGaussianEntropyFlux μ hCoord γ y i hi)
  rw [diagonalGaussianEntropyRiskExpression_integral_eq_half_variance μ hCoord ha hExp γ i hi] at h
  have hEq (r : ℝ) :
      let J' := gaussianObservationJoint μ (diagonalGaussianDrift (Function.update γ i r)) 1
      (klDiv J' (μ.prod J'.snd)).toReal = (∫ y, F r y) - h0 d 1 := by
    simpa only [F, P, integral_neg] using
      gaussianObservation_jointInformation_eq_evidenceEntropy μ
        (diagonalGaussianDrift_measurable (Function.update γ i r)) (hD₂ r) zero_lt_one
  simp_rw [hEq]
  exact h.sub_const _

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
