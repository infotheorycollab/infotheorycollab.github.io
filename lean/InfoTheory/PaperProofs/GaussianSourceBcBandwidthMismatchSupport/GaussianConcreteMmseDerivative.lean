import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalMmseDerivative
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalRisk

/-! The diagonal-coordinate MMSE derivative for the actual Gaussian code. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn)

/-- The integrated likelihood covariance square is exactly the expected
square of the corresponding conditional covariance of the actual code. -/
theorem dualSnrDiagonal_integral_covarianceSquare {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (γ : Fin (k + n) → ℝ) (i j : Fin (k + n)) :
    let ν := code.prob.map (dualSnrDiagonalInput code)
    (∫ y, diagonalGaussianWeightedCovarianceSquare ν (fun u => u j) γ y i) =
      ∫ ω, (dualSnrDiagonalCovariance code γ ω j i) ^ 2 ∂dualSnrMeasure code := by
  intro ν
  let E := Fin (k + n) → ℝ
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let Y := dualSnrDiagonalObservation code γ
  let D := diagonalGaussianDrift γ
  let L := gaussianObservationJoint ν D 1
  let H (y : E) := (gaussianLikelihoodCrossCovariance ν D 1 id id y j i) ^ 2
  let ξ := dualSnrMeasure code
  let F (ω : DualSnrSample code) := (dualSnrDiagonalInput code ω.1, Y ω)
  have hInput := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hInput.aemeasurable).mpr inferInstance
  have hD := diagonalGaussianDrift_measurable γ
  have hY : Measurable Y := (hD.comp (hInput.comp measurable_fst)).add
    ((awgnNoise_append_preserving k n 1).measurable.comp measurable_snd)
  have hF : MeasurePreserving F ξ L :=
    ⟨(hInput.comp measurable_fst).prodMk hY, dualSnrDiagonalObservation_jointLaw code γ⟩
  have hOut : ξ.map Y = L.map Prod.snd := by
    rw [← hF.map_eq, Measure.map_map measurable_snd hF.measurable]
    rfl
  have hPrior (l : Fin (k + n)) : MemLp (fun u : E => u l) 2 ν :=
    (memLp_map_measure_iff (measurable_pi_apply l).aestronglyMeasurable hInput.aemeasurable).2
      (dualSnrDiagonalInput_coord_memLp code l)
  have hMoment : Integrable (fun u => sqn (D u)) ν := by
    unfold sqn
    exact integrable_finsetSum Finset.univ fun l _ => ((hPrior l).const_smul (sqrt (γ l))).integrable_sq
  have hP := gaussianObservationEvidence_measurable ν hD 1
  have hQ (f : E → ℝ) (hf : Measurable f) : Measurable (fun y =>
      ∫ u, f u ∂gaussianObservationPosterior ν D 1 y) := by
    have hEq : (fun y => ∫ u, f u ∂gaussianObservationPosterior ν D 1 y) =
        fun y => (∫ u, f u * GaussianIcWeakGainSumrate.gd 1 (y - D u) ∂ν) /
          gaussianObservationEvidence ν D 1 y :=
      funext (gaussianObservationPosterior_integral_eq_ratio ν hD hMoment zero_lt_one f)
    rw [hEq]
    exact (measurable_diagonalGaussian_likelihoodMoment ν γ (hf.comp measurable_snd)).div hP
  have hH : Measurable H :=
    (((hQ (fun u => u j * u i) ((measurable_pi_apply j).mul (measurable_pi_apply i))).sub
      ((hQ (fun u => u j) (measurable_pi_apply j)).mul
        (hQ (fun u => u i) (measurable_pi_apply i)))).pow_const 2)
  have hObs := gaussianObservationMarginal_hasDens ν hD hMoment zero_lt_one
  have hPos (y : E) := (gaussianObservationEvidence_pos ν hD hMoment zero_lt_one y).le
  have hRep := (dualSnrDiagonalCovariance_ae_eq_likelihood code γ).mono fun ω h =>
    congrArg (fun A => (A j i) ^ 2) h
  calc
    _ = ∫ y, H y ∂L.map Prod.snd := by
      rw [hObs.eq, integral_withDensity_eq_integral_toReal_smul hP.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change diagonalGaussianWeightedCovarianceSquare ν (fun u => u j) γ y i =
        (ENNReal.ofReal (gaussianObservationEvidence ν D 1 y)).toReal * H y
      rw [ENNReal.toReal_ofReal (hPos y)]
      rfl
    _ = ∫ ω, H (Y ω) ∂ξ := by
      rw [← hOut, integral_map hY.aemeasurable hH.aestronglyMeasurable]
    _ = _ := integral_congr_ae (hRep.mono fun _ h => h.symm)

/-- For an actual clipped Gaussian code, the averaged diagonal posterior
variance of coordinate j has the negative expected covariance square as its
derivative in any positive coordinate i. -/
theorem hasDerivAt_dualSnrDiagonal_expectedVariance {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    (γ : Fin (k + n) → ℝ) (i j : Fin (k + n)) (hi : 0 < γ i) :
    HasDerivAt
      (fun r => ∫ ω, dualSnrDiagonalCovariance code (Function.update γ i r) ω j j ∂dualSnrMeasure code)
      (-(∫ ω, (dualSnrDiagonalCovariance code γ ω j i) ^ 2 ∂dualSnrMeasure code)) (γ i) := by
  let E := Fin (k + n) → ℝ
  let ν := code.prob.map (dualSnrDiagonalInput code)
  have hInput := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hInput.aemeasurable).mpr inferInstance
  have hPrior (l : Fin (k + n)) : MemLp (fun u : E => u l) 2 ν :=
    (memLp_map_measure_iff (measurable_pi_apply l).aestronglyMeasurable hInput.aemeasurable).2
      (dualSnrDiagonalInput_coord_memLp code l)
  obtain ⟨a, ha, hExp⟩ := dualSnrDiagonalPrior_exp_energy_integrable code hP hN hρ
  have h := hasDerivAt_diagonalGaussian_expectedVariance_covarianceSquare ν hPrior ha hExp γ i j hi
  have hCov := dualSnrDiagonal_integral_covarianceSquare code γ i j
  rw [hCov] at h
  convert h using 1
  funext r
  exact dualSnrDiagonalCovariance_integral_diag_eq_observationVariance code (Function.update γ i r) j

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
