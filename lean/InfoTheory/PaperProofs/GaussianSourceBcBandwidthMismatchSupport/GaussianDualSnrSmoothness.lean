import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorPolynomialSmoothness
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalRegularityTransfer

/-! Smoothness of the actual source and channel MMSE on the positive SNR quadrant. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set Real MvPolynomial
open scoped ContDiff

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd sqn)

private theorem gaussianDiagonal_expectedVariance_contDiffOn {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hPrior : ∀ l : Fin d, MemLp (fun u : Fin d → ℝ => u l) 2 μ)
    {a : ℝ} (ha : 0 < a) (hExp : Integrable (fun u => exp (a * sqn u)) μ) (j : Fin d) :
    ContDiffOn ℝ ∞ (fun γ : Fin d → ℝ =>
      let J := gaussianObservationJoint μ (diagonalGaussianDrift γ) 1
      let H := MeasurableSpace.comap (Prod.snd : (Fin d → ℝ) × (Fin d → ℝ) → _) inferInstance
      ∫ p, (J[(fun p => (p.1 j) ^ 2) | H] p - (J[(fun p => p.1 j) | H] p) ^ 2) ∂J)
      {γ | ∀ i, 0 < γ i} := by
  let S := {γ : Fin d → ℝ | ∀ i, 0 < γ i}
  let c (γ : Fin d → ℝ) (i : Fin d) := sqrt (γ i)
  let p : MvPolynomial (GaussianPosteriorVariable d) ℝ := X (.moment (Pi.single j 1)) ^ 2
  have hc : ContDiffOn ℝ ∞ c S := by
    apply contDiffOn_pi.mpr
    intro i
    exact (contDiff_apply ℝ (fun _ : Fin d => ℝ) i).contDiffOn.sqrt fun γ hγ => (hγ i).ne'
  have hSmooth := (contDiff_gaussianAmplitudeAveragedPolynomial μ hPrior ha hExp p).comp_contDiffOn hc
  have hConst : ContDiffOn ℝ ∞ (fun _ : Fin d → ℝ => ∫ u, (u j) ^ 2 ∂μ) S := contDiffOn_const
  refine (hConst.sub hSmooth).congr (fun γ _ => ?_)
  let D := diagonalGaussianDrift γ
  have hD := diagonalGaussianDrift_measurable γ
  have hD₂ : Integrable (fun u => sqn (D u)) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun i _ => ((hPrior i).const_smul (sqrt (γ i))).integrable_sq
  have hEq := gaussianObservation_expectedVariance_eq_weightedMoments μ hD hD₂ zero_lt_one
    (measurable_pi_apply j) (hPrior j)
  refine hEq.trans ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  let q := gaussianObservationPosterior μ D 1 y
  let P := gaussianObservationEvidence μ D 1 y
  let M := ∫ u, u j * gd 1 (y - D u) ∂μ
  change M ^ 2 / P = gaussianAmplitudeWeightedPolynomial μ p (c γ) y
  have hP : 0 < P := gaussianObservationEvidence_pos μ hD hD₂ zero_lt_one y
  have hTilt : (∫ u, u j ∂q) = M / P :=
    gaussianObservationPosterior_integral_eq_ratio μ hD hD₂ zero_lt_one (fun u => u j) y
  unfold gaussianAmplitudeWeightedPolynomial p
  rw [map_pow, eval_X]
  change M ^ 2 / P = P * (∫ u, gaussianInputMonomial (Pi.single j 1) u ∂q) ^ 2
  simp_rw [gaussianInputMonomial_single, pow_one, hTilt]
  field_simp [hP.ne']
  <;> ring

/-- Lemma 1(2), smoothness of both actual normalized MMSE functions on the
positive two-SNR quadrant for a radially bounded Gaussian code. -/
theorem dualSnrMmse_contDiffOn {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => dualSnrSourceMmse code p.1 p.2) (Ioi 0 ×ˢ Ioi 0) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => dualSnrChannelMmse code p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  let ν := code.prob.map (dualSnrDiagonalInput code)
  have hInput := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hInput.aemeasurable).mpr inferInstance
  have hPrior (i : Fin (k + n)) : MemLp (fun x : Fin (k + n) → ℝ => x i) 2 ν :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hInput.aemeasurable).2
      (dualSnrDiagonalInput_coord_memLp code i)
  obtain ⟨a, ha, hExp⟩ := dualSnrDiagonalPrior_exp_energy_integrable code hP hN hρ
  refine dualSnrMmse_contDiffOn_of_diagonal code hρ fun i => ?_
  exact (gaussianDiagonal_expectedVariance_contDiffOn ν hPrior ha hExp i).congr
    (fun γ _ => dualSnrDiagonalCovariance_integral_diag_eq_observationVariance code γ i)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
