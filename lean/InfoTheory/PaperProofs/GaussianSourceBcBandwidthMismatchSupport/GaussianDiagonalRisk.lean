import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalPosterior
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianExponentialMoments

/-! Expected conditional variances in the actual diagonal Gaussian model. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn measurable_sqn)

/-- The actual diagonal prior has a positive quadratic exponential moment
when the encoder is radially bounded. -/
theorem dualSnrDiagonalPrior_exp_energy_integrable {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hP : 0 < P) (hN : 0 < N1)
    {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ) :
    ∃ a > 0, Integrable (fun x => exp (a * sqn x)) (code.prob.map (dualSnrDiagonalInput code)) := by
  obtain ⟨a, ha, hInt⟩ := dualSnrInput_exp_joint_energy_integrable code hP hN hρ
  refine ⟨a, ha, ?_⟩
  have hMeas : Measurable (fun x : Fin (k + n) → ℝ => exp (a * sqn x)) :=
    Real.measurable_exp.comp ((measurable_sqn (n := k + n)).const_mul a)
  have hInput := dualSnrDiagonalInput_measurable code
  let f (ω : code.Ω) := exp (a * sqn (dualSnrDiagonalInput code ω))
  rw [integrable_map_measure hMeas.aestronglyMeasurable hInput.aemeasurable]
  change Integrable f code.prob
  have hMP := dualSnrMeasure_preserving_fst code
  have hf : AEStronglyMeasurable f code.prob := (hMeas.comp hInput).aestronglyMeasurable
  apply (hMP.integrable_comp hf).mp
  have hEq (ω : DualSnrSample code) : sqn (dualSnrDiagonalInput code ω.1) =
      vecNormSq (code.S ω.1) + vecNormSq (dualSnrStrongOutput (code := code) ω) := by
    unfold sqn vecNormSq dualSnrDiagonalInput dualSnrStrongOutput
    rw [Fin.sum_univ_add]
    simp
  exact hInt.congr (ae_of_all _ fun ω => by simp [f, Function.comp_def, hEq])

/-- Each expected diagonal covariance entry on the actual code sample is
the expected conditional variance for the corresponding Gaussian
likelihood experiment. -/
theorem dualSnrDiagonalCovariance_integral_diag_eq_observationVariance {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (γ : Fin (k + n) → ℝ) (i : Fin (k + n)) :
    let ν := code.prob.map (dualSnrDiagonalInput code)
    let J := gaussianObservationJoint ν (diagonalGaussianDrift γ) 1
    let H := MeasurableSpace.comap (Prod.snd : (Fin (k + n) → ℝ) × (Fin (k + n) → ℝ) → _) inferInstance
    letI : MeasurableSpace ((Fin (k + n) → ℝ) × (Fin (k + n) → ℝ)) := Prod.instMeasurableSpace
    (∫ ω, dualSnrDiagonalCovariance code γ ω i i ∂dualSnrMeasure code) =
      ∫ p, (J[(fun p => (p.1 i) ^ 2) | H] p - (J[(fun p => p.1 i) | H] p) ^ 2) ∂J := by
  intro ν J H
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  letI : MeasurableSpace ((Fin (k + n) → ℝ) × (Fin (k + n) → ℝ)) := Prod.instMeasurableSpace
  let F (ω : DualSnrSample code) := (dualSnrDiagonalInput code ω.1, dualSnrDiagonalObservation code γ ω)
  have hInput := dualSnrDiagonalInput_measurable code
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hInput.aemeasurable).mpr inferInstance
  have hD := diagonalGaussianDrift_measurable γ
  have hShift : Measurable (fun p : (Fin (k + n) → ℝ) × (Fin (k + n) → ℝ) =>
      (p.1, diagonalGaussianDrift γ p.1 + p.2)) :=
    measurable_fst.prodMk ((hD.comp measurable_fst).add measurable_snd)
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hShift.aemeasurable).mpr inferInstance
  have hObs : Measurable (dualSnrDiagonalObservation code γ) :=
    (hD.comp (hInput.comp measurable_fst)).add ((awgnNoise_append_preserving k n 1).measurable.comp measurable_snd)
  have hF : MeasurePreserving F (dualSnrMeasure code) J :=
    ⟨(hInput.comp measurable_fst).prodMk hObs, dualSnrDiagonalObservation_jointLaw code γ⟩
  have hPrior (i : Fin (k + n)) : MemLp (fun x : Fin (k + n) → ℝ => x i) 2 ν :=
    (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable hInput.aemeasurable).2
      (dualSnrDiagonalInput_coord_memLp code i)
  have hJ : MeasurePreserving Prod.fst J ν := gaussianObservationJoint_fst_preserving ν hD 1
  have hLp (i : Fin (k + n)) : MemLp
      (fun x : (Fin (k + n) → ℝ) × (Fin (k + n) → ℝ) => x.1 i) 2 J :=
    (hPrior i).comp_measurePreserving hJ
  have hH : H ≤ inferInstanceAs (MeasurableSpace ((Fin (k + n) → ℝ) × (Fin (k + n) → ℝ))) :=
    measurable_snd.comap_le
  have hCov := conditionalCrossCovariance_comp hF hH (U := Prod.fst) (V := Prod.fst) hLp hLp
  have hSigma : H.comap F = MeasurableSpace.comap (dualSnrDiagonalObservation code γ) inferInstance := by
    unfold H
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [hSigma] at hCov
  let A := conditionalCrossCovariance J H Prod.fst Prod.fst
  have hVar : Integrable (fun x => A x i i) J := by
    have hSquare : Integrable (fun p => J[(fun p => p.1 i) | H] p * J[(fun p => p.1 i) | H] p) J := by
      simpa only [pow_two] using ((hLp i).condExp (m := H) (by norm_num)).integrable_sq
    exact integrable_condExp.sub hSquare
  calc
    _ = ∫ ω, A (F ω) i i ∂dualSnrMeasure code :=
      integral_congr_ae (hCov.mono fun ω h => congrFun (congrFun h i) i)
    _ = ∫ p, A p i i ∂J := by
      have hMeas : AEStronglyMeasurable (fun p => A p i i) ((dualSnrMeasure code).map F) := by
        rw [hF.map_eq]
        exact hVar.aestronglyMeasurable
      rw [← integral_map hF.measurable.aemeasurable hMeas, hF.map_eq]
    _ = _ := by simp only [A, conditionalCrossCovariance, pow_two, Function.comp_def]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
