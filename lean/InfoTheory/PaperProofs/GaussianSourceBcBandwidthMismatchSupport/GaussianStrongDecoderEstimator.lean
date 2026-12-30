import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLinearRisk
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorTowers
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.DensityDivergence

/-! Linear source estimation from the strong decoder and the auxiliary source observation. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (noise_sqn noise_second)

/-- Refining the actual strong decoder with T_t bounds the expected trace
of the strong posterior by the per-source distortion D₁ / (1+t D₁). -/
theorem dualSnrStrongPosteriorMmse_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k)
    (hP : 0 < P) (hN1 : 0 < N1) {t : ℝ} (ht : 0 ≤ t) :
    let D := code.distortion 0
    (∫ ω, (dualSnrStrongPosteriorCovariance code t ω).trace ∂dualSnrMeasure code) / (k : ℝ) ≤
      D / (1 + t * D) := by
  intro D
  letI : MeasurableSpace (StrongSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω (Fin k → ℝ) code.mΩ inferInstance
  let μ := code.prob.prod (awgnNoise k 1)
  let Obs := strongSnrObservation code t
  let H := MeasurableSpace.comap Obs inferInstance
  letI : MeasurableSpace (StrongSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω (Fin k → ℝ) code.mΩ inferInstance
  let scale := Real.sqrt (P + N1)
  let S (ω : StrongSnrSample code) := code.S ω.1
  let V (ω : StrongSnrSample code) := ω.2
  let Y (ω : code.Ω) := code.X ω + code.Z 0 ω
  let U (ω : StrongSnrSample code) := code.g 0 (Y ω.1)
  let F (p : (Fin k → ℝ) × (Fin n → ℝ)) : Fin k → ℝ :=
    (1 + t * D)⁻¹ • code.g 0 (scale • p.2) + (Real.sqrt t * D / (1 + t * D)) • p.1
  have hObs := strongSnrObservation_measurable code t
  have hH := hObs.comap_le
  have hS : Measurable S := code.S_meas.comp measurable_fst
  have hV : Measurable V := measurable_snd
  have hY : Measurable Y := code.X_meas.add (code.Z_meas 0)
  have hU : Measurable U := ((code.g_meas 0).comp hY).comp measurable_fst
  have hF : Measurable F :=
    (((code.g_meas 0).comp (measurable_snd.const_smul scale)).const_smul (1 + t * D)⁻¹).add
      (measurable_fst.const_smul (Real.sqrt t * D / (1 + t * D)))
  have hPhysical (ω : StrongSnrSample code) : F (Obs ω) =
      (1 + t * D)⁻¹ • U ω + (Real.sqrt t * D / (1 + t * D)) • (Real.sqrt t • S ω + V ω) := by
    have hScale : scale ≠ 0 := (Real.sqrt_pos.mpr (add_pos hP hN1)).ne'
    have hYEq : scale • (Obs ω).2 = Y ω.1 := by
      ext j
      change scale * ((code.X ω.1 j + code.Z 0 ω.1 j) / scale) = _
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hScale]
      rfl
    change (1 + t * D)⁻¹ • code.g 0 (scale • (Obs ω).2) + _ = _
    rw [hYEq]
    rfl
  have hFst : MeasurePreserving Prod.fst μ code.prob := measurePreserving_fst
  have hSnd : MeasurePreserving Prod.snd μ (awgnNoise k 1) := measurePreserving_snd
  have hDist : Integrable (fun ω => vecNormSq (S ω - U ω)) μ :=
    hFst.integrable_comp_of_integrable (code.dist_sq_int 0)
  have hDistEq : (∫ ω, vecNormSq (S ω - U ω) ∂μ) / (k : ℝ) = D := by
    let loss (ω : code.Ω) := vecNormSq (code.S ω - code.g 0 (Y ω))
    have hLoss : Measurable loss := measurable_vecNormSq.comp (code.S_meas.sub ((code.g_meas 0).comp hY))
    change (∫ ω, loss ω.1 ∂μ) / (k : ℝ) = (∫ x, loss x ∂code.prob) / (k : ℝ)
    rw [← integral_map hFst.measurable.aemeasurable hLoss.aestronglyMeasurable, hFst.map_eq]
  have hV₂ : Integrable (fun ω => vecNormSq (V ω)) μ := hSnd.integrable_comp_of_integrable (noise_sqn 1)
  have hVMean (i : Fin k) : (∫ ω, V ω i ∂μ) = 0 := by
    change (∫ ω, ω.2 i ∂μ) = _
    rw [← integral_map hSnd.aemeasurable (measurable_pi_apply i).aestronglyMeasurable, hSnd.map_eq]
    exact awgnNoise_integral_coord 1 i
  have hVEnergy : (∫ ω, vecNormSq (V ω) ∂μ) = (k : ℝ) := by
    change (∫ ω, vecNormSq ω.2 ∂μ) = _
    rw [← integral_map hSnd.aemeasurable measurable_vecNormSq.aestronglyMeasurable, hSnd.map_eq]
    simpa [vecNormSq, GaussianIcWeakGainSumrate.sqn] using (noise_second (n := k) zero_le_one)
  have hIndep : IndepFun (fun ω => S ω - U ω) V μ :=
    indepFun_prod (code.S_meas.sub ((code.g_meas 0).comp hY)) measurable_id
  have hRisk := integral_sourceEstimator_linearRefinement hk hS hU hV hDist hV₂
    hIndep hVMean hVEnergy ht hDistEq
  simp_rw [← hPhysical] at hRisk
  have hSLp (i : Fin k) : MemLp (fun ω => S ω i) 2 μ :=
    (memLp_coord_of_integrable_vecNormSq code.S_meas code.S_sq_int i).comp_measurePreserving hFst
  have hULp (i : Fin k) : MemLp (fun ω => U ω i) 2 μ := by
    have h := (hSLp i).sub (memLp_coord_of_integrable_vecNormSq (hS.sub hU) hDist i)
    change MemLp (fun ω => S ω i - (S ω i - U ω i)) 2 μ at h
    simpa only [sub_sub_cancel] using h
  have hVLp (i : Fin k) : MemLp (fun ω => V ω i) 2 μ :=
    memLp_coord_of_integrable_vecNormSq hV hV₂ i
  have hEta (i : Fin k) : MemLp (fun ω => F (Obs ω) i) 2 μ := by
    simp_rw [hPhysical]
    exact ((hULp i).const_smul (1 + t * D)⁻¹).add
      ((((hSLp i).const_smul (Real.sqrt t)).add (hVLp i)).const_smul (Real.sqrt t * D / (1 + t * D)))
  have hObsH : @Measurable (StrongSnrSample code) ((Fin k → ℝ) × (Fin n → ℝ))
      H inferInstance Obs := Measurable.of_comap_le le_rfl
  have hEtaMeas (i : Fin k) : StronglyMeasurable[H] (fun ω => F (Obs ω) i) :=
    ((measurable_pi_apply i).comp (hF.comp hObsH)).stronglyMeasurable
  have hTrace := conditionalTrace_integral_le_estimatorMse hH hSLp hEta hEtaMeas
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let pull (ω : DualSnrSample code) : StrongSnrSample code := (ω.1, ω.2.1)
  have hPull : MeasurePreserving pull (dualSnrMeasure code) μ :=
    measurePreserving_fst.comp (measurePreserving_prodAssoc code.prob (awgnNoise k 1) (awgnNoise n 1)).symm
  have hEntry (i : Fin k) : StronglyMeasurable[H] (fun ω => strongSnrSourceCovariance code t ω i i) := by
    unfold strongSnrSourceCovariance conditionalCrossCovariance
    exact stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp)
  have hTraceMeas : Measurable (fun ω => (strongSnrSourceCovariance code t ω).trace) := by
    unfold Matrix.trace Matrix.diag
    exact Finset.measurable_sum _ fun i _ => ((hEntry i).mono hH).measurable
  change (∫ ω, (strongSnrSourceCovariance code t (pull ω)).trace ∂dualSnrMeasure code) / (k : ℝ) ≤ _
  rw [← integral_map hPull.aemeasurable hTraceMeas.aestronglyMeasurable, hPull.map_eq, ← hRisk]
  exact div_le_div_of_nonneg_right hTrace (Nat.cast_nonneg k)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
