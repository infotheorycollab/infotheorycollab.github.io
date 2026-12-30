import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianWeakLaw
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLinearRisk

/-! Source estimation at the physical weak-receiver SNR. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The receiver-2 decoder refined with `T_t` bounds the actual source MMSE
at the canonical weak receiver SNR by `D₂ / (1+t D₂)`. -/
theorem dualSnrSourceMmse_weak_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k)
    (hP : 0 < P) (hN1 : 0 < N1) (hN12 : N1 < N2) {t : ℝ} (ht : 0 ≤ t) :
    let w := wParam P N1 N2
    let D := code.distortion 1
    (∫ ω, (dualSnrSourceCovariance code t w ω).trace ∂(dualSnrMeasure code)) / (k : ℝ) ≤
      D / (1 + t * D) := by
  intro w D
  let μ := dualSnrMeasure code
  let H := dualSnrSigma code t w
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let Pairs := (Fin k → ℝ) × (Fin n → ℝ)
  let scale := Real.sqrt (N2 - N1)
  let S (ω : DualSnrSample code) := code.S ω.1
  let V (ω : DualSnrSample code) := ω.2.1
  let Y (ω : code.Ω) := code.X ω + code.Z 1 ω
  let U (ω : DualSnrSample code) := code.g 1 (Y ω.1)
  let F (p : Pairs) : Fin k → ℝ :=
    (1 + t * D)⁻¹ • code.g 1 (scale • p.2) + (Real.sqrt t * D / (1 + t * D)) • p.1
  let R₁ (ω : DualSnrSample code) : Pairs × Pairs :=
    ((S ω, code.X ω.1), dualSnrObservation (code := code) t w ω)
  let R₂ (ω : DualSnrSample code) : Pairs × Pairs :=
    ((S ω, code.X ω.1), ((dualSnrObservation (code := code) t w ω).1, scale⁻¹ • Y ω.1))
  have hLaw : Measure.map R₁ μ = Measure.map R₂ μ :=
    dualSnrWeakObservation_eq_scaledReceiverLaw code hP hN1 hN12 t
  have hS : Measurable S := code.S_meas.comp measurable_fst
  have hY : Measurable Y := code.X_meas.add (code.Z_meas 1)
  have hU : Measurable U := (code.g_meas 1).comp (hY.comp measurable_fst)
  have hR₁ : Measurable R₁ := (hS.prodMk (code.X_meas.comp measurable_fst)).prodMk
    (dualSnrObservation_measurable code t w)
  have hR₂ : Measurable R₂ := (hS.prodMk (code.X_meas.comp measurable_fst)).prodMk
    ((measurable_fst.comp (dualSnrObservation_measurable code t w)).prodMk
      ((hY.comp measurable_fst).const_smul scale⁻¹))
  have hF : Measurable F :=
    (((code.g_meas 1).comp (measurable_snd.const_smul scale)).const_smul (1 + t * D)⁻¹).add
      (measurable_fst.const_smul (Real.sqrt t * D / (1 + t * D)))
  have hFPhysical (ω : DualSnrSample code) : F (R₂ ω).2 =
      (1 + t * D)⁻¹ • U ω + (Real.sqrt t * D / (1 + t * D)) • (Real.sqrt t • S ω + V ω) := by
    have hScale := (Real.sqrt_pos.mpr (sub_pos.mpr hN12)).ne'
    change (1 + t * D)⁻¹ • code.g 1 (scale • (scale⁻¹ • Y ω.1)) + _ = _
    rw [smul_smul, mul_inv_cancel₀ hScale, one_smul] <;> rfl
  have hTransfer {f : Pairs × Pairs → ℝ} (hf : Measurable f) :
      (∫ ω, f (R₁ ω) ∂μ) = ∫ ω, f (R₂ ω) ∂μ := by
    rw [← integral_map hR₁.aemeasurable hf.aestronglyMeasurable, hLaw,
      integral_map hR₂.aemeasurable hf.aestronglyMeasurable]
  have hTransferInt {f : Pairs × Pairs → ℝ} (hf : Measurable f) :
      Integrable (f ∘ R₁) μ ↔ Integrable (f ∘ R₂) μ := by
    rw [← integrable_map_measure hf.aestronglyMeasurable hR₁.aemeasurable, hLaw,
      integrable_map_measure hf.aestronglyMeasurable hR₂.aemeasurable]
  have hDist : Integrable (fun ω => vecNormSq (S ω - U ω)) μ :=
    (dualSnrMeasure_preserving_fst code).integrable_comp_of_integrable (code.dist_sq_int 1)
  have hDistEq : (∫ ω, vecNormSq (S ω - U ω) ∂μ) / (k : ℝ) = D := by
    let loss (ω : code.Ω) := vecNormSq (code.S ω - code.g 1 (Y ω))
    have hMeas : Measurable loss := measurable_vecNormSq.comp
      (code.S_meas.sub ((code.g_meas 1).comp hY))
    have hMP := dualSnrMeasure_preserving_fst code
    change (∫ ω, loss ω.1 ∂μ) / (k : ℝ) = (∫ x, loss x ∂code.prob) / (k : ℝ)
    rw [← integral_map hMP.measurable.aemeasurable hMeas.aestronglyMeasurable, hMP.map_eq]
  have hVMeas : Measurable V := measurable_fst.comp measurable_snd
  have hVLaw : MeasurePreserving V μ (awgnNoise k 1) :=
    MeasureTheory.measurePreserving_fst.comp (MeasureTheory.measurePreserving_snd (μ := code.prob))
  have hVInt (i : Fin k) : Integrable (fun ω => (V ω i) ^ 2) μ :=
    hVLaw.integrable_comp_of_integrable (Bridge.integrable_sq_coord_awgnNoise 1 i)
  have hV2 : Integrable (fun ω => vecNormSq (V ω)) μ := by
    unfold vecNormSq
    exact integrable_finsetSum (μ := μ) Finset.univ fun i _ => hVInt i
  have hVPush {f : (Fin k → ℝ) → ℝ} (hf : Measurable f) :
      (∫ ω, f (V ω) ∂μ) = ∫ z, f z ∂(awgnNoise k 1) := by
    rw [← hVLaw.map_eq, integral_map hVLaw.measurable.aemeasurable hf.aestronglyMeasurable]
  have hVMean (i : Fin k) : (∫ ω, V ω i ∂μ) = 0 :=
    (hVPush (measurable_pi_apply i)).trans (awgnNoise_integral_coord 1 i)
  have hVEnergy : (∫ ω, vecNormSq (V ω) ∂μ) = (k : ℝ) := by
    unfold vecNormSq
    rw [integral_finsetSum Finset.univ (fun i _ => hVInt i)]
    calc
      _ = ∑ _ : Fin k, (1 : ℝ) := Finset.sum_congr rfl fun i _ =>
        (hVPush ((measurable_pi_apply i).pow_const 2)).trans
          (Bridge.integral_sq_coord_awgnNoise zero_le_one i)
      _ = _ := by simp
  have hIndep : IndepFun (fun ω => S ω - U ω) V μ :=
    (dualSnr_noises_independent_of_code code).comp
      (code.S_meas.sub ((code.g_meas 1).comp hY)) measurable_fst
  have hPhysicalRisk := integral_sourceEstimator_linearRefinement hk hS hU hVMeas hDist hV2
    hIndep hVMean hVEnergy ht hDistEq
  simp_rw [← hFPhysical] at hPhysicalRisk
  have hRiskEq : (∫ ω, vecNormSq (S ω - F (R₁ ω).2) ∂μ) =
      ∫ ω, vecNormSq (S ω - F (R₂ ω).2) ∂μ :=
    hTransfer (measurable_vecNormSq.comp ((measurable_fst.comp measurable_fst).sub
      (hF.comp measurable_snd)))
  have hSLp (i : Fin k) : MemLp (fun ω => S ω i) 2 μ :=
    (memLp_coord_of_integrable_vecNormSq code.S_meas code.S_sq_int i).comp_measurePreserving
      (dualSnrMeasure_preserving_fst code)
  have hULp (i : Fin k) : MemLp (fun ω => U ω i) 2 μ := by
    have hDiff := memLp_coord_of_integrable_vecNormSq (hS.sub hU) hDist i
    have hDiff' := (hSLp i).sub hDiff
    change MemLp (fun ω => S ω i - (S ω i - U ω i)) 2 μ at hDiff'
    simpa only [sub_sub_cancel] using hDiff'
  have hVLp (i : Fin k) : MemLp (fun ω => V ω i) 2 μ :=
    memLp_coord_of_integrable_vecNormSq hVMeas hV2 i
  have hEstimatePhysical (i : Fin k) : MemLp (fun ω => F (R₂ ω).2 i) 2 μ := by
    simp_rw [hFPhysical]
    exact ((hULp i).const_smul (1 + t * D)⁻¹).add
      ((((hSLp i).const_smul (Real.sqrt t)).add (hVLp i)).const_smul (Real.sqrt t * D / (1 + t * D)))
  have hEta (i : Fin k) : MemLp (fun ω => F (R₁ ω).2 i) 2 μ := by
    apply (memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp
      (hF.comp (measurable_snd.comp hR₁))).aestronglyMeasurable).mpr
    exact (hTransferInt (((measurable_pi_apply i).comp (hF.comp measurable_snd)).pow_const 2)).mpr
      (hEstimatePhysical i).integrable_sq
  have hObsH : @Measurable (DualSnrSample code) Pairs H inferInstance
      (dualSnrObservation (code := code) t w) := Measurable.of_comap_le le_rfl
  have hEtaMeas (i : Fin k) : StronglyMeasurable[H] (fun ω => F (R₁ ω).2 i) :=
    ((measurable_pi_apply i).comp (hF.comp hObsH)).stronglyMeasurable
  have hTrace := conditionalTrace_integral_le_estimatorMse (dualSnrSigma_le code t w)
    hSLp hEta hEtaMeas
  rw [← hPhysicalRisk, ← hRiskEq]
  exact div_le_div_of_nonneg_right hTrace (Nat.cast_nonneg k)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
