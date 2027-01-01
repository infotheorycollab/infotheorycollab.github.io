import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservationScaling
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianReceiverInformation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCovarianceIntegrability

/-! The finite-SNR entropy deficit on the actual normalized strong output. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn measurable_sqn)

/-- The normalized strong output and the auxiliary channel observation
have the exact unit-noise additive Gaussian joint law. -/
theorem dualSnrStrongObservationJoint_eq_additiveGaussian {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (s : ℝ) :
    let μ := dualSnrMeasure code
    let G := dualSnrStrongOutput (code := code)
    let ν := μ.map G
    μ.map (fun ω => (G ω, (dualSnrObservation (code := code) 0 s ω).2)) =
      gaussianObservationJoint ν (fun g => sqrt s • g) 1 := by
  intro μ G ν
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let G₀ (ω : code.Ω) : Fin n → ℝ := fun i => (code.X ω i + code.Z 0 ω i) / sqrt (P + N1)
  have hG₀ : Measurable G₀ :=
    measurable_pi_iff.mpr fun i =>
      (((measurable_pi_apply i).comp code.X_meas).add
        ((measurable_pi_apply i).comp (code.Z_meas 0))).div_const _
  have hG : G = G₀ ∘ Prod.fst := rfl
  have hν : code.prob.map G₀ = ν := by
    change _ = μ.map G
    rw [hG, ← Measure.map_map hG₀ measurable_fst, (dualSnrMeasure_preserving_fst code).map_eq]
  have hGMap : MeasurePreserving G₀ code.prob ν := ⟨hG₀, hν⟩
  have hW : MeasurePreserving (Prod.snd : ((Fin k → ℝ) × (Fin n → ℝ)) → _)
      ((awgnNoise k 1).prod (awgnNoise n 1)) (awgnNoise n 1) := measurePreserving_snd
  have hBoth := hGMap.prod hW
  let z (p : (Fin n → ℝ) × (Fin n → ℝ)) := (p.1, sqrt s • p.1 + p.2)
  have hz : Measurable z :=
    measurable_fst.prodMk (((measurable_const_smul (sqrt s)).comp measurable_fst).add measurable_snd)
  unfold gaussianObservationJoint
  rw [← hBoth.map_eq, Measure.map_map hz hBoth.measurable]
  rfl

/-- The finite-SNR information deficit for the actual auxiliary channel
observation is bounded by the strong decoder's excess distortion. -/
theorem dualSnrStrongPath_informationDeficit_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN : 0 < N1) {ρ : ℝ} (hρ : code.IsRadiallyBounded ρ)
    {s : ℝ} (hs : 0 ≤ s) :
    let μ := dualSnrMeasure code
    let G := dualSnrStrongOutput (code := code)
    let ν := μ.map G
    let b := (n : ℝ) / (k : ℝ)
    let J := μ.map (fun ω => (G ω, (dualSnrObservation (code := code) 0 s ω).2))
    let I := klDiv J (ν.prod J.snd)
    I ≠ ∞ ∧ b * log (1 + s) - 2 * I.toReal / (k : ℝ) ≤
      deltaExcess (code.distortion 0) (p2pLimit P N1 b) := by
  intro μ G ν b J I
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  have hG : Measurable G :=
    measurable_pi_iff.mpr fun i =>
      ((((measurable_pi_apply i).comp code.X_meas).add ((measurable_pi_apply i).comp (code.Z_meas 0))).comp
        measurable_fst).div_const _
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hInt : Integrable (fun ω => sqn (G ω)) μ := by
    unfold sqn
    exact integrable_finsetSum _ fun i _ =>
      (dualSnrStrongOutput_coord_memLp_of_radiallyBounded code hρ 2 (by norm_num) i).integrable_sq
  have hνInt : Integrable sqn ν :=
    (integrable_map_measure measurable_sqn.aestronglyMeasurable hG.aemeasurable).mpr hInt
  have hEnergy : (∫ y, sqn y ∂ν) = ∫ ω, vecNormSq (G ω) ∂μ :=
    integral_map hG.aemeasurable measurable_sqn.aestronglyMeasurable
  have hPow : (∫ y, sqn y ∂ν) ≤ (n : ℝ) := by
    rw [hEnergy]
    exact dualSnrStrongOutput_energy_le code hn hP hN
  have hRel := dualSnrStrongOutput_relativeEntropy_add_energy_le code hk hP hN
  have hJ : J = gaussianObservationJoint ν (fun g => sqrt s • g) 1 :=
    dualSnrStrongObservationJoint_eq_additiveGaussian code s
  have hInfo := gaussianPath_unscaledInformation_deficit ν hνInt hPow hRel.1 hs
  dsimp only at hInfo
  rw [← hJ] at hInfo
  change I ≠ ∞ ∧ (n : ℝ) * log (1 + s) - 2 * I.toReal ≤
    2 * (klDiv ν (awgnNoise n 1)).toReal + ((n : ℝ) - ∫ y, sqn y ∂ν) at hInfo
  have h₀ : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨hInfo.1, ?_⟩
  calc
    _ = ((n : ℝ) * log (1 + s) - 2 * I.toReal) / (k : ℝ) := by dsimp [b]; ring
    _ ≤ (2 * (klDiv ν (awgnNoise n 1)).toReal + ((n : ℝ) - ∫ y, sqn y ∂ν)) / (k : ℝ) :=
      div_le_div_of_nonneg_right hInfo.2 h₀.le
    _ = (2 / (k : ℝ)) * (klDiv ν (awgnNoise n 1)).toReal +
        (b - (∫ ω, vecNormSq (G ω) ∂μ) / (k : ℝ)) := by rw [hEnergy]; dsimp [b]; ring
    _ ≤ _ := hRel.2

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
