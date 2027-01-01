import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCodeRateDistortion
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEntropyDeficit

/-! The Gaussian rate-distortion lower bound on receiver output entropy. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn out H h0 noise_scale)

/-- The finite-code Gaussian rate-distortion converse and additive-channel
information identity bound distortion by the output entropy deficit. -/
theorem JsccCode.receiverEntropy_sub_noise_ge_rateDistortion {K k n : ℕ} {P : ℝ}
    {N : Fin K → ℝ} (code : JsccCode K P N k n) (hk : 0 < k) (j : Fin K)
    (hN : 0 < N j) {a : ℝ} (ha : a ≠ 0) :
    let ρ := code.scaledSourceInputLaw a
    let ν := ρ.map Prod.snd
    (k : ℝ) / 2 * Real.log (1 / code.distortion j) ≤ H ν (a ^ 2 * N j) - h0 n (a ^ 2 * N j) := by
  obtain ⟨hFin, hBound⟩ := code.receiverInformation_le_entropyDiff j hN ha
  exact ((ENNReal.ofReal_le_iff_le_toReal hFin).mp (code.receiverRateDistortion hk j hN ha)).trans hBound

/-- The actual normalized strong output satisfies the relative-entropy and
energy bound preceding the weighted identity in Theorem 1(a). -/
theorem dualSnrStrongOutput_relativeEntropy_add_energy_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hP : 0 < P) (hN1 : 0 < N1) :
    let μ := dualSnrMeasure code
    let G := dualSnrStrongOutput (code := code)
    let ν := μ.map G
    let b := (n : ℝ) / (k : ℝ)
    let p := (∫ ω, vecNormSq (G ω) ∂μ) / (k : ℝ)
    klDiv ν (awgnNoise n 1) ≠ ∞ ∧
      (2 / (k : ℝ)) * (klDiv ν (awgnNoise n 1)).toReal + (b - p) ≤
        deltaExcess (code.distortion 0) (p2pLimit P N1 b) := by
  intro μ G ν b p
  let a := (Real.sqrt (P + N1))⁻¹
  let ρ := code.scaledSourceInputLaw a
  let X (ω : code.Ω) := (code.S ω, a • code.X ω)
  let prior := ρ.map Prod.snd
  let σ := a ^ 2 * noisePair N1 N2 0
  let J := gaussianObservationJoint ρ Prod.snd σ
  have hN : 0 < noisePair N1 N2 0 := by simpa [noisePair] using hN1
  have ha : a ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (add_pos hP hN1)).ne'
  have hσ : 0 < σ := mul_pos (sq_pos_of_ne_zero ha) hN
  have hX : Measurable X := code.S_meas.prodMk (code.X_meas.const_smul a)
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure prior :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hDrift : Integrable sqn prior := by
    change Integrable sqn ((code.prob.map X).map Prod.snd)
    rw [Measure.map_map measurable_snd hX,
      integrable_map_measure GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable
        (measurable_snd.comp hX).aemeasurable]
    change Integrable (fun ω => vecNormSq (a • code.X ω)) code.prob
    simp_rw [vecNormSq_smul]
    exact code.X_sq_int.const_mul _
  let Y (ω : code.Ω) := a • (code.X ω + code.Z 0 ω)
  have hY : Measurable Y := (code.X_meas.add (code.Z_meas 0)).const_smul a
  have hG : G = Y ∘ Prod.fst := by
    funext ω i
    change (code.X ω.1 i + code.Z 0 ω.1 i) / Real.sqrt (P + N1) =
      (Real.sqrt (P + N1))⁻¹ * (code.X ω.1 i + code.Z 0 ω.1 i)
    rw [div_eq_mul_inv, mul_comm]
  have hNu : ν = out prior σ := by
    have hJ : J.map (fun p => (p.1.1, p.2)) = code.receiverJointLaw 0 a :=
      code.receiverJointLaw_eq_gaussianObservation 0 a hN.le
    have hW : (code.receiverJointLaw 0 a).map Prod.snd = code.prob.map Y := by
      rw [JsccCode.receiverJointLaw, Measure.map_map measurable_snd (code.S_meas.prodMk hY)]
      rfl
    change μ.map G = _
    rw [hG, ← Measure.map_map hY measurable_fst, (dualSnrMeasure_preserving_fst code).map_eq,
      ← hW, ← hJ]
    have hRead : Measurable (fun p : ((Fin k → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
        (p.1.1, p.2)) := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map measurable_snd hRead]
    exact gaussianObservationJoint_snd_eq_out ρ measurable_snd σ
  have hEnergy : (∫ ω, vecNormSq (G ω) ∂μ) = ∫ y, sqn y ∂ν := by
    exact (integral_map (by rw [hG]; exact (hY.comp measurable_fst).aemeasurable)
      GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable).symm
  obtain ⟨hFin, hEntropy⟩ := gaussianSmoothed_kl_energy_identity prior hDrift hσ
  rw [← hNu, ← hEnergy] at hEntropy
  refine ⟨by rw [hNu]; exact hFin, ?_⟩
  have hRd := code.receiverEntropy_sub_noise_ge_rateDistortion hk 0 hN ha
  change (k : ℝ) / 2 * Real.log (1 / code.distortion 0) ≤ H prior σ - h0 n σ at hRd
  have hD := code.distortion_pos hk 0 hN
  have hd := p2pLimit_pos (b := b) hP hN1
  have hσEq : σ = N1 / (P + N1) := by
    change ((Real.sqrt (P + N1))⁻¹) ^ 2 * N1 = _
    rw [inv_pow, Real.sq_sqrt (add_pos hP hN1).le, div_eq_mul_inv, mul_comm]
  have hLog : Real.log (p2pLimit P N1 b) = b * Real.log σ := by
    rw [p2pLimit_eq_ratio_rpow hP hN1, Real.log_rpow (div_pos hN1 (add_pos hP hN1)), hσEq]
  have hRhs : deltaExcess (code.distortion 0) (p2pLimit P N1 b) =
      Real.log (code.distortion 0) - b * Real.log σ := by
    unfold deltaExcess
    rw [Real.log_div hD.ne' hd.ne', hLog]
  have hH0 : 2 * (h0 n 1 - h0 n σ) = -(n : ℝ) * Real.log σ := by
    unfold h0
    rw [mul_one, Real.log_mul (by positivity : 2 * Real.pi ≠ 0) hσ.ne']
    ring
  rw [Real.log_div one_ne_zero hD.ne', Real.log_one, zero_sub] at hRd
  have hBound : 2 * (klDiv ν (awgnNoise n 1)).toReal +
      ((n : ℝ) - ∫ ω, vecNormSq (G ω) ∂μ) ≤
        (k : ℝ) * Real.log (code.distortion 0) - (n : ℝ) * Real.log σ := by
    linarith only [hEntropy, hRd, hH0]
  rw [hRhs]
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  dsimp only [p, b]
  have hScaled := div_le_div_of_nonneg_right hBound hk₀.le
  convert hScaled using 1 <;> field_simp [hk₀.ne'] <;> ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
