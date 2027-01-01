import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservationInformation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianCodeLaw
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservationCapacity

/-! Information and entropy for scaled physical receiver outputs. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn out H h0 noise_scale)

/-- The joint law of the source and the scaled input to a physical decoder. -/
def JsccCode.receiverJointLaw {K : ℕ} {P : ℝ} {N : Fin K → ℝ} {k n : ℕ}
    (code : JsccCode K P N k n) (j : Fin K) (a : ℝ) : Measure ((Fin k → ℝ) × (Fin n → ℝ)) :=
  code.prob.map (fun ω => (code.S ω, a • (code.X ω + code.Z j ω)))

/-- The law of the source and normalized encoder output. -/
def JsccCode.scaledSourceInputLaw {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (a : ℝ) : Measure ((Fin k → ℝ) × (Fin n → ℝ)) :=
  code.prob.map (fun ω => (code.S ω, a • code.X ω))

/-- Each scaled decoder input is the output of the usual additive Gaussian
channel with scaled noise, jointly with the original source and encoder. -/
theorem JsccCode.receiverJointLaw_eq_gaussianObservation {K k n : ℕ} {P : ℝ}
    {N : Fin K → ℝ} (code : JsccCode K P N k n) (j : Fin K) (a : ℝ) (hN : 0 ≤ N j) :
    let ρ := code.scaledSourceInputLaw a
    let J := gaussianObservationJoint ρ Prod.snd (a ^ 2 * N j)
    J.map (fun p => (p.1.1, p.2)) = code.receiverJointLaw j a := by
  intro ρ J
  let X (ω : code.Ω) := (code.S ω, a • code.X ω)
  let Z (ω : code.Ω) := a • code.Z j ω
  let W := awgnNoise n (a ^ 2 * N j)
  have hX : Measurable X := code.S_meas.prodMk (code.X_meas.const_smul a)
  have hZ : Measurable Z := (code.Z_meas j).const_smul a
  have hZn : Measure.map Z code.prob = W := by
    change Measure.map ((fun z : Fin n → ℝ => a • z) ∘ code.Z j) code.prob = W
    rw [← Measure.map_map (by fun_prop) (code.Z_meas j), code.Z_law, noise_scale a hN]
  have hIndep : IndepFun X Z code.prob := (code.indep_Z j).comp
    (measurable_fst.prodMk (measurable_snd.const_smul a)) (measurable_const_smul _)
  have hTogether : MeasurePreserving (fun ω => (X ω, Z ω)) code.prob (ρ.prod W) := by
    refine ⟨hX.prodMk hZ, ?_⟩
    rw [hIndep.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable, hZn] <;> rfl
  let f (p : ((Fin k → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) := (p.1, p.1.2 + p.2)
  let g (p : ((Fin k → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) := (p.1.1, p.2)
  have hf : Measurable f := measurable_fst.prodMk ((measurable_snd.comp measurable_fst).add measurable_snd)
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  change ((ρ.prod W).map f).map g = code.receiverJointLaw j a
  rw [← hTogether.map_eq, Measure.map_map hf hTogether.measurable, Measure.map_map hg (hf.comp hTogether.measurable)]
  unfold JsccCode.receiverJointLaw
  congr 1
  funext ω
  simp [f, g, X, Z, smul_add]

/-- The source information in a scaled decoder input is at most the
output entropy above the Gaussian noise entropy. -/
theorem JsccCode.receiverInformation_le_entropyDiff {K k n : ℕ} {P : ℝ}
    {N : Fin K → ℝ} (code : JsccCode K P N k n) (j : Fin K)
    (hN : 0 < N j) {a : ℝ} (ha : a ≠ 0) :
    let ρ := code.scaledSourceInputLaw a
    let ν := ρ.map Prod.snd
    let W := code.receiverJointLaw j a
    let I := klDiv W ((awgnNoise k 1).prod (W.map Prod.snd))
    I ≠ ∞ ∧ I.toReal ≤ H ν (a ^ 2 * N j) - h0 n (a ^ 2 * N j) := by
  intro ρ ν
  let N' := a ^ 2 * N j
  let J := gaussianObservationJoint ρ Prod.snd N'
  let W := code.receiverJointLaw j a
  let X (ω : code.Ω) := (code.S ω, a • code.X ω)
  let g (p : ((Fin k → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)) := (p.1.1, p.2)
  have hg : Measurable g := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hX : Measurable X := code.S_meas.prodMk (code.X_meas.const_smul a)
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hN' : 0 < N' := mul_pos (sq_pos_of_ne_zero ha) hN
  have hDrift : Integrable (fun p : (Fin k → ℝ) × (Fin n → ℝ) => sqn p.2) ρ := by
    have hMeas : Measurable (fun p : (Fin k → ℝ) × (Fin n → ℝ) => sqn p.2) :=
      GaussianIcWeakGainSumrate.measurable_sqn.comp measurable_snd
    change Integrable (fun p : (Fin k → ℝ) × (Fin n → ℝ) => sqn p.2) (code.prob.map X)
    rw [integrable_map_measure hMeas.aestronglyMeasurable hX.aemeasurable]
    change Integrable (fun ω => vecNormSq (a • code.X ω)) code.prob
    simp_rw [vecNormSq_smul]
    exact code.X_sq_int.const_mul _
  have hShift : Measurable
      (fun p : ((Fin k → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) => (p.1, p.1.2 + p.2)) :=
    measurable_fst.prodMk ((measurable_snd.comp measurable_fst).add measurable_snd)
  letI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hShift.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (J.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hInfo := gaussianObservation_jointInformation_eq_entropyDiff ρ measurable_snd hDrift hN'
  have hJ : J.map g = W := code.receiverJointLaw_eq_gaussianObservation j a hN.le
  have hWout : W.map Prod.snd = J.map Prod.snd := by
    rw [← hJ, Measure.map_map measurable_snd hg]
    rfl
  have hSource : ρ.map Prod.fst = awgnNoise k 1 := by
    change (code.prob.map X).map Prod.fst = awgnNoise k 1
    rw [Measure.map_map measurable_fst hX]
    exact code.S_law
  have hProd : (ρ.prod (J.map Prod.snd)).map g = (awgnNoise k 1).prod (W.map Prod.snd) := by
    have hPS : MeasurePreserving Prod.fst ρ (awgnNoise k 1) := ⟨measurable_fst, hSource⟩
    rw [hWout]
    exact (hPS.prod (MeasurePreserving.id (J.map Prod.snd))).map_eq
  have hDpi := klDiv_map_le J (ρ.prod (J.map Prod.snd)) hg
  rw [hJ, hProd] at hDpi
  exact ⟨(hDpi.trans_lt hInfo.1.lt_top).ne, (ENNReal.toReal_mono hInfo.1 hDpi).trans_eq hInfo.2⟩

/-- Capacity bounds the actual source information in a scaled decoder
input, by data processing from the latent encoder and maximum entropy. -/
theorem JsccCode.receiverInformation_le_capacity {K k n : ℕ} {P : ℝ}
    {N : Fin K → ℝ} (code : JsccCode K P N k n) (hn : 0 < n) (hP : 0 ≤ P) (j : Fin K)
    (hN : 0 < N j) {a : ℝ} (ha : a ≠ 0) :
    let W := code.receiverJointLaw j a
    let I := klDiv W ((awgnNoise k 1).prod (W.map Prod.snd))
    I ≠ ∞ ∧ I.toReal ≤ (n : ℝ) / 2 * Real.log (1 + P / N j) := by
  intro W I
  let ρ := code.scaledSourceInputLaw a
  let X (ω : code.Ω) := a • code.X ω
  let ν := ρ.map Prod.snd
  let N' := a ^ 2 * N j
  let P' := a ^ 2 * P
  have hX : Measurable X := code.X_meas.const_smul a
  have hData : Measurable (fun ω => (code.S ω, X ω)) := code.S_meas.prodMk hX
  have hν : ν = code.prob.map X := by
    change (code.prob.map (fun ω => (code.S ω, X ω))).map Prod.snd = _
    rw [Measure.map_map measurable_snd hData]
    rfl
  haveI : IsProbabilityMeasure ν := by
    rw [hν]
    exact (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hN' : 0 < N' := mul_pos (sq_pos_of_ne_zero ha) hN
  have hP' : 0 ≤ P' := mul_nonneg (sq_nonneg _) hP
  have hNorm : Integrable (fun ω => sqn (X ω)) code.prob := by
    change Integrable (fun ω => vecNormSq (a • code.X ω)) code.prob
    simp_rw [vecNormSq_smul]
    exact code.X_sq_int.const_mul _
  have hInt : Integrable sqn ν := by
    rw [hν, integrable_map_measure GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable hX.aemeasurable]
    exact hNorm
  have hPower : (∫ ω, vecNormSq (code.X ω) ∂code.prob) ≤ (n : ℝ) * P := by
    have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    exact (div_le_iff₀ hn₀).mp code.power_le |>.trans_eq (mul_comm _ _)
  have hBudget : (∫ x, sqn x ∂ν) ≤ (n : ℝ) * P' := by
    rw [hν, integral_map hX.aemeasurable GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable]
    change (∫ ω, vecNormSq (a • code.X ω) ∂code.prob) ≤ (n : ℝ) * P'
    simp_rw [vecNormSq_smul]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hPower (sq_nonneg _)).trans_eq (by dsimp only [P']; ring)
  have hCap := gaussianObservation_jointInformation_le_capacity ν measurable_id hInt hP' hN' hBudget
  have hLatent := gaussianObservation_jointInformation_eq_entropyDiff ν measurable_id hInt hN'
  have hCapEntropy : H ν N' - h0 n N' ≤ (n : ℝ) / 2 * Real.log (1 + P' / N') := by
    simpa only [Measure.map_id] using hLatent.2.symm.trans_le hCap.2
  obtain ⟨hFin, hInfo⟩ := code.receiverInformation_le_entropyDiff j hN ha
  change I ≠ ∞ at hFin
  change I.toReal ≤ H ν N' - h0 n N' at hInfo
  refine ⟨hFin, hInfo.trans (hCapEntropy.trans_eq ?_)⟩
  have hRatio : P' / N' = P / N j := by
    dsimp only [N', P']
    field_simp [ha, hN.ne'] <;> ring
  rw [hRatio]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
