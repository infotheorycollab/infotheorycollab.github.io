import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDualSnrSourceInformation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianSideInformation
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianSourceObservationLaw

/-! The AWGN information budget for the source in the actual secondary observation. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- The channel observation carries at most its AWGN information budget
about the original source, with a finite bound for every finite SNR. -/
theorem dualSnrChannelSourceJoint_information_le {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) {s : ℝ} (hs : 0 ≤ s) :
    let J := dualSnrChannelSourceJoint code s
    let b := (n : ℝ) / (k : ℝ)
    klDiv J (J.fst.prod (awgnNoise k 1)) ≤
      ENNReal.ofReal ((k : ℝ) / 2 * log (1 / dFn b (cParam P N1) s)) := by
  intro J b
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let L := dualSnrSourceObservationLaw code 0 s
  let f (p : (Fin k → ℝ) × ((Fin k → ℝ) × (Fin n → ℝ))) := (p.2.2, p.1)
  have hf : Measurable f := (measurable_snd.comp measurable_snd).prodMk measurable_fst
  have hObs := dualSnrObservation_measurable code 0 s
  have hSource : Measurable (fun ω : DualSnrSample code => code.S ω.1) :=
    code.S_meas.comp measurable_fst
  have hJ : L.map f = J := by
    unfold L dualSnrSourceObservationLaw J dualSnrChannelSourceJoint
    rw [Measure.map_map hf (hSource.prodMk hObs)]
    rfl
  have hL : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff (hSource.prodMk hObs).aemeasurable).mpr inferInstance
  have hJProb : IsProbabilityMeasure J := hJ ▸
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr hL
  have hMarg : L.snd.map Prod.snd = J.fst := by
    rw [← hJ]
    change (L.map Prod.snd).map Prod.snd = (L.map f).map Prod.fst
    rw [Measure.map_map measurable_snd measurable_snd, Measure.map_map measurable_fst hf]
    rfl
  have hRef : ((awgnNoise k 1).prod L.snd).map f = J.fst.prod (awgnNoise k 1) := by
    let g (p : (Fin k → ℝ) × ((Fin k → ℝ) × (Fin n → ℝ))) := (p.1, p.2.2)
    have hg : Measurable g := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hgMap : ((awgnNoise k 1).prod L.snd).map g = (awgnNoise k 1).prod J.fst :=
      ((MeasurePreserving.id _).prod (show MeasurePreserving Prod.snd L.snd J.fst from
        ⟨measurable_snd, hMarg⟩)).map_eq
    change ((awgnNoise k 1).prod L.snd).map (Prod.swap ∘ g) = _
    rw [← Measure.map_map measurable_swap hg, hgMap]
    exact Measure.measurePreserving_swap.map_eq
  have h := (dualSnrSourceObservationLaw_information_le code hk hn hP hN1
    (t := 0) le_rfl hs).2
  change klDiv L ((awgnNoise k 1).prod L.snd) ≤
    ENNReal.ofReal ((k : ℝ) / 2 * log (1 / (dFn b (cParam P N1) s / (1 + 0)))) at h
  simp only [add_zero, div_one] at h
  have hMap := klDiv_map_le L ((awgnNoise k 1).prod L.snd) hf
  rw [hJ, hRef] at hMap
  exact hMap.trans h

/-- The actual source-side observation contributes at most the printed
conditioning cost, obtained by comparing its Gaussian contraction with
`d₁` at the strong receiver. -/
theorem dualSnrObservation_information_le_sideCost {P N1 N2 : ℝ} {k n : ℕ}
    (code : JsccCode 2 P (noisePair N1 N2) k n) (hk : 0 < k) (hn : 0 < n)
    (hP : 0 < P) (hN1 : 0 < N1) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    let U := (dualSnrMeasure code).map (dualSnrObservation (code := code) t s)
    let d₁ := p2pLimit P N1 ((n : ℝ) / (k : ℝ))
    klDiv U (U.fst.prod U.snd) ≤ ENNReal.ofReal ((k : ℝ) / 2 * log ((1 + t) / (1 + t * d₁))) := by
  intro U d₁
  letI : MeasurableSpace (DualSnrSample code) :=
    @Prod.instMeasurableSpace code.Ω ((Fin k → ℝ) × (Fin n → ℝ)) code.mΩ inferInstance
  let J := dualSnrChannelSourceJoint code s
  let L := dualSnrChannelNormalizedSideJoint code t s
  let b := (n : ℝ) / (k : ℝ)
  let d := dFn b (cParam P N1) s
  let I := klDiv J (J.fst.prod (awgnNoise k 1))
  let r := I.toReal / (k : ℝ)
  let a := (sqrt (1 + t))⁻¹
  have hT := dualSnrObservation_measurable code t s
  have hT₁ : Measurable (fun ω : DualSnrSample code => (dualSnrObservation t s ω).1) :=
    measurable_fst.comp hT
  have hT₂ : Measurable (fun ω : DualSnrSample code => (dualSnrObservation t s ω).2) :=
    measurable_snd.comp hT
  have ha : a ≠ 0 := inv_ne_zero (sqrt_pos.mpr (by positivity)).ne'
  let e := (MeasurableEquiv.prodComm : ((Fin k → ℝ) × (Fin n → ℝ)) ≃ᵐ _).trans
    ((MeasurableEquiv.refl (Fin n → ℝ)).prodCongr (MeasurableEquiv.smul₀ a ha))
  have hMap : U.map e = L := by
    unfold U L dualSnrChannelNormalizedSideJoint
    rw [Measure.map_map e.measurable hT]
    rfl
  have hChannel : U.snd = J.fst := by
    rw [show U.snd = (dualSnrMeasure code).map (fun ω => (dualSnrObservation (code := code) t s ω).2) from
      Measure.snd_map_prodMk hT₁ hT₂]
    have hChannel₀ : Measurable (fun ω : DualSnrSample code => (dualSnrObservation 0 s ω).2) :=
      measurable_snd.comp (dualSnrObservation_measurable code 0 s)
    have hSource : Measurable (fun ω : DualSnrSample code => code.S ω.1) :=
      code.S_meas.comp measurable_fst
    have hFst : J.fst = (dualSnrMeasure code).map (fun ω => (dualSnrObservation 0 s ω).2) :=
      Measure.fst_map_prodMk hChannel₀ hSource
    rw [hFst]
    rfl
  have hSide : U.fst.map (fun y => a • y) = awgnNoise k 1 := by
    rw [show U.fst = (dualSnrMeasure code).map (fun ω => (dualSnrObservation (code := code) t s ω).1) from
      Measure.fst_map_prodMk hT₁ hT₂, Measure.map_map (measurable_const_smul a) hT₁]
    exact dualSnrNormalizedSourceObservation_law code ht s
  have hRef : (U.fst.prod U.snd).map e = J.fst.prod (awgnNoise k 1) := by
    let f (p : (Fin n → ℝ) × (Fin k → ℝ)) := (p.1, a • p.2)
    have hf : Measurable f := measurable_fst.prodMk (measurable_snd.const_smul a)
    change (U.fst.prod U.snd).map (f ∘ Prod.swap) = _
    rw [← Measure.map_map hf measurable_swap, Measure.measurePreserving_swap.map_eq]
    exact ((show MeasurePreserving id U.snd J.fst from ⟨measurable_id, by rwa [Measure.map_id]⟩).prod
      (show MeasurePreserving (fun y => a • y) U.fst (awgnNoise k 1) from
        ⟨measurable_const_smul a, hSide⟩)).map_eq
  have hEq : klDiv U (U.fst.prod U.snd) = klDiv L (J.fst.prod (awgnNoise k 1)) := by
    rw [← hMap, ← hRef]
    exact (GaussianDhtAffineBridge.klDiv_map_measurableEquiv U (U.fst.prod U.snd) e).symm
  have hBudget : I ≤ ENNReal.ofReal ((k : ℝ) / 2 * log (1 / d)) :=
    dualSnrChannelSourceJoint_information_le code hk hn hP hN1 hs
  have hFin : I ≠ ∞ := ne_of_lt (hBudget.trans_lt ENNReal.ofReal_lt_top)
  have hκ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr hn) hκ
  have hc := cParam_lt_one hP hN1
  have hd : 0 < d := dFn_pos hc hs
  have hdLe : d ≤ 1 := dFn_le_one hb (cParam_pos hP hN1) hc hs
  have hLog : 0 ≤ log (1 / d) := log_nonneg ((one_le_div hd).mpr hdLe)
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBudget
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity : 0 ≤ (k : ℝ) / 2) hLog)] at hReal
  have hRate : log d ≤ -2 * r := by
    have h := (div_le_div_iff_of_pos_right hκ).mpr hReal
    rw [show ((k : ℝ) / 2 * log (1 / d)) / (k : ℝ) = log (1 / d) / 2 by
      field_simp [hκ.ne'] <;> ring, log_div one_ne_zero hd.ne', log_one, zero_sub] at h
    dsimp only [r]
    linarith only [h]
  have hExp : d₁ ≤ exp (-2 * r) :=
    (dFn_gt_d1 hP hN1 hb hs).le.trans (by simpa only [exp_log hd] using exp_le_exp.mpr hRate)
  have hd₁ : 0 < d₁ := p2pLimit_pos hP hN1
  have hRatio : (1 + t) / (1 + t * exp (-2 * r)) ≤ (1 + t) / (1 + t * d₁) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hExp ht) 1
  have hCost := dualSnrNormalizedSideInformation_le code hk ht s hFin
  rw [hEq]
  apply hCost.trans
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) hRatio) (by positivity)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
