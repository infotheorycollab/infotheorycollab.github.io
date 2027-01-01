import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPhysicalReceiver
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianSideEstimatorInformation

/-! The source-information budget for a physical receiver observed with T_t. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn measurable_sqn)

/-- The source and the pair consisting of the physical receiver input and
the independent Gaussian source observation. -/
def JsccCode.receiverSourceObservationLaw {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (j : Fin K) (t : ℝ) :
    Measure ((Fin k → ℝ) × ((Fin n → ℝ) × (Fin k → ℝ))) :=
  (gaussianObservationJoint (code.receiverJointLaw j 1) (fun p => sqrt t • p.1) 1).map
    (MeasurableEquiv.prodAssoc :
      (((Fin k → ℝ) × (Fin n → ℝ)) × (Fin k → ℝ)) ≃ᵐ ((Fin k → ℝ) × ((Fin n → ℝ) × (Fin k → ℝ))))

theorem JsccCode.receiverSourceObservationLaw_eq_map {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (j : Fin K) (t : ℝ) :
    code.receiverSourceObservationLaw j t =
      (code.prob.prod (awgnNoise k 1)).map (fun p =>
        (code.S p.1, (code.X p.1 + code.Z j p.1, sqrt t • code.S p.1 + p.2))) := by
  let f (ω : code.Ω) := (code.S ω, code.X ω + code.Z j ω)
  have hf : Measurable f := code.S_meas.prodMk (code.X_meas.add (code.Z_meas j))
  have hJ : MeasurePreserving f code.prob (code.receiverJointLaw j 1) := by
    refine ⟨hf, ?_⟩
    simp only [JsccCode.receiverJointLaw, one_smul, f]
  have hV := hJ.prod (MeasurePreserving.id (awgnNoise k 1))
  have hScale : Measurable (fun z : Fin k → ℝ => sqrt t • z) := measurable_const_smul _
  have hRead : Measurable (fun p : ((Fin k → ℝ) × (Fin n → ℝ)) × (Fin k → ℝ) =>
      (p.1, sqrt t • p.1.1 + p.2)) :=
    measurable_fst.prodMk ((hScale.comp (measurable_fst.comp measurable_fst)).add measurable_snd)
  unfold JsccCode.receiverSourceObservationLaw gaussianObservationJoint
  rw [← hV.map_eq, Measure.map_map hRead hV.measurable,
    Measure.map_map MeasurableEquiv.prodAssoc.measurable (hRead.comp hV.measurable)]
  rfl

/-- The Gaussian channel capacity and the physical decoder error together
bound the information about the source in the receiver output and T_t. -/
theorem JsccCode.receiverSourceObservation_information_le {K k n : ℕ} {P : ℝ} {N : Fin K → ℝ}
    (code : JsccCode K P N k n) (hk : 0 < k) (hn : 0 < n) (hP : 0 ≤ P) (j : Fin K)
    (hN : 0 < N j) {t : ℝ} (ht : 0 ≤ t) :
    let H := code.receiverSourceObservationLaw j t
    klDiv H (H.fst.prod H.snd) ≤
      ENNReal.ofReal ((n : ℝ) / 2 * log (1 + P / N j) +
        (k : ℝ) / 2 * log (1 + t * code.distortion j)) := by
  intro H
  let R := code.receiverJointLaw j 1
  let f (ω : code.Ω) := (code.S ω, code.X ω + code.Z j ω)
  let D := code.distortion j
  have hf : Measurable f := code.S_meas.prodMk (code.X_meas.add (code.Z_meas j))
  have hR : R = code.prob.map f := by simp [R, JsccCode.receiverJointLaw, f]
  haveI : IsProbabilityMeasure R := by
    rw [hR]
    exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hSource : R.fst = awgnNoise k 1 := by
    rw [Measure.fst, hR, Measure.map_map measurable_fst hf]
    exact code.S_law
  have hLoss : Measurable (fun p : (Fin k → ℝ) × (Fin n → ℝ) => sqn (p.1 - code.g j p.2)) :=
    measurable_sqn.comp (measurable_fst.sub ((code.g_meas j).comp measurable_snd))
  have hErr : Integrable (fun p => sqn (p.1 - code.g j p.2)) R := by
    rw [hR, integrable_map_measure hLoss.aestronglyMeasurable hf.aemeasurable]
    exact code.dist_sq_int j
  have hDist : (∫ p, sqn (p.1 - code.g j p.2) ∂R) / (k : ℝ) = D := by
    rw [hR, integral_map hf.aemeasurable hLoss.aestronglyMeasurable]
    rfl
  have hBudget : (∫ p, sqn (p.1 - code.g j p.2) ∂R) ≤ (k : ℝ) * D := by
    simpa only [mul_comm D] using (div_le_iff₀ (Nat.cast_pos.mpr hk)).mp hDist.le
  have hD : 0 ≤ D := code.distortion_nonneg j
  obtain ⟨hFin, hCap⟩ := code.receiverInformation_le_capacity hn hP j hN (one_ne_zero : (1 : ℝ) ≠ 0)
  change klDiv R ((awgnNoise k 1).prod R.snd) ≠ ∞ at hFin
  change (klDiv R ((awgnNoise k 1).prod R.snd)).toReal ≤ _ at hCap
  rw [← hSource] at hFin hCap
  have hCap' : klDiv R (R.fst.prod R.snd) ≤ ENNReal.ofReal ((n : ℝ) / 2 * log (1 + P / N j)) := by
    rw [← ENNReal.ofReal_toReal hFin]
    exact ENNReal.ofReal_le_ofReal hCap
  have hSide := gaussianSideEstimator_unshifted_information_le R (code.g_meas j) ht hD hErr hBudget
  have hCapNonneg : 0 ≤ (n : ℝ) / 2 * log (1 + P / N j) :=
    mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (div_nonneg hP hN.le)))
  have hSideNonneg : 0 ≤ (k : ℝ) / 2 * log (1 + t * D) :=
    mul_nonneg (by positivity) (log_nonneg (le_add_of_nonneg_right (mul_nonneg ht hD)))
  rw [ENNReal.ofReal_add hCapNonneg hSideNonneg]
  exact hSide.trans (add_le_add hCap' le_rfl)

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
