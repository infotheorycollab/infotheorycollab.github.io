import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservationInformation
import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.MaxEntropy

/-! Finite-dimensional Gaussian information budget for an arbitrary latent signal. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
  (sqn measurable_sqn trCov trCov_le h0 H_le)

/-- A Gaussian observation of a drift of energy at most nP carries at most
(n/2) log(1+P/N) nats about its full latent input. -/
theorem gaussianObservation_jointInformation_le_capacity {A : Type*} [MeasurableSpace A]
    {n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ] {u : A → Fin n → ℝ}
    (hu : Measurable u) (hMoment : Integrable (fun x => sqn (u x)) μ)
    {P N : ℝ} (hP : 0 ≤ P) (hN : 0 < N)
    (hPower : (∫ x, sqn (u x) ∂μ) ≤ (n : ℝ) * P) :
    let J := gaussianObservationJoint μ u N
    let I := klDiv J (μ.prod (J.map Prod.snd))
    I ≠ ∞ ∧ I.toReal ≤ (n : ℝ) / 2 * log (1 + P / N) := by
  intro J I
  let ν := μ.map u
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have hInt : Integrable sqn ν :=
    (integrable_map_measure measurable_sqn.aestronglyMeasurable hu.aemeasurable).mpr hMoment
  have hCov : trCov ν ≤ (n : ℝ) * P :=
    (trCov_le hInt).trans
      ((integral_map hu.aemeasurable measurable_sqn.aestronglyMeasurable).trans_le hPower)
  obtain ⟨hFinite, hInfo⟩ := gaussianObservation_jointInformation_eq_entropyDiff μ hu hMoment hN
  refine ⟨hFinite, hInfo.trans_le ((sub_le_sub_right (H_le hN hInt hP hCov) _).trans_eq ?_)⟩
  have hSum : 0 < N + P := add_pos_of_pos_of_nonneg hN hP
  have hRatio : (N + P) / N = 1 + P / N := by
    rw [add_div, div_self hN.ne']
  unfold h0
  rw [log_mul (by positivity : 2 * Real.pi ≠ 0) hSum.ne',
    log_mul (by positivity : 2 * Real.pi ≠ 0) hN.ne', ← hRatio, log_div hSum.ne' hN.ne']
  ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
