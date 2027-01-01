import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPathEnergy
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianObservationInformation

/-! Ornstein–Uhlenbeck control of the finite-SNR Gaussian information deficit. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (sqn sqn_smul H h0 out)

/-- The finite-SNR information deficit equals the relative entropy of
the rescaled output plus the specified fraction of the input energy
deficit. It is bounded by the full input deficit. -/
theorem gaussianPath_information_deficit {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (hμ : Integrable sqn μ)
    (hEnergy : (∫ x, sqn x ∂μ) ≤ (n : ℝ))
    (hFin : klDiv μ (awgnNoise n 1) ≠ ∞) {s : ℝ} (hs : 0 ≤ s) :
    let a := sqrt (s / (1 + s))
    let b := sqrt (1 / (1 + s))
    let ν := out (μ.map (fun x => a • x)) (b ^ 2)
    let J := gaussianObservationJoint μ (fun x => a • x) (b ^ 2)
    let I := klDiv J (μ.prod (J.map Prod.snd))
    I ≠ ∞ ∧
      (n : ℝ) * log (1 + s) - 2 * I.toReal =
        2 * (klDiv ν (awgnNoise n 1)).toReal + a ^ 2 * ((n : ℝ) - ∫ x, sqn x ∂μ) ∧
      (n : ℝ) * log (1 + s) - 2 * I.toReal ≤
        2 * (klDiv μ (awgnNoise n 1)).toReal + ((n : ℝ) - ∫ x, sqn x ∂μ) := by
  intro a b ν J I
  let prior := μ.map (fun x => a • x)
  let P := awgnNoise n 1
  have hp : 0 < 1 + s := by positivity
  have ha : a ^ 2 = s / (1 + s) := sq_sqrt (div_nonneg hs hp.le)
  have hb : b ^ 2 = 1 / (1 + s) := sq_sqrt (div_nonneg zero_le_one hp.le)
  have hNorm : a ^ 2 + b ^ 2 = 1 := by
    rw [ha, hb, ← add_div, add_comm s 1, div_self hp.ne']
  have hb₀ : 0 < b ^ 2 := by rw [hb]; exact div_pos zero_lt_one hp
  have hMeas : Measurable (fun x : Fin n → ℝ => a • x) := measurable_const_smul _
  haveI : IsProbabilityMeasure prior :=
    (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).mpr inferInstance
  have hMoment : Integrable (fun x => sqn (a • x)) μ := by
    simp_rw [sqn_smul]
    exact hμ.const_mul _
  have hPrior : Integrable sqn prior :=
    (integrable_map_measure GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable
      hMeas.aemeasurable).mpr hMoment
  have hI := gaussianObservation_jointInformation_eq_entropyDiff μ hMeas hMoment hb₀
  change I ≠ ∞ ∧ I.toReal = H prior (b ^ 2) - h0 n (b ^ 2) at hI
  have hν : ν = (μ.prod P).map (fun p => a • p.1 + b • p.2) :=
    (gaussianMehler_map_eq_output μ a b).symm
  have hD := gaussianMehler_kl_le μ a b hNorm
  rw [← hν] at hD
  have hDreal := ENNReal.toReal_mono hFin hD
  have hEnt := (gaussianSmoothed_kl_energy_identity prior hPrior hb₀).2
  have hOutEnergy := gaussianMehler_energy μ hμ a b
  change (∫ y, sqn y ∂ν) = _ at hOutEnergy
  have hH0 : 2 * (h0 n 1 - h0 n (b ^ 2)) = (n : ℝ) * log (1 + s) := by
    unfold h0
    rw [mul_one, log_mul (by positivity : 2 * π ≠ 0) hb₀.ne', hb,
      log_div one_ne_zero hp.ne', log_one, zero_sub]
    ring
  have hEnergyDeficit : ((n : ℝ) - ∫ y, sqn y ∂ν) = a ^ 2 * ((n : ℝ) - ∫ x, sqn x ∂μ) := by
    rw [hOutEnergy]
    linarith only [congrArg (fun z : ℝ => z * (n : ℝ)) hNorm]
  change 2 * (klDiv ν P).toReal + ((n : ℝ) - ∫ y, sqn y ∂ν) =
    2 * (h0 n 1 - H prior (b ^ 2)) at hEnt
  rw [hEnergyDeficit] at hEnt
  have hEq : (n : ℝ) * log (1 + s) - 2 * I.toReal =
      2 * (klDiv ν P).toReal + a ^ 2 * ((n : ℝ) - ∫ x, sqn x ∂μ) := by
    linarith only [hEnt, hI.2, hH0]
  have hScale : a ^ 2 * ((n : ℝ) - ∫ x, sqn x ∂μ) ≤ (n : ℝ) - ∫ x, sqn x ∂μ :=
    mul_le_of_le_one_left (sub_nonneg.mpr hEnergy)
      (by rw [ha]; exact (div_le_one hp).mpr (by linarith))
  exact ⟨hI.1, hEq, hEq.le.trans (add_le_add (by linarith only [hDreal]) hScale)⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
