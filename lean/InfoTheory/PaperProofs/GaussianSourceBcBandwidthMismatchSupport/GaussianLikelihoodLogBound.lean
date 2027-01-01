import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorDensity

/-! Logarithmic bounds for observation evidence in Appendix A. -/

noncomputable section

open MeasureTheory Set Real
open scoped MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
  (gd gd_eq gd_le continuous_gd gd_pos pk sqn sqn_nonneg sqn_sub_le measurable_sqn)

set_option maxHeartbeats 500000 in
/-- At unit noise, the evidence is bounded above by the density peak and
its logarithm is bounded below by the average log likelihood. -/
theorem gaussianObservation_logEvidence_bounds {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    (y : Fin n → ℝ) :
    let p := gaussianObservationEvidence μ drift 1 y
    pk n 1 - (∫ x, sqn (y - drift x) ∂μ) / 2 ≤ Real.log p ∧ p ≤ Real.exp (pk n 1) := by
  intro p
  have hp : 0 < p := gaussianObservationEvidence_pos μ hDrift hMoment zero_lt_one y
  let L (x : A) := pk n 1 - sqn (y - drift x) / 2
  have hSqMeas : Measurable (fun x => sqn (y - drift x)) :=
    measurable_sqn.comp (measurable_const.sub hDrift)
  have hSq : Integrable (fun x => sqn (y - drift x)) μ := by
    refine ((integrable_const (2 * sqn y)).add (hMoment.const_mul 2)).mono'
      hSqMeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sqn_nonneg _)]
    exact sqn_sub_le y (drift x)
  have hL : Integrable L μ := (integrable_const _).sub (hSq.div_const _)
  have hG : Integrable (fun x => gd 1 (y - drift x)) μ :=
    Integrable.of_bound
      (((continuous_gd 1).measurable.comp (measurable_const.sub hDrift)).aestronglyMeasurable)
      (Real.exp (pk n 1)) (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (InfoTheory.PaperProofs.GaussianIcWeakGainSumrate.gd_pos zero_lt_one _).le]
        exact gd_le zero_lt_one _)
  let G (x : A) := gd 1 (y - drift x)
  have hIntegral : (∫ x, G x ∂μ) = p := rfl
  have hTangent (x : A) : L x - log p ≤ G x / p - 1 := by
    have hPos : 0 < G x := gd_pos zero_lt_one _
    have h := log_le_sub_one_of_pos (div_pos hPos hp)
    have hLog : log (G x) = L x := by
      unfold G L
      rw [gd_eq zero_lt_one, log_exp]
      norm_num
    rwa [log_div hPos.ne' hp.ne', hLog] at h
  have hDiff₁ : Integrable (fun x => L x - log p) μ := hL.sub (integrable_const _)
  have hDiff₂ : Integrable (fun x => G x / p - 1) μ := (hG.div_const _).sub (integrable_const _)
  have h := integral_mono hDiff₁ hDiff₂ hTangent
  rw [integral_sub hL (integrable_const (log p)),
    integral_sub (hG.div_const p) (integrable_const (1 : ℝ)), integral_div,
    integral_const, integral_const, probReal_univ, one_smul, one_smul,
    hIntegral, div_self hp.ne'] at h
  have hLogIntegral : (∫ x, L x ∂μ) = pk n 1 - (∫ x, sqn (y - drift x) ∂μ) / 2 := by
    unfold L
    rw [integral_sub (integrable_const _) (hSq.div_const _), integral_div, integral_const]
    simp
  rw [hLogIntegral] at h
  refine ⟨by linarith, ?_⟩
  change (∫ x, G x ∂μ) ≤ _
  calc
    _ ≤ ∫ _ : A, exp (pk n 1) ∂μ :=
      integral_mono hG (integrable_const _) (fun x => gd_le zero_lt_one (y - drift x))
    _ = _ := by simp

/-- The log evidence is controlled by a constant and the observation
energy. The constant uses only the second moment of the input drift. -/
theorem gaussianObservation_abs_logEvidence_le {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    (y : Fin n → ℝ) :
    |log (gaussianObservationEvidence μ drift 1 y)| ≤
      |pk n 1| + sqn y + (∫ x, sqn (drift x) ∂μ) := by
  have hp := gaussianObservationEvidence_pos μ hDrift hMoment zero_lt_one y
  obtain ⟨hLower, hUpper⟩ := gaussianObservation_logEvidence_bounds μ hDrift hMoment y
  have hUpperLog := (log_le_log_iff hp (exp_pos _)).mpr hUpper
  rw [log_exp] at hUpperLog
  have hSq₀ (x : A) : 0 ≤ sqn (y - drift x) := sqn_nonneg _
  have hSq : (∫ x, sqn (y - drift x) ∂μ) ≤ 2 * sqn y + 2 * ∫ x, sqn (drift x) ∂μ := by
    rw [← integral_const_mul, ← show ∫ _ : A, (2 * sqn y) ∂μ = 2 * sqn y by simp,
      ← integral_add (integrable_const (2 * sqn y)) (hMoment.const_mul 2)]
    exact integral_mono_of_nonneg (ae_of_all _ hSq₀) ((integrable_const _).add (hMoment.const_mul 2))
      (ae_of_all _ fun x => sqn_sub_le y (drift x))
  have hMoment₀ : 0 ≤ ∫ x, sqn (drift x) ∂μ := integral_nonneg (fun x => sqn_nonneg _)
  rw [abs_le]
  exact ⟨by linarith only [hSq, hLower, neg_abs_le (pk n 1)],
    by linarith only [hUpperLog, le_abs_self (pk n 1), sqn_nonneg y, hMoment₀]⟩

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
