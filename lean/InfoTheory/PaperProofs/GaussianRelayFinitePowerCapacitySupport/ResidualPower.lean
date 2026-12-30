import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.EgnBound
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.SampledObservationEntropy

/-! One correlation parameter controls both cuts under average-power bounds. -/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity

private theorem correlation_parameter {P R c : ℝ} (hP : 0 < P) (hR : 0 ≤ R)
    (hq : ∀ t : ℝ, 0 ≤ P + 2*t*c + t^2*R) :
    ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ t : ℝ,
      c ≤ ρ * (Real.sqrt P * Real.sqrt R) ∧ P + 2*t*c + t^2*R ≤ (1-ρ^2)*P := by
  by_cases hc : c ≤ 0
  · exact ⟨0, ⟨le_rfl,zero_le_one⟩, 0, by simpa, by simp⟩
  have hc' : 0 < c := lt_of_not_ge hc
  have hR' : 0 < R := by
    rcases hR.eq_or_lt with h|h
    · have h0 := hq (-P/c)
      rw [← h] at h0
      field_simp at h0
      nlinarith only [h0, mul_pos hP (pow_pos hc' 2)]
    exact h
  let D := Real.sqrt P * Real.sqrt R
  have hD : 0 < D := by unfold D; positivity
  have hd : D^2 = P*R := by unfold D; rw [mul_pow,Real.sq_sqrt hP.le,Real.sq_sqrt hR]
  have hbound : c ≤ D := by
    have h := hq (-c/R)
    field_simp at h
    nlinarith
  refine ⟨c/D, ⟨div_nonneg hc'.le hD.le, (div_le_one hD).mpr hbound⟩, -c/R,
    (div_mul_cancel₀ c hD.ne').symm.le, ?_⟩
  rw [div_pow c,hd]
  field_simp
  exact le_of_eq (by ring)

theorem residual_power_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x r : Ω → ℝ) {a b P R : ℝ} (hb : 0 ≤ b) (hP : 0 < P) (hR : 0 ≤ R)
    (hx : Measurable x) (hr : Measurable r)
    (hxi : Integrable (fun p ↦ (x p)^2) μ) (hxp : (∫ p, x p ^ 2 ∂μ) ≤ P)
    (hri : Integrable (fun p ↦ (r p)^2) μ) (hrp : (∫ p, r p ^ 2 ∂μ) ≤ R) :
    ∃ ρ ∈ Set.Icc (0 : ℝ) 1, ∃ t : ℝ,
      Integrable (fun p ↦ (x p + b * r p)^2) μ ∧
      (∫ p, (x p + b * r p)^2 ∂μ) ≤ destinationSnr (relayStrength b P R) ρ * P ∧
      Integrable (fun p ↦ (a * (x p + t * r p))^2) μ ∧
      (∫ p, (a * (x p + t * r p))^2 ∂μ) ≤ relaySnr a ρ * P := by
  let c := ∫ p, x p * r p ∂μ
  have hx2 := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr hxi
  have hr2 := (memLp_two_iff_integrable_sq hr.aestronglyMeasurable).mpr hri
  have hxr : Integrable (fun p ↦ x p * r p) μ := hx2.integrable_mul hr2
  have hs (t : ℝ) : Integrable (fun p ↦ (x p + t * r p)^2) μ :=
    (hx2.add (hr2.const_mul t)).integrable_sq
  have hq (t : ℝ) : (∫ p, (x p + t * r p)^2 ∂μ) ≤ P + 2*t*c + t^2*R := by
    have h (p) : (x p + t * r p)^2 = (x p)^2 + (2*t)*(x p * r p) + t^2*(r p)^2 := by ring
    simp_rw [h]
    erw [integral_add (hxi.add (hxr.const_mul (2*t))) (hri.const_mul (t^2)),
      integral_add hxi (hxr.const_mul (2*t)), integral_const_mul, integral_const_mul]
    exact add_le_add (add_le_add hxp le_rfl) (mul_le_mul_of_nonneg_left hrp (sq_nonneg _))
  obtain ⟨ρ,hρ,t,hc,ht⟩ := correlation_parameter hP hR
    (fun t ↦ (integral_nonneg fun p ↦ sq_nonneg _).trans (hq t))
  refine ⟨ρ,hρ,t,hs b,?_,?_,?_⟩
  · rw [destinationSnr_relayStrength b ρ hP hR]
    exact (hq b).trans (by nlinarith only [mul_le_mul_of_nonneg_left hc hb])
  · simp_rw [mul_pow]
    exact (hs t).const_mul _
  · simp_rw [mul_pow]
    rw [integral_const_mul, relaySnr, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hq t).trans ht) (sq_nonneg _)

end InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacity
