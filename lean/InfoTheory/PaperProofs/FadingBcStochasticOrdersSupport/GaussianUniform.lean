import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianPolygon

open MeasureTheory Filter
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Uniform estimate relative to the supporting line. The same multiplier
works for all Gaussian components, with no per-component power cap. -/
theorem gaussian_polygon_uniform (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hs₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hs₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    (hm₁ : Integrable id μ₁) (hmean : 0 < ∫ s, s ∂μ₁)
    (ho : ∀ t > 0, (∫ s, min s t ∂μ₂) ≤ ∫ s, min s t ∂μ₁)
    (hne : μ₁ ≠ μ₂) {P : ℝ} (hP : 0 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p r, gaussianPolygon μ₁ μ₂ p r →
      r.2 ≤ ε + A * (gainLogCapacity μ₁ P + (∫ s, s/(1+s*P) ∂μ₁)*(p-P) - (r.1+r.2)) := by
  have hm₂ := (integrable_and_mean_of_truncation_order μ₁ μ₂ hs₁ hs₂ hm₁ ho).1
  have hk := gaussian_gain_slope_pos μ₁ hm₁ hs₁ hmean hP
  have htail := gaussian_gain_tail_deficit μ₁ μ₂ hm₁ hm₂ hs₁ hs₂ hP hk
    (gainLogCapacity μ₂) (fun _ => 0) (fun _ => le_rfl) (fun _ _ => le_rfl)
  obtain ⟨N,hN⟩ := eventually_atTop.1 htail
  let L := max 0 N
  obtain ⟨δ,hδ,hmin⟩ := gaussian_cloud_bounded_modulus μ₁ μ₂ hs₁ hs₂ hm₁ ho hne L hε
  let U := Real.log (1+(∫ s, s ∂μ₂)*L)
  let A := max 1 (U / δ)
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  refine ⟨A,hA0,?_⟩
  rintro p r ⟨_,_,a,b,c,d,hc,hd,hca,hdb,_,_,htr,hweak,_,hsum⟩
  have ha := hc.trans hca
  have hb := hd.trans hdb
  have hp : 0 ≤ p := by linarith only [ha,hb,htr]
  let D := gainLogCapacity μ₁ P + (∫ s, s/(1+s*P) ∂μ₁)*(p-P) - (r.1+r.2)
  have htotal := (gaussianCloudInfo_bounds μ₁ hm₁ hs₁ le_rfl le_rfl ha hb htr).2
  have hgap := (gaussianCloudInfo_order μ₁ μ₂ hs₁ hs₂ hm₁ ho hne hc hd hca hdb).1
  have htang := gaussian_gain_capacity_le_tangent μ₁ hm₁ hs₁ hp hP
  have hdom : gaussianCloudInfo μ₁ a b c d - gaussianCloudInfo μ₂ a b c d ≤ D := by
    unfold D gainLogCapacity
    linarith only [hsum,htotal,htang]
  have hD : 0 ≤ D := (sub_nonneg.mpr hgap).trans hdom
  have hcap := (gaussianCloudInfo_bounds μ₂ hm₂ hs₂ hc hd hca hdb htr).2
  change r.2 ≤ ε + A * D
  rcases le_total L p with hlarge | hsmall
  · have ht' := hN p ((le_max_right 0 N).trans hlarge)
    unfold gainLogCapacity at ht'
    have hr : r.2 ≤ D := by
      unfold D gainLogCapacity
      linarith only [hweak,hcap,ht',htotal,hsum,hgap]
    linarith only [hε,hr,mul_le_mul_of_nonneg_right hA hD]
  · by_cases h : ε ≤ gaussianCloudInfo μ₂ a b c d
    · have hd' : δ ≤ D := (hmin a b c d hc hd hca hdb
        (htr.trans (by linarith only [hsmall])) h).trans hdom
      have hu : U ≤ A * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
      have hm : 0 ≤ ∫ s, s ∂μ₂ := integral_nonneg_of_ae hs₂
      have hj := gaussian_gain_capacity_le_log_mean μ₂ hm₂ hs₂ hp
      have hul : Real.log (1+(∫ s, s ∂μ₂)*p) ≤ U :=
        Real.log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left hsmall hm) _)
      have hr := hweak.trans (hcap.trans (hj.trans (hul.trans (hu.trans
        (mul_le_mul_of_nonneg_left hd' hA0)))))
      exact hr.trans (le_add_of_nonneg_left hε.le)
    · exact (hweak.trans (le_of_not_ge h)).trans (le_add_of_nonneg_right (mul_nonneg hA0 hD))

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_polygon_uniform).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_polygon_uniform depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
