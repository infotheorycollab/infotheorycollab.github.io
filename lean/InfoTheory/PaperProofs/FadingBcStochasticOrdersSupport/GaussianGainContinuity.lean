import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainTangent
import Mathlib.Topology.MetricSpace.Lipschitz

open MeasureTheory Set
open scoped Topology
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Actual gain-law Gaussian capacity is Lipschitz on nonnegative powers,
with the finite gain mean as constant. -/
theorem gaussian_gain_capacity_lipschitz (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hpos : ∀ᵐ s ∂μ, 0 ≤ s) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |(∫ s, Real.log (1+s*p) ∂μ) - (∫ s, Real.log (1+s*q) ∂μ)| ≤
      (∫ s, s ∂μ) * |p-q| := by
  have hmean : 0 ≤ ∫ s, s ∂μ := integral_nonneg_of_ae hpos
  have hslope (x : ℝ) (hx : 0 ≤ x) :
      (∫ s, s/(1+s*x) ∂μ) ≤ ∫ s, s ∂μ := by
    apply integral_mono_ae (gaussian_gain_slope_integrable μ hμ hpos hx) hμ
    filter_upwards [hpos] with s hs
    exact div_le_self hs (by nlinarith [mul_nonneg hs hx])
  have hslope0 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ ∫ s, s/(1+s*x) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hpos] with s hs
    exact div_nonneg hs (by positivity)
  have ht1 := gaussian_gain_capacity_le_tangent μ hμ hpos hp hq
  have ht2 := gaussian_gain_capacity_le_tangent μ hμ hpos hq hp
  by_cases h : p ≤ q
  · have hmul := mul_le_mul_of_nonneg_right (hslope p hp) (sub_nonneg.mpr h)
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_le]
    have hs := hslope0 q hq
    constructor <;> nlinarith [mul_nonneg hmean (sub_nonneg.mpr h), mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h)]
  · have hpq : q ≤ p := le_of_not_ge h
    have hmul := mul_le_mul_of_nonneg_right (hslope q hq) (sub_nonneg.mpr hpq)
    rw [abs_of_nonneg (sub_nonneg.mpr hpq), abs_le]
    have hs := hslope0 p hp
    constructor <;> nlinarith [mul_nonneg hmean (sub_nonneg.mpr hpq), mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr hpq)]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_gain_capacity_lipschitz).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_gain_capacity_lipschitz depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
