import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianGainJensen
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.GaussianCollapseTail

open MeasureTheory Filter
open scoped Topology
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- The actual gain-law tangent deficit dominates the weak cloud information
at high power, once the cloud is bounded by receiver 2's Gaussian capacity
and the gain-order cloud gap is nonnegative. Those two physical/ordering
bridges remain explicit. -/
theorem gaussian_gain_tail_deficit (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : Integrable id μ₁) (hμ₂ : Integrable id μ₂)
    (hs₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hs₂ : ∀ᵐ s ∂μ₂, 0 ≤ s)
    {P : ℝ} (hP : 0 ≤ P)
    (hk : 0 < ∫ s, s/(1+s*P) ∂μ₁) (b gap : ℝ → ℝ)
    (hgap : ∀ p, 0 ≤ gap p)
    (hb : ∀ p, 0 ≤ p → b p ≤ ∫ s, Real.log (1+s*p) ∂μ₂) :
    ∀ᶠ p : ℝ in atTop,
      b p ≤ (∫ s, Real.log (1+s*P) ∂μ₁) +
        (∫ s, s/(1+s*P) ∂μ₁)*(p-P) -
        (∫ s, Real.log (1+s*p) ∂μ₁) + gap p := by
  let m₁ := ∫ s, s ∂μ₁
  let m₂ := ∫ s, s ∂μ₂
  let k := ∫ s, s/(1+s*P) ∂μ₁
  let c := (∫ s, Real.log (1+s*P) ∂μ₁) - k*P
  have hm₁ : 0 ≤ m₁ := integral_nonneg_of_ae hs₁
  have hm₂ : 0 ≤ m₂ := integral_nonneg_of_ae hs₂
  have htail := two_log_capacity_bounds_o_linear hm₁ hm₂ hk (-c)
  filter_upwards [htail, eventually_ge_atTop (0 : ℝ)] with p hp hp0
  have h1 := gaussian_gain_capacity_le_log_mean μ₁ hμ₁ hs₁ hp0
  have h2 := gaussian_gain_capacity_le_log_mean μ₂ hμ₂ hs₂ hp0
  have h3 := hb p hp0
  have h4 := hgap p
  dsimp [m₁,m₂,k,c] at hp
  linarith

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``gaussian_gain_tail_deficit).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "gaussian_gain_tail_deficit depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
