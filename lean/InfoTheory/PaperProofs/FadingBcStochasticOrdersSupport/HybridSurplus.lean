import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.SineMoment
import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.HybridDeficit

/-! Uniform comparison of the two layers in the high-power hybrid. -/

open Filter MeasureTheory
open scoped Topology

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem surplus_parameter {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε^2/(4*(1-ε^2))*a < ε^2/4*b := by
  have hb := ha.trans_lt h
  let ε := (b-a)/(2*b)
  have hε : 0 < ε := div_pos (sub_pos.mpr h) (by positivity)
  have hε' : ε < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨ε,hε,hε',?_⟩
  have hs : 0 < 1-ε^2 := by nlinarith
  have hlt : a < (1-ε^2)*b := by
    have he : ε*(2*b) = b-a := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_lt_mul_of_pos_right (show ε^2 < ε by nlinarith) hb]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith only [mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hε)]

/-- One amplitude ε and one sufficiently large inner power K make the
sine layer's certified surplus exceed the Gaussian cloud deficit for
all P>K. The first law may have mass at zero. -/
theorem fading_hybrid_surplus (μ₁ μ₂ : Measure ℝ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hs₁ : ∀ᵐ s ∂μ₁, 0 ≤ s) (hs₂ : ∀ᵐ s ∂μ₂, 0 < s)
    (hi₁ : Integrable id μ₁) (hi₂ : Integrable id μ₂)
    (hl : Integrable (fun s : ℝ => max (Real.log (1/s)) 0) μ₂)
    {u : ℝ} (hu : 0 < u)
    (hgap : (∫ s, reverseProbe u s ∂μ₁) < ∫ s, reverseProbe u s ∂μ₂) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ K : ℝ in atTop, 1 ≤ K ∧ ∀ P > K,
      ((∫ s, Real.log (1+s*P) ∂μ₁) - (∫ s, Real.log (1+s*K) ∂μ₁)) +
          ε^2/(4*(1-ε^2)) * (∫ s, sineMoment u K s ∂μ₁) <
      ((∫ s, Real.log (1+s*P) ∂μ₂) - (∫ s, Real.log (1+s*K) ∂μ₂)) +
          ε^2/4 * (∫ s, sineMoment u K s ∂μ₂) := by
  obtain ⟨ε,he,he',h⟩ := surplus_parameter (integral_nonneg (reverseProbe_nonneg u)) hgap
  refine ⟨ε,he,he',?_⟩
  have h₁ := (fadingCloudDeficit_tendsto μ₂ hs₂ hl).add
    ((sineMoment_average_tendsto μ₁ hs₁ hu).const_mul (ε^2/(4*(1-ε^2))))
  rw [zero_add] at h₁
  have h₂ := (sineMoment_average_tendsto μ₂ (hs₂.mono fun _ h => h.le) hu).const_mul (ε^2/4)
  filter_upwards [eventually_ge_atTop (1:ℝ),h₁.eventually_lt h₂ h] with K hk hh
  refine ⟨hk,fun P hp => ?_⟩
  have hbound := fadingCloudDeficit_bound μ₁ μ₂ hs₁ hs₂ hi₁ hi₂ hl hk hp
  linarith only [hbound,hh]

open Lean in
run_cmd do
  let result := ``fading_hybrid_surplus
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
