import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.NakagamiTruncation

/-! The unit exponential gain Laplace transform equals a rational
function; the deterministic unit gain gives the exponential. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

theorem rayleigh_gain_exp {c : ℝ} (hc : 0 ≤ c) :
    (∫ s, Real.exp (-s*c) ∂gammaMeasure 1 1) = (1+c)⁻¹ := by
  have hr : 0 < 1+c := by positivity
  haveI := isProbabilityMeasure_gammaMeasure zero_lt_one hr
  have he : (∫ _ : ℝ, (1+c)⁻¹ ∂gammaMeasure 1 (1+c)) = (1+c)⁻¹ := by simp
  refine Eq.trans ?_ he
  rw [gammaMeasure,gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul (gamma_density_measurable 1 1)
      (gamma_density_finite 1 1),
    integral_withDensity_eq_integral_toReal_smul (gamma_density_measurable 1 (1+c))
      (gamma_density_finite 1 (1+c))]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  rw [gamma_density_real zero_lt_one zero_lt_one,gamma_density_real zero_lt_one hr]
  by_cases hs : 0 ≤ s
  · simp only [gammaPDFReal,if_pos hs,Real.rpow_one,Real.Gamma_one,div_one,
      sub_self,Real.rpow_zero,mul_one,one_mul,smul_eq_mul,← Real.exp_add]
    rw [show -s + -s*c = -((1+c)*s) by ring]
    field_simp
  · simp [gammaPDFReal,hs]

open Lean in
run_cmd do
  let decl := ``rayleigh_gain_exp
  let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
