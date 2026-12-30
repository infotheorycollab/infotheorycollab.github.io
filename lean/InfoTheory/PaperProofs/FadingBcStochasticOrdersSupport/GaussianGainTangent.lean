import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

open MeasureTheory
namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Pointwise supporting tangent of log(1+sp), including p=0 and
requiring no second gain moment. -/
theorem gaussian_log_tangent {s p P : ℝ} (hs : 0 ≤ s) (hp : 0 ≤ p) (hP : 0 ≤ P) :
    Real.log (1+s*p) ≤ Real.log (1+s*P) + (s/(1+s*P))*(p-P) := by
  have ha : 0 < 1+s*p := by positivity
  have hb : 0 < 1+s*P := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have he : (1+s*p)/(1+s*P)-1 = (s/(1+s*P))*(p-P) := by
    field_simp
    ring
  rw [he] at h
  linarith

/-- Strictness holds for each strictly positive gain away from P. -/
theorem gaussian_log_tangent_strict {s p P : ℝ} (hs : 0 < s) (hp : 0 ≤ p)
    (hP : 0 ≤ P) (hne : p ≠ P) :
    Real.log (1+s*p) < Real.log (1+s*P) + (s/(1+s*P))*(p-P) := by
  have ha : 0 < 1+s*p := by positivity
  have hb : 0 < 1+s*P := by positivity
  have hratio : (1+s*p)/(1+s*P) ≠ 1 := by
    intro h
    have h' := (div_eq_one_iff_eq hb.ne').mp h
    apply hne
    nlinarith
  have h := Real.log_lt_sub_one_of_pos (div_pos ha hb) hratio
  rw [Real.log_div ha.ne' hb.ne'] at h
  have he : (1+s*p)/(1+s*P)-1 = (s/(1+s*P))*(p-P) := by
    field_simp
    ring
  rw [he] at h
  linarith

/-- The actual gain-law capacity integrand is integrable under a first
moment alone. -/
theorem gaussian_gain_log_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hpos : ∀ᵐ s ∂μ, 0 ≤ s) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun s : ℝ => Real.log (1+s*p)) μ := by
  have hm : Measurable (fun s : ℝ => Real.log (1+s*p)) :=
    Real.measurable_log.comp (by fun_prop)
  apply (hμ.mul_const p).mono' hm.aestronglyMeasurable
  filter_upwards [hpos] with s hs
  have ht : 1 ≤ 1+s*p := by nlinarith [mul_nonneg hs hp]
  have hl : 0 ≤ Real.log (1+s*p) := Real.log_nonneg ht
  have hu := Real.log_le_sub_one_of_pos (show 0 < 1+s*p by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg hl]
  dsimp only [id_eq]
  linarith

/-- The tangent coefficient is integrable under the same first-moment
hypothesis. -/
theorem gaussian_gain_slope_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hpos : ∀ᵐ s ∂μ, 0 ≤ s) {P : ℝ} (hP : 0 ≤ P) :
    Integrable (fun s : ℝ => s/(1+s*P)) μ := by
  apply hμ.mono' ((measurable_id.div (measurable_const.add (measurable_id.mul_const P))).aestronglyMeasurable)
  filter_upwards [hpos] with s hs
  have hd : 1 ≤ 1+s*P := by nlinarith [mul_nonneg hs hP]
  have hh : 0 ≤ s/(1+s*P) := div_nonneg hs (by positivity)
  change ‖s/(1+s*P)‖ ≤ s
  rw [Real.norm_eq_abs, abs_of_nonneg hh]
  exact (div_le_self hs hd)

/-- Actual gain-law supporting tangent for the expected Gaussian capacity,
with no second-moment assumption. -/
theorem gaussian_gain_capacity_le_tangent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hpos : ∀ᵐ s ∂μ, 0 ≤ s)
    {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) :
    (∫ s, Real.log (1+s*p) ∂μ) ≤
      (∫ s, Real.log (1+s*P) ∂μ) +
        (∫ s, s/(1+s*P) ∂μ)*(p-P) := by
  have h1 := gaussian_gain_log_integrable μ hμ hpos hp
  have h2 := gaussian_gain_log_integrable μ hμ hpos hP
  have h3 := gaussian_gain_slope_integrable μ hμ hpos hP
  have hh := integral_mono_ae h1 (h2.add (h3.mul_const (p-P)))
    (hpos.mono fun s hs => gaussian_log_tangent hs hp hP)
  change (∫ s, Real.log (1+s*p) ∂μ) ≤ ∫ s, (Real.log (1+s*P) + (s/(1+s*P))*(p-P)) ∂μ at hh
  rw [integral_add h2 (h3.mul_const (p-P)), integral_mul_const] at hh
  exact hh

open Lean in
run_cmd do
  for decl in #[``gaussian_log_tangent, ``gaussian_log_tangent_strict, ``gaussian_gain_log_integrable, ``gaussian_gain_slope_integrable, ``gaussian_gain_capacity_le_tangent] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.FadingBcStochasticOrders
