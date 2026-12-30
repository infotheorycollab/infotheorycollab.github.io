import InfoTheory.PaperProofs.FadingBcStochasticOrdersSupport.StandardGaussianTail
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Tail translation bounds for the Gaussian overshoot. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

private theorem gaussian_tail_set_integral (a : ℝ) :
    standardGaussianTail a = ∫ x in Ici a, gaussianPDFReal 0 1 x := by
  rw [standardGaussianTail, measureReal_def, gaussianReal_apply_eq_integral _ (by norm_num),
    ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x

/-- A shift of the tail threshold by a nonnegative (u) reduces the
survival probability by at least the factor in the overshoot estimate. -/
theorem standard_gaussian_tail_shift {Δ u : ℝ} (hu : 0 ≤ u) :
    standardGaussianTail (Δ+u) ≤ Real.exp (-Δ*u-u^2/2)*standardGaussianTail Δ := by
  have hmp := measurePreserving_add_left (volume : Measure ℝ) u
  have htranslate : (∫ x in Ici (Δ+u), gaussianPDFReal 0 1 x) =
      ∫ x in Ici Δ, gaussianPDFReal 0 1 (u+x) := by
    have h := setIntegral_map (μ := (volume : Measure ℝ)) (g := (u+·))
      (f := gaussianPDFReal 0 1) (s := Ici (Δ+u)) measurableSet_Ici
      (measurable_gaussianPDFReal _ _).aestronglyMeasurable hmp.measurable.aemeasurable
    rw [hmp.map_eq, show (u+·) ⁻¹' Ici (Δ+u) = Ici Δ by
      ext x
      simp only [mem_preimage, mem_Ici]
      constructor <;> intro hx <;> linarith] at h
    exact h
  rw [gaussian_tail_set_integral, htranslate, gaussian_tail_set_integral, ← integral_const_mul]
  have hi : IntegrableOn (fun x : ℝ => gaussianPDFReal 0 1 (u+x)) (Ici Δ) :=
    ((hmp.integrable_comp (measurable_gaussianPDFReal _ _).aestronglyMeasurable).mpr
      (integrable_gaussianPDFReal _ _)).integrableOn
  refine integral_mono_ae hi ((integrable_gaussianPDFReal _ _).const_mul _).integrableOn ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with x hx
  change Δ ≤ x at hx
  have he : -(u+x)^2/2 ≤ (-Δ*u-u^2/2) + -x^2/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) hu]
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_left_comm, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

/-- Conditional on the threshold being exceeded, the overshoot has the
manuscript's exponential tail bound. -/
theorem standard_gaussian_tail_overshoot {Δ u : ℝ} (hΔ : 0 ≤ Δ) (hu : 0 ≤ u) :
    standardGaussianTail (Δ+u) / standardGaussianTail Δ ≤ Real.exp (-Δ*u) := by
  have hpos : 0 < standardGaussianTail Δ :=
    lt_of_lt_of_le (by positivity) (standard_gaussian_tail_lower hΔ)
  apply (div_le_iff₀ hpos).mpr
  refine (standard_gaussian_tail_shift hu).trans ?_
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hpos.le
  linarith [sq_nonneg u]

/-- At nonnegative thresholds, the log survival probability differs from
the quadratic exponent by an error bounded by an affine function of the
threshold. -/
theorem standard_gaussian_log_tail_error {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (standardGaussianTail x)+x^2/2| ≤
      3/2+|Real.log (Real.sqrt (2*Real.pi))|+x := by
  let k := Real.sqrt (2*Real.pi)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hxp : 0 < x+1 := by linarith
  let a := Real.exp (-(3:ℝ)/2) / (k*(x+1)) * Real.exp (-x^2/2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hl := Real.log_le_log ha (standard_gaussian_tail_lower hx)
  change Real.log a ≤ Real.log (standardGaussianTail x) at hl
  have hq : 0 < standardGaussianTail x := ha.trans_le (standard_gaussian_tail_lower hx)
  have hu := Real.log_le_log hq (standard_gaussian_tail_upper x)
  rw [max_eq_left hx, Real.log_exp] at hu
  dsimp [a] at hl
  rw [Real.log_mul (div_pos (Real.exp_pos _) (mul_pos hk hxp)).ne' (Real.exp_pos _).ne',
    Real.log_div (Real.exp_pos _).ne' (mul_pos hk hxp).ne', Real.log_mul hk.ne' hxp.ne',
    Real.log_exp, Real.log_exp] at hl
  have hlog := Real.log_le_sub_one_of_pos hxp
  have habs := le_abs_self (Real.log k)
  have hnonneg := abs_nonneg (Real.log k)
  change |Real.log (standardGaussianTail x) + x^2 / 2| ≤ 3/2+|Real.log k|+x
  rw [abs_le]
  constructor <;> linarith

open Lean in
run_cmd do
  for result in #[``standard_gaussian_tail_shift, ``standard_gaussian_tail_overshoot,
      ``standard_gaussian_log_tail_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
