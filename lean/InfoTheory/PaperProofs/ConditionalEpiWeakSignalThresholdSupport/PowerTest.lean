import InfoTheory.PaperProofs.ConditionalEpiWeakSignalThresholdSupport.ExpError
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology


theorem cubic_to_power {x p : ℝ} (hx : |x| ≤ 1) (hp : p ≤ 3) :
    exp x - 1 ≤ x + 1/2*x^2 + exp 1/6 * |x|^p := by
  have ht : |x|^3 ≤ |x|^p := by
    by_cases hz : x = 0
    · simpa [hz] using Real.rpow_nonneg (le_refl (0:ℝ)) p
    have hm := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hz) hx hp
    norm_num at hm
    exact hm
  have he := Real.exp_le_exp.mpr hx
  have hc := mul_le_mul ht he (exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)
  rw [pow_succ,sq_abs] at hc
  linarith only [exponential_error (le_refl |x|),hc]

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem power_test {F Z : Ω → ℝ} {p : ℝ} (hp : p ≤ 3) (hm : Measurable F)
    (hb : ∀ x, |F x| ≤ 1) (hc : ∫ x, F x ∂Q = 0)
    (hi : Integrable Z Q) (hz : ∀ x, |F x|^p ≤ Z x) :
    ENNReal.ofReal ((∫ x, F x ∂P) - 1/2 * (∫ x, F x^2 ∂Q) -
      exp 1/6 * (∫ x, Z x ∂Q)) ≤ klDiv P Q := by
  have hf (μ : Measure Ω) [IsProbabilityMeasure μ] : Integrable F μ :=
    (integrable_const 1).mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  have hs : Integrable (fun x => F x ^ 2) Q := by
    refine (integrable_const ((1:ℝ)^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _
  have he : Integrable (fun x => exp (F x)) Q := by
    refine (integrable_const (exp 1)).mono' hm.exp.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb x))
  have hg := he.sub (integrable_const 1)
  have hk : Integrable (fun x => F x + 1/2 * F x^2) Q := (hf Q).add (hs.const_mul (1/2))
  have hl := integral_mono hg (hk.add (hi.const_mul (exp 1/6)))
    (fun x => (cubic_to_power (hb x) hp).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hz x) (by positivity : 0 ≤ exp 1/6)) _))
  simp only [Pi.add_apply,Pi.sub_apply] at hl
  rw [integral_add hk (hi.const_mul _),integral_add (hf Q) (hs.const_mul _),
    integral_const_mul,integral_const_mul,hc] at hl
  refine (ENNReal.ofReal_le_ofReal ?_).trans (test_bound (hf P) hg)
  linarith only [hl]

open Lean in
run_cmd do
  for n in #[``cubic_to_power, ``power_test] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
