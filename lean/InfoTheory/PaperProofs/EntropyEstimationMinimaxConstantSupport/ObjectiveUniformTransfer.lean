import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ObjectiveRationalEnclosure

/-! Uniform spectrum approximation controls the inverse-cube objective. -/
open MeasureTheory Real Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem objective_uniform_transfer {l u δ : ℝ} (hl : 1 ≤ l) (hlu : l ≤ u)
    (p f : ℝ → ℝ) (hδ : 0 ≤ δ)
    (hp : IntervalIntegrable (fun s => p s*s^(-(3 : ℝ))) volume l u)
    (hf : IntervalIntegrable (fun s => f s*s^(-(3 : ℝ))) volume l u)
    (happrox : ∀ s ∈ Icc l u, |p s-f s| ≤ δ) :
    |(∫ s in l..u, p s*s^(-(3 : ℝ))) - (∫ s in l..u, f s*s^(-(3 : ℝ)))| ≤
      (u-l)*δ := by
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := l) (b := u) (C := δ) (f := fun s : ℝ => (p s-f s)*s^(-(3 : ℝ)))
    (fun s hs => by
      rw [uIoc_of_le hlu] at hs
      have hs' := Ioc_subset_Icc_self hs
      have hs1 : 1 ≤ s := hl.trans hs'.1
      have hw0 : 0 ≤ s^(-(3 : ℝ)) := Real.rpow_nonneg (by linarith) _
      have hw1 : s^(-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by norm_num)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
      nlinarith [happrox s hs', abs_nonneg (p s-f s)])
  rw [← intervalIntegral.integral_sub hp hf]
  have heq : (fun s : ℝ => p s*s^(-(3 : ℝ))-f s*s^(-(3 : ℝ))) =
      (fun s : ℝ => (p s-f s)*s^(-(3 : ℝ))) := by ext s; ring
  rw [heq]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlu), mul_comm] using hbound

run_cmd do
  for declaration in #[``objective_uniform_transfer] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
