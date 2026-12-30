import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.PiRationalBounds

/-! Rational Leibniz intervals have vanishing width. -/
open Filter
open scoped Topology
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem pi_rational_width_tendsto_zero :
    Tendsto (fun n : ℕ => ((piUpperRational n-piLowerRational n : ℚ) : ℝ)) atTop (𝓝 0) := by
  have he (n : ℕ) : ((piUpperRational n-piLowerRational n : ℚ) : ℝ) = 4/(4*(n : ℝ)+1) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (pi_rational_leibniz_certificate n).2.2
    push_cast at h
    push_cast
    exact h
  apply squeeze_zero (g := fun n : ℕ => 4/((n : ℝ)+1)) (fun n => by rw [he]; positivity)
    (fun n => by
      rw [he]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
  simpa [div_eq_mul_inv] using h

run_cmd do
  for declaration in #[``pi_rational_width_tendsto_zero] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
