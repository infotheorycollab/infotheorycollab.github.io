import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformBesselCombination

/-! Explicit uniform rational error for finite Bessel combinations. -/
open Real Finset
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem finite_bessel_combination_uniform_error {ι : Type*} (s : Finset ι)
    (b t : ι → ℚ) (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1)
    {Y : ℚ} (hY : 0 ≤ Y) {M : ℕ}
    (hM : 2*Y ≤ ((M : ℚ)+1)^2) :
    ∀ y : ℚ, 0 ≤ y → y ≤ Y →
      |(∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ)) -
        ((∑ i ∈ s, b i*besselRationalPartial (t i*y) M : ℚ) : ℝ)| ≤
        (∑ i ∈ s, |(b i : ℝ)|)*(besselRationalRemainder Y M : ℝ) := by
  let B : ℝ := ∑ i ∈ s, |(b i : ℝ)|
  intro y hy hyY
  have hi (i : ι) (his : i ∈ s) :
      |besselKernel (t i : ℝ) (y : ℝ)-(besselRationalPartial (t i*y) M : ℝ)| ≤
        (besselRationalRemainder Y M : ℝ) := by
    have hnon : 0 ≤ t i*y := mul_nonneg (ht i his).1 hy
    have hle : t i*y ≤ Y := by
      calc
        t i*y ≤ 1*y := mul_le_mul_of_nonneg_right (ht i his).2 hy
        _ = y := one_mul _
        _ ≤ Y := hyY
    have hgeom : 2*(t i*y) ≤ ((M : ℚ)+1)^2 := by linarith
    have hrem := bessel_rational_remainder_mono hnon hle M
    exact (besselKernel_rational_certificate (t i) y (ht i his).1 hy hgeom).trans (by exact_mod_cast hrem)
  have hsum : |∑ i ∈ s, (b i : ℝ)*(besselKernel (t i : ℝ) (y : ℝ)-
      (besselRationalPartial (t i*y) M : ℝ))| ≤ B*(besselRationalRemainder Y M : ℝ) := by
    calc
      _ ≤ ∑ i ∈ s, |(b i : ℝ)*(besselKernel (t i : ℝ) (y : ℝ)-
          (besselRationalPartial (t i*y) M : ℝ))| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ s, |(b i : ℝ)| * (besselRationalRemainder Y M : ℝ) := by
        apply Finset.sum_le_sum
        intro i his
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hi i his) (abs_nonneg _)
      _ = B*(besselRationalRemainder Y M : ℝ) := by simp [B, Finset.sum_mul]
  have heq : (∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ)) -
      ((∑ i ∈ s, b i*besselRationalPartial (t i*y) M : ℚ) : ℝ) =
      ∑ i ∈ s, (b i : ℝ)*(besselKernel (t i : ℝ) (y : ℝ)-
        (besselRationalPartial (t i*y) M : ℝ)) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [heq]
  exact hsum

run_cmd do
  for declaration in #[``finite_bessel_combination_uniform_error] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
