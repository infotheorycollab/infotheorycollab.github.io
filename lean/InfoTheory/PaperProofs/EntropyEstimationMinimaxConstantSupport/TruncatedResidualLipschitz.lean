import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-! Draft: explicit modulus for a truncated target minus a finite Bessel combination. -/
open Real Finset
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem truncated_residual_lipschitz {ι : Type*} (s : Finset ι) (b t : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) {T x y : ℝ} (hT : 1 ≤ T) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(entropyTargetTruncated T x-∑ i ∈ s, b i*besselKernel (t i) x) -
      (entropyTargetTruncated T y-∑ i ∈ s, b i*besselKernel (t i) y)| ≤
      (Real.log T+∑ i ∈ s, |b i| *t i)*|x-y| := by
  have htarget := entropyTargetTruncated_lipschitz hT hx hy
  have hsum : |∑ i ∈ s, b i*(besselKernel (t i) x-besselKernel (t i) y)| ≤
      (∑ i ∈ s, |b i| *t i)*|x-y| := by
    calc
      _ ≤ ∑ i ∈ s, |b i*(besselKernel (t i) x-besselKernel (t i) y)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ i ∈ s, (|b i| *t i)*|x-y| := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        have h := besselKernel_lipschitz_entropyCoordinate (ht i hi) hx hy
        nlinarith [abs_nonneg (b i)]
      _ = (∑ i ∈ s, |b i| *t i)*|x-y| := by rw [Finset.sum_mul]
  have heq : (entropyTargetTruncated T x-∑ i ∈ s, b i*besselKernel (t i) x) -
      (entropyTargetTruncated T y-∑ i ∈ s, b i*besselKernel (t i) y) =
      (entropyTargetTruncated T x-entropyTargetTruncated T y) -
        ∑ i ∈ s, b i*(besselKernel (t i) x-besselKernel (t i) y) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq]
  have htri := abs_add_le (entropyTargetTruncated T x-entropyTargetTruncated T y)
    (-(∑ i ∈ s, b i*(besselKernel (t i) x-besselKernel (t i) y)))
  simp only [← sub_eq_add_neg, abs_neg] at htri
  nlinarith

run_cmd do
  for declaration in #[``truncated_residual_lipschitz] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
