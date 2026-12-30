import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformTargetPrecisionTail
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformBesselCombination

/-! Draft: a truncated residual has uniformly accurate rational samples and small truncation error. -/
open Real Finset
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem truncated_residual_uniform_rational_precision {ι : Type*} (s : Finset ι)
    (b t : ι → ℚ) (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1)
    {Y : ℚ} (hY : 0 ≤ Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ T N Mt Mb : ℕ, 1 ≤ T ∧ 0 < N ∧ 1/(T : ℝ) < ε/9 ∧
      ∀ y : ℚ, 0 ≤ y → y ≤ Y →
      |(entropyTargetTruncated (T : ℝ) (y : ℝ) - ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ)) -
        ((entropyTargetRationalQuadrature (T : ℚ) y N Mt -
          ∑ i ∈ s, b i*besselRationalPartial (t i*y) Mb : ℚ) : ℝ)| < ε := by
  have hthird : 0 < ε/3 := by linarith
  obtain ⟨T,N,Mt,hT,hN,hgeom,htail,htarget⟩ :=
    entropy_target_uniform_rational_precision_with_tail hY hthird
  obtain ⟨Mb,hbessel⟩ := finite_bessel_combination_uniform_precision s b t ht hY hthird
  have hTreal : (1 : ℝ) ≤ T := by exact_mod_cast hT
  refine ⟨T,N,Mt,Mb,hT,hN,by linarith,?_⟩
  intro y hy hyY
  have h1 := htarget y hy hyY
  have h2 := hbessel y hy hyY
  have h3 := entropyTargetTruncated_abs_error hTreal (y : ℝ)
  have htri1 := abs_add_le (entropyTargetTruncated (T : ℝ) (y : ℝ)-entropyTarget (y : ℝ))
    (entropyTarget (y : ℝ)-(entropyTargetRationalQuadrature (T : ℚ) y N Mt : ℝ))
  have htri2 := abs_add_le (entropyTargetTruncated (T : ℝ) (y : ℝ)-
      (entropyTargetRationalQuadrature (T : ℚ) y N Mt : ℝ))
    (-((∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ)) -
      ((∑ i ∈ s, b i*besselRationalPartial (t i*y) Mb : ℚ) : ℝ)))
  simp only [abs_neg, abs_sub_comm (entropyTargetTruncated (T : ℝ) (y : ℝ)) (entropyTarget (y : ℝ))] at htri1 htri2
  push_cast at h2 htri2 ⊢
  have heq1 : entropyTargetTruncated (T : ℝ) (y : ℝ)-
      (entropyTargetRationalQuadrature (T : ℚ) y N Mt : ℝ) =
      (entropyTargetTruncated (T : ℝ) (y : ℝ)-entropyTarget (y : ℝ)) +
      (entropyTarget (y : ℝ)-(entropyTargetRationalQuadrature (T : ℚ) y N Mt : ℝ)) := by ring
  have heq2 : entropyTargetTruncated (T : ℝ) (y : ℝ) -
      ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ) -
      ((entropyTargetRationalQuadrature (T : ℚ) y N Mt : ℝ) -
       ∑ i ∈ s, (b i : ℝ)*(besselRationalPartial (t i*y) Mb : ℝ)) =
      (entropyTargetTruncated (T : ℝ) (y : ℝ)-(entropyTargetRationalQuadrature (T : ℚ) y N Mt : ℝ)) +
      -((∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ)) -
       ∑ i ∈ s, (b i : ℝ)*(besselRationalPartial (t i*y) Mb : ℝ)) := by ring
  rw [heq2]
  rw [← heq1] at htri1
  linarith

run_cmd do
  for declaration in #[``truncated_residual_uniform_rational_precision] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
