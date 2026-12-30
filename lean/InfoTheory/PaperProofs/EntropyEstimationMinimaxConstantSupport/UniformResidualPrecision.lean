import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformTargetPrecision
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.UniformBesselCombination

/-! Draft: uniform rational evaluation of target minus a finite Bessel sum. -/
open Real Finset
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem finite_residual_uniform_rational_precision {ι : Type*} (s : Finset ι)
    (b t : ι → ℚ) (ht : ∀ i ∈ s, 0 ≤ t i ∧ t i ≤ 1)
    {Y : ℚ} (hY : 0 ≤ Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ T N Mt Mb : ℕ, 1 ≤ T ∧ 0 < N ∧
      ∀ y : ℚ, 0 ≤ y → y ≤ Y →
      |(entropyTarget (y : ℝ) - ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ)) -
        ((entropyTargetRationalQuadrature (T : ℚ) y N Mt -
          ∑ i ∈ s, b i*besselRationalPartial (t i*y) Mb : ℚ) : ℝ)| < ε := by
  have hhalf : 0 < ε/2 := by linarith
  obtain ⟨T,N,Mt,hT,hN,hgeom,htarget⟩ := entropy_target_uniform_rational_precision hY hhalf
  obtain ⟨Mb,hbessel⟩ := finite_bessel_combination_uniform_precision s b t ht hY hhalf
  refine ⟨T,N,Mt,Mb,hT,hN,?_⟩
  intro y hy hyY
  have h1 := htarget y hy hyY
  have h2 := hbessel y hy hyY
  push_cast
  have htri := abs_add_le (entropyTarget (y : ℝ) -
      (entropyTargetRationalQuadrature (T : ℚ) y N Mt : ℝ))
      (-((∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ)) -
        ((∑ i ∈ s, b i*besselRationalPartial (t i*y) Mb : ℚ) : ℝ)))
  simp only [abs_neg] at htri
  push_cast at htri h2
  have heq : entropyTarget (y : ℝ) - ∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ) -
      ((entropyTargetRationalQuadrature (T : ℚ) y N Mt : ℝ) -
        ∑ i ∈ s, (b i : ℝ)*(besselRationalPartial (t i*y) Mb : ℝ)) =
      (entropyTarget (y : ℝ)-(entropyTargetRationalQuadrature (T : ℚ) y N Mt : ℝ)) +
        -((∑ i ∈ s, (b i : ℝ)*besselKernel (t i : ℝ) (y : ℝ)) -
        ∑ i ∈ s, (b i : ℝ)*(besselRationalPartial (t i*y) Mb : ℝ)) := by ring
  rw [heq]
  linarith

run_cmd do
  for declaration in #[``finite_residual_uniform_rational_precision] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
