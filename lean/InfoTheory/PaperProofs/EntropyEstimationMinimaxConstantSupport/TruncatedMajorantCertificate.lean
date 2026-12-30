import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalQuadrature

/-! Draft: a finite majorant certificate with truncation and a global tail. -/
open Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem affine_majorant_of_truncated_cover
    {ι : Type*} [Fintype ι] {Y K δ u v e M : ℝ}
    (hK : 0 ≤ K) (hv : 0 ≤ v) (f g : ℝ → ℝ) (node upper : ι → ℚ)
    (hn : ∀ i, (node i : ℝ) ∈ Icc 0 Y)
    (hLip : ∀ x ∈ Icc 0 Y, ∀ y ∈ Icc 0 Y, |g x-g y| ≤ K*|x-y|)
    (hcover : ∀ y ∈ Icc 0 Y, ∃ i, |y-(node i : ℝ)| ≤ δ)
    (heval : ∀ i, |g (node i)| ≤ (upper i : ℝ))
    (hcheck : ∀ i, (upper i : ℝ)+(K+v)*δ ≤ (u-e)+v*(node i : ℝ))
    (happrox : ∀ y ∈ Icc 0 Y, |f y-g y| ≤ e)
    (htail : ∀ y, Y ≤ y → |f y| ≤ M) (hM : M ≤ u+v*Y) :
    ∀ y, 0 ≤ y → |f y| ≤ u+v*y := by
  have hfinite := affine_majorant_of_finite_cover hK hv g node upper hn hLip hcover heval hcheck
  intro y hy
  by_cases hyY : y ≤ Y
  · have h1 := hfinite y ⟨hy,hyY⟩
    have h2 := happrox y ⟨hy,hyY⟩
    have h3 := abs_add_le (f y-g y) (g y)
    rw [sub_add_cancel] at h3
    linarith
  · have hY : Y ≤ y := le_of_not_ge hyY
    have hvY := mul_le_mul_of_nonneg_left hY hv
    linarith [htail y hY]

run_cmd do
  for declaration in #[``affine_majorant_of_truncated_cover] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
