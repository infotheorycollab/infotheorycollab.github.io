import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BandInverseLipschitz
import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalQuadrature

/-! Explicit finite quadrature error for the inverse-band variation. -/
open MeasureTheory Real Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- Finite left sums approximate the positive-half variation of the inverse
band with an explicit error, before the separately certified tail is added. -/
theorem bandInverse_abs_left_sum_error {l u M B R : ℝ} (hlu : l ≤ u)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Continuous f)
    (hbound : ∀ s ∈ Icc l u, |f s| ≤ M)
    (hradius : ∀ s ∈ Icc l u, |s| ≤ B) {N : ℕ} (hN : 0 < N) :
    abs ((∫ x in (0 : ℝ)..R, |bandInverse l u f x|) -
      (R/(N : ℝ))*∑ i ∈ Finset.range N, |bandInverse l u f ((i : ℝ)*(R/(N : ℝ)))|) ≤
      ((u-l)*M*B/π)*R^2/(N : ℝ) := by
  let K := (u-l)*M*B/π
  have hK : 0 ≤ K := by unfold K; positivity
  have hlip (x : ℝ) (_ : x ∈ Icc (0 : ℝ) R) (y : ℝ) (_ : y ∈ Icc (0 : ℝ) R) :
      abs (|bandInverse l u f x| - |bandInverse l u f y|) ≤ K*|x-y| :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans
      (bandInverse_lipschitz_bound hlu hM hB f hf hbound hradius x y)
  have h := lipschitz_intervalIntegral_left_sum_error hR hK hN
    (bandInverse_continuous l u f hf).abs.continuousOn hlip
  simpa only [K, sub_zero, zero_add] using h

run_cmd do
  for declaration in #[``bandInverse_abs_left_sum_error] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
