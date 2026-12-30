import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-! Draft: near-optimal rational affine majorants may carry a uniform positive margin. -/
open Real
open scoped NNReal
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem exists_uniform_strict_rational_affine {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ h : rationalSubunitBesselSpan, ∃ u v κ : ℚ, 0 < u ∧ 0 < v ∧ 0 < κ ∧
      (∀ y : ℝ≥0, |entropyTarget y-h.val y| + (κ : ℝ) ≤ (u : ℝ)+(v : ℝ)*y) ∧
      (u : ℝ)+a*(v : ℝ) < entropyApproximationConstant a+ε := by
  obtain ⟨h,u,v,hu,hv,hmajor,hcost⟩ := exists_entropyApproximation_rational_affine ha (show 0 < ε/2 by linarith)
  obtain ⟨κ,hκ,hκε⟩ := exists_rat_btwn (show (0 : ℝ) < ε/2 by linarith)
  have hκq : (0 : ℚ) < κ := by exact_mod_cast hκ
  refine ⟨h,u+κ,v,κ,by linarith,hv,hκq,?_,?_⟩
  · intro y
    have h := hmajor y
    push_cast
    linarith
  · push_cast
    linarith

run_cmd do
  for declaration in #[``exists_uniform_strict_rational_affine] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
