import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-! Draft: rational affine Bessel majorants give upper bounds on the constant. -/
open Set
open scoped NNReal
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem rational_affine_upper_sound {a u v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (h : rationalSubunitBesselSpan)
    (hmajor : ∀ y : ℝ≥0, |entropyTarget y-h.val y| ≤ u+v*y) :
    entropyApproximationConstant a ≤ u+a*v := by
  have hsub : rationalSubunitBesselSpan ≤ subunitBesselSpan.restrictScalars ℚ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,rfl⟩
    apply Submodule.subset_span
    exact ⟨⟨q, q.property⟩, rfl⟩
  let g : subunitBesselSpan := ⟨h.val, hsub h.property⟩
  have hb : BddBelow (Set.range fun f : subunitBesselSpan => momentNorm a (entropyTarget_c0-f.val)) :=
    ⟨0, by rintro _ ⟨f,rfl⟩; exact momentNorm_nonneg ha _⟩
  have hc : entropyApproximationConstant a ≤ momentNorm a (entropyTarget_c0-g.val) :=
    csInf_le hb ⟨g,rfl⟩
  have hm : momentNorm a (entropyTarget_c0-g.val) ≤ u+v*a := by
    apply momentNorm_le_of_affine ha hv
    intro y
    simpa [g, entropyTarget_c0] using hmajor y
  linarith

run_cmd do
  for declaration in #[``rational_affine_upper_sound] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
