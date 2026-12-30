import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.BandFourierIdentification

/-! A compact band reduces the witness's tail objective to a finite interval. -/
open MeasureTheory Real Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem banded_witness_tail_eq_interval (ν : SignedMeasure ℝ)
    {L U l u : ℝ} (hl : 1 < l) (hlL : l < L) (hLU : L < U) (hUu : U < u)
    (hgap : ∀ s : ℝ, |s| ≤ L → realSignedCosineTransform ν s = 0)
    (hband : ∀ s : ℝ, U < |s| → realSignedCosineTransform ν s = 0) :
    realCosineTail ν 1 = ∫ s in l..u, realSignedCosineTransform ν s * s^(-(3 : ℝ)) := by
  have hlu : l ≤ u := by linarith
  unfold realCosineTail
  rw [intervalIntegral.integral_of_le hlu]
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
  · intro s hs
    exact lt_trans hl hs.1
  · filter_upwards [] with s hs
    have hsone : 1 < s := hs.1
    have hspos : 0 < s := by linarith
    have habs : |s| = s := abs_of_pos hspos
    have hzero : realSignedCosineTransform ν s = 0 := by
      by_cases hsl : s ≤ l
      · apply hgap
        rw [habs]
        linarith
      · apply hband
        rw [habs]
        have hsu : u < s := by
          by_contra hnot
          apply hs.2
          exact ⟨lt_of_not_ge hsl, le_of_not_gt hnot⟩
        linarith
    simp [hzero]

run_cmd do
  for declaration in #[``banded_witness_tail_eq_interval] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
