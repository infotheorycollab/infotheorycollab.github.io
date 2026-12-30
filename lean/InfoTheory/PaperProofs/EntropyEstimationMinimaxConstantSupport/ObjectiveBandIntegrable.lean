import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.ObjectiveUniformTransfer

/-! The inverse-cube objective is integrable for continuous spectra on positive bands. -/
open MeasureTheory Real Set
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

theorem objective_band_intervalIntegrable {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (f : ℝ → ℝ) (hf : Continuous f) :
    IntervalIntegrable (fun s => f s*s^(-(3 : ℝ))) volume l u := by
  have hc : ContinuousOn (fun s : ℝ => f s*(1/s^3)) (Icc l u) := by
    apply hf.continuousOn.mul
    apply continuousOn_const.div (continuous_id.pow 3).continuousOn
    intro s hs
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le hl hs.1))
  have he (s : ℝ) (hs : s ∈ Icc l u) : s^(-(3 : ℝ)) = 1/s^3 := by
    have hs' : 0 ≤ s := (le_of_lt hl).trans hs.1
    rw [Real.rpow_neg hs']
    simp [one_div]
  have hc' : ContinuousOn (fun s : ℝ => f s*s^(-(3 : ℝ))) (Icc l u) := by
    apply hc.congr
    intro s hs
    change f s*s^(-(3 : ℝ)) = f s*(1/s^3)
    rw [he s hs]
  apply ContinuousOn.intervalIntegrable
  simpa [uIcc_of_le hlu] using hc'

run_cmd do
  for declaration in #[``objective_band_intervalIntegrable] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
