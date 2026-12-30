import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
open MeasureTheory InformationTheory Real Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
  [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem test_pointwise {r : ℝ} (hr : 0 ≤ r) (z : ℝ) :
    r * z - (exp z - 1) ≤ klFun r := by
  rcases hr.eq_or_lt with h|h
  · subst r
    simp only [klFun,zero_mul]; linarith [exp_pos z]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z - log r)) hr
  rw [Real.exp_sub,Real.exp_log h,mul_div_cancel₀ _ h.ne'] at he
  unfold klFun
  linarith

/-- Unnormalized exponential test. The right side may be infinite,
including for a noiseless continuous observation. -/
theorem test_bound {F : Ω → ℝ} (hp : Integrable F P)
    (hq : Integrable (fun x => exp (F x) - 1) Q) :
    ENNReal.ofReal ((∫ x, F x ∂P) - ∫ x, (exp (F x) - 1) ∂Q) ≤ klDiv P Q := by
  by_cases h : klDiv P Q = ∞
  · rw [h]; exact le_top
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp h
  rw [← ENNReal.ofReal_toReal h]
  apply ENNReal.ofReal_le_ofReal
  rw [toReal_klDiv_eq_integral_klFun ha,← integral_toReal_rnDeriv_mul ha,
    ← integral_sub ((integrable_toReal_rnDeriv_mul_iff ha).mpr hp) hq]
  exact integral_mono (((integrable_toReal_rnDeriv_mul_iff ha).mpr hp).sub hq)
    ((integrable_klFun_rnDeriv_iff ha).mpr hi) (fun x => test_pointwise ENNReal.toReal_nonneg _)

open Lean in
run_cmd do
  for n in #[``test_pointwise, ``test_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ConditionalEpiWeakSignalThreshold
end
