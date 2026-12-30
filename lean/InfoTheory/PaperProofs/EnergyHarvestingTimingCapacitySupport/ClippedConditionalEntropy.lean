import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedCausalLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.MeasurableCausalEntropy
import Mathlib.Analysis.Convex.Integral

/-! Conditional entropy of a measurable clipped timing law is integrable. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace ClippedCausalLaw

variable {q : ℝ} {m : ℕ} {α : Type*} [MeasurableSpace α]

/-- The entropy of the conditional row given the auxiliary. -/
def rowEntropy (L : ClippedCausalLaw q m α) (a : α) : ℝ :=
  ∑' t, negMulLog (causalWaitMass q (L.decision a) t)

private theorem continuous_timingEntropy : Continuous (negMulLog : ℝ → ℝ) := by
  unfold negMulLog
  exact Real.continuous_mul_log.neg

/-- Finite marginal mean gives integrable conditional entropy. The proof
bounds every averaged entropy column by the entropy of the same marginal mass. -/
theorem integrable_rowEntropy (L : ClippedCausalLaw q m α) (hm : 1 ≤ m)
    (hq0 : 0 < q) (hq1 : q < 1) : Integrable L.rowEntropy (L.auxiliaryLaw : Measure α) := by
  let p (t : ℕ) (a : α) := causalWaitMass q (L.decision a) t
  let f (t : ℕ) (a : α) := negMulLog (p t a)
  have hp0 (t : ℕ) (a : α) : 0 ≤ p t a := causalWaitMass_nonneg hq0 hq1 _ _
  have hp1 (t : ℕ) (a : α) : p t a ≤ 1 := causalWaitMass_le_one hq0 hq1 _ _
  have hf0 (t : ℕ) (a : α) : 0 ≤ f t a := negMulLog_nonneg (hp0 t a) (hp1 t a)
  have hfi (t : ℕ) : Integrable (f t) (L.auxiliaryLaw : Measure α) := by
    apply (integrable_const (1 : ℝ)).mono' (continuous_timingEntropy.measurable.comp
      (measurable_waitTableMass L.decision L.measurable_decision t)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun a => by
      change ‖f t a‖ ≤ 1
      rw [Real.norm_of_nonneg (hf0 t a)]
      have h := Real.negMulLog_le_one_sub_self (hp0 t a)
      rw [Real.negMulLog_eq_neg] at h
      change -(p t a * Real.log (p t a)) ≤ 1
      linarith [hp0 t a])
  have hj (t : ℕ) : (∫ a, f t a ∂(L.auxiliaryLaw : Measure α)) ≤ negMulLog (L.output t) := by
    have hp := integrable_waitTableMass L.auxiliaryLaw L.decision L.measurable_decision hq0 hq1 t
    have heq (y : ℝ) : Real.negMulLog y = negMulLog y := congrFun Real.negMulLog_eq_neg y
    have hj' := Real.concaveOn_negMulLog.le_map_integral Real.continuous_negMulLog.continuousOn
      isClosed_Ici (Filter.Eventually.of_forall (fun a => hp0 t a)) hp
      (by simpa only [Function.comp_def, heq] using hfi t)
    change (∫ a, negMulLog (p t a) ∂(L.auxiliaryLaw : Measure α)) ≤
      negMulLog (∫ a, p t a ∂(L.auxiliaryLaw : Measure α))
    simpa only [heq] using hj'
  have hSumm := ((L.outputDist hm hq0 hq1).summable_entropy L.finiteMean).of_nonneg_of_le
    (fun t => integral_nonneg (hf0 t)) hj
  exact (integrable_and_ae_summable_of_nonneg hf0 hfi hSumm).1

end ClippedCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``ClippedCausalLaw.integrable_rowEntropy
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "ClippedCausalLaw.integrable_rowEntropy depends on disallowed axioms: {extra}"
