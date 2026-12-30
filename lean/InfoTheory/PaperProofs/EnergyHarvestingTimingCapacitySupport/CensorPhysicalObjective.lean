import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensorPhysicalWait
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedCouplingInformation

/-! The loss in the timing objective when censoring an actual physical law
and completing its prefix by immediate transmission. -/

noncomputable section

open Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace MeasurableCausalLaw

variable {q : ℝ} {α : Type*} [MeasurableSpace α]

/-- Preserving the full prefix and capping the output costs at most the
geometric Gibbs term in mutual information minus a positive waiting cost. -/
theorem censorTiming_objective_loss (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1)
    (N : ℕ) {c : ℝ} (hc : 0 < c) (hs : 0 < (L.outputDist hq0 hq1).surv N) :
    let C := L.censorTiming (N + 1)
    L.mutualInfo - c * L.mean ≤ C.mutualInfo - c * C.mean -
      (L.outputDist hq0 hq1).surv N * Real.log (1 - Real.exp (-c)) := by
  intro C
  have hm : 1 ≤ N + 1 := by omega
  let P := L.outputDist hq0 hq1
  let R := L.conditionalOutputDist hq0 hq1
  let s := P.surv N
  have hDecision : C.decision = fun a g => min (L.wait a g) (N + 1) := by
    funext a g
    exact L.censorTiming_decision hm a g
  have hRow (a : α) (t : ℕ) (ht : t ≤ N) : causalWaitMass q (C.decision a) t = (R a).p t := by
    rw [hDecision]
    exact causalWaitMass_capped_prefix (L.wait a) ht
  have hRowEnd (a : α) : causalWaitMass q (C.decision a) (N + 1) = (R a).surv N := by
    rw [hDecision]
    exact causalWaitMass_capped_sink hq0 hq1 (L.wait a) (R a) rfl N
  have hRowTail (a : α) (t : ℕ) (ht : N + 1 < t) : causalWaitMass q (C.decision a) t = 0 := by
    rw [hDecision]
    unfold causalWaitMass
    have h (g : ℕ) : min (L.wait a g) (N + 1) ≠ t := by
      have := min_le_right (L.wait a g) (N + 1)
      omega
    simp only [h, ↓reduceIte, tsum_zero]
  have hOut (t : ℕ) (ht : t ≤ N) : C.output t = P.p t := by
    exact integral_congr_ae (Eventually.of_forall (fun a => hRow a t ht))
  have hEnd : C.output (N + 1) = s := by
    unfold ClippedCausalLaw.output
    rw [hDecision]
    exact waitTableOutput_capped_sink hq0 hq1 L.auxiliaryLaw L.wait L.measurable_wait P rfl N
  have hTail (t : ℕ) (ht : N + 1 < t) : C.output t = 0 := by
    unfold ClippedCausalLaw.output waitTableOutput
    simp only [hRowTail _ _ ht, integral_zero]
  have hH : (∑' t, negMulLog (C.output t)) =
      (∑ t ∈ Finset.range (N + 1), negMulLog (P.p t)) + negMulLog s := by
    rw [tsum_eq_sum (s := Finset.range (N + 2)) (fun t ht => by
          rw [hTail t (by have := Finset.mem_range.not.mp ht; omega), negMulLog_zero]),
      Finset.sum_range_succ, hEnd]
    congr 1
    exact Finset.sum_congr rfl (fun t ht => congrArg negMulLog (hOut t (by
      have := Finset.mem_range.mp ht
      omega)))
  have hM : C.mean = (∑ t ∈ Finset.range (N + 1), (t : ℝ) * P.p t) + ((N + 1 : ℕ) : ℝ) * s := by
    unfold ClippedCausalLaw.mean
    rw [tsum_eq_sum (s := Finset.range (N + 2)) (fun t ht => by
          rw [hTail t (by have := Finset.mem_range.not.mp ht; omega), mul_zero]),
      Finset.sum_range_succ, hEnd]
    congr 1
    exact Finset.sum_congr rfl (fun t ht => congrArg ((t : ℝ) * ·) (hOut t (by
      have := Finset.mem_range.mp ht
      omega)))
  have hCondRow (a : α) : (C.conditionalDist hm hq0 hq1 a).entropy = (R a).collapsedEntropy N := by
    change (∑' t, negMulLog (causalWaitMass q (C.decision a) t)) = _
    rw [tsum_eq_sum (s := Finset.range (N + 2)) (fun t ht => by
        rw [hRowTail a t (by have := Finset.mem_range.not.mp ht; omega), negMulLog_zero]),
      Finset.sum_range_succ, hRowEnd, DistN.collapsedEntropy]
    congr 1
    exact Finset.sum_congr rfl (fun t ht => congrArg negMulLog (hRow a t (by
      have := Finset.mem_range.mp ht
      omega)))
  obtain ⟨hRF, _, hRI⟩ := L.conditionalOutputDist_integrable hq0 hq1
  have hCond : (∫ a, (C.conditionalDist hm hq0 hq1 a).entropy ∂(C.auxiliaryLaw : Measure α)) ≤
      ∫ a, (R a).entropy ∂(L.auxiliaryLaw : Measure α) := by
    apply integral_mono_ae (C.integrable_rowEntropy hm hq0 hq1) hRI
    filter_upwards [hRF] with a ha
    change (C.conditionalDist hm hq0 hq1 a).entropy ≤ (R a).entropy
    rw [hCondRow]
    exact (R a).censored_entropy_le ha N
  have hBound := P.entropy_sub_cost_le_censor L.finiteMean N hc hs
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hBound
  change P.entropy - c * P.mean ≤
    (∑ t ∈ Finset.range (N + 1), negMulLog (P.p t)) - c * (∑ t ∈ Finset.range (N + 1), (t : ℝ) * P.p t) +
      (negMulLog s - c * ((N + 1 : ℕ) : ℝ) * s - s * Real.log (1 - Real.exp (-c))) at hBound
  change P.entropy - (∫ a, (R a).entropy ∂(L.auxiliaryLaw : Measure α)) - c * P.mean ≤
    (∑' t, negMulLog (C.output t)) - (∫ a, (C.conditionalDist hm hq0 hq1 a).entropy ∂(C.auxiliaryLaw : Measure α)) -
      c * C.mean - s * Real.log (1 - Real.exp (-c))
  rw [hH, hM]
  linarith only [hCond, hBound]

/-- Completing the censored prefix physically adds only the verified clipping
error and the expected residual time cost. -/
theorem censorTiming_physical_objective_loss (L : MeasurableCausalLaw q α)
    (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) {c : ℝ} (hc : 0 < c)
    (hs : 0 < (L.outputDist hq0 hq1).surv N) :
    let C := L.censorTiming (N + 1)
    let T := C.physicalLaw (by omega) hq0 hq1
    let ε := xGrid q (N + 1)
    (L.mutualInfo - c * L.mean) - (T.mutualInfo - c * T.mean) ≤
      -(L.outputDist hq0 hq1).surv N * Real.log (1 - Real.exp (-c)) +
        ε * (1 - Real.log ε + Real.log (1 / q)) + c * (ε / q) := by
  intro C T ε
  have hCap := L.censorTiming_objective_loss hq0 hq1 N hc hs
  have hInfo := C.mutualInfo_sub_physical_le (by omega) hq0 hq1
  have hMean := C.physicalMean_sub_le (by omega) hq0 hq1
  have hCost : c * (T.mean - C.mean) ≤ c * (ε / q) := mul_le_mul_of_nonneg_left hMean hc.le
  change C.mutualInfo - T.mutualInfo ≤ ε * (1 - Real.log ε + Real.log (1 / q)) at hInfo
  change L.mutualInfo - c * L.mean ≤ C.mutualInfo - c * C.mean -
    (L.outputDist hq0 hq1).surv N * Real.log (1 - Real.exp (-c)) at hCap
  linarith only [hCap, hInfo, hCost]

end MeasurableCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``MeasurableCausalLaw.censorTiming_objective_loss,
      ``MeasurableCausalLaw.censorTiming_physical_objective_loss] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
