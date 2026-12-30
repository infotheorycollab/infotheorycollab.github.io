import InfoTheory.PaperProofs.FifoExponentialDelaySupport.Converse
import InfoTheory.PaperProofs.FifoExponentialDelaySupport.Feedback

/-!
# Feedback does not help exponential service with a fixed delay

For the service time `c + T` with `T` exponential of rate `μ` and a fixed delay `c ≥ 0`, and
for every packet rate `0 < r < 1/(c + 1/μ)`, the operational capacity without feedback of the
first-come first-served queue and `r` times the single-letter feedback value have the common
value `r log (μ (1 - r c) / r)`. For `c > 0` the service time is not memoryless.
-/

open MeasureTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.FifoExponentialDelay

open InfoTheory.Problems.TimingChannelGeneralQueue
open InfoTheory.Solutions.TimingChannelGeneralQueueSupport
open InfoTheory.PaperProofs.FifoServiceShift

noncomputable section

/-- **Capacity without feedback, paired rates.** -/
theorem noFeedbackCapacity_paired (μ c lam lamc : ℝ) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hlam : 0 < lam) (hlt : lam < μ) (hrate : 1 / lamc = 1 / lam + c) :
    queueNoFeedbackCapacity (delayedExponentialService μ c hμ hc) lamc =
      lamc * Real.log (μ / lam) := by
  have hlamc : 0 < lamc := by
    have : 0 < 1 / lamc := by rw [hrate]; positivity
    exact one_div_pos.mp this
  rw [queueNoFeedbackCapacity_delayed μ c lamc lam hμ hc hlamc hlam hrate,
    sSup_packetRates_unit (div_pos hlam hμ) ((div_lt_one hμ).mpr hlt), one_div_div]

/-- **Full-feedback value, paired rates.** The supremum is over all Borel laws of the
waiting time. -/
theorem fullFeedback_paired (μ c lam lamc : ℝ) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hlam : 0 < lam) (hlt : lam < μ) (hrate : 1 / lamc = 1 / lam + c) :
    fullFeedbackPerPacket (serviceLaw (delayedExponentialService μ c hμ hc))
        (ENNReal.ofReal (1 / lamc - (delayedExponentialService μ c hμ hc).mean)) =
      ENNReal.ofReal (Real.log (μ / lam)) := by
  rw [serviceLaw_delayed, delayedExponentialService_mean, hrate,
    show 1 / lam + c - (1 / μ + c) = 1 / lam - 1 / μ by ring]
  exact fullFeedbackPerPacket_delayed c hlam hlt

/-- **Exponential service with a fixed delay.** For every `μ > 0`, `c ≥ 0` and packet rate
`0 < r < 1/(c + 1/μ)`, the operational capacity without feedback equals
`r log (μ (1 - r c) / r)`, and `r` times the single-letter full-feedback value at the waiting
budget `1/r - 𝔼 S` has the same value, which is positive. For `c > 0` the service law is not
exponential. -/
theorem delayedExponential_noFeedbackGain (μ c r : ℝ) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hr : 0 < r) (hr' : r < 1 / (c + 1 / μ)) :
    0 < r * Real.log (μ * (1 - r * c) / r) ∧
    queueNoFeedbackCapacity (delayedExponentialService μ c hμ hc) r =
      r * Real.log (μ * (1 - r * c) / r) ∧
    ENNReal.ofReal r *
        fullFeedbackPerPacket (serviceLaw (delayedExponentialService μ c hμ hc))
          (ENNReal.ofReal (1 / r - (delayedExponentialService μ c hμ hc).mean)) =
      ENNReal.ofReal (r * Real.log (μ * (1 - r * c) / r)) ∧
    (0 < c → ¬ IsExponential (delayedExponentialService μ c hμ hc)) := by
  have hden : 0 < c + 1 / μ := add_pos_of_nonneg_of_pos hc (one_div_pos.mpr hμ)
  have h1 : c + 1 / μ < 1 / r := (lt_one_div hr hden).mp hr'
  have hrc : 0 < 1 - r * c := by
    have h2 : c < 1 / r := (lt_add_of_pos_right c (one_div_pos.mpr hμ)).trans h1
    rw [lt_div_iff₀ hr] at h2
    linarith
  let lam := r / (1 - r * c)
  have hlam : 0 < lam := div_pos hr hrc
  have hinv : 1 / lam = 1 / r - c := by
    rw [one_div_div, sub_div, mul_div_cancel_left₀ c hr.ne']
  have hlt : lam < μ := by
    rw [← one_div_lt_one_div hμ hlam, hinv]
    linarith
  have hrate : 1 / r = 1 / lam + c := by rw [hinv, sub_add_cancel]
  have hval : μ / lam = μ * (1 - r * c) / r := div_div_eq_mul_div μ r _
  have hpos : 0 < Real.log (μ / lam) := Real.log_pos ((one_lt_div hlam).mpr hlt)
  rw [← hval]
  refine ⟨mul_pos hr hpos, noFeedbackCapacity_paired μ c lam r hμ hc hlam hlt hrate, ?_, fun hc' => ?_⟩
  · rw [fullFeedback_paired μ c lam r hμ hc hlam hlt hrate, ENNReal.ofReal_mul hr.le]
  · refine not_isExponential_of_shift _ (exponentialService μ hμ) c hc' fun x => ?_
    change expPdf μ (x + c - c) = expPdf μ x
    rw [add_sub_cancel_right]

/-- With unit service rate, unit delay and one packet per three time units, the common
capacity is `(log 2)/3`. -/
theorem delayedExponential_instance :
    queueNoFeedbackCapacity (delayedExponentialService 1 1 one_pos zero_le_one) (1 / 3) =
      Real.log 2 / 3 := by
  rw [(delayedExponential_noFeedbackGain 1 1 (1 / 3) one_pos zero_le_one (by norm_num)
    (by norm_num)).2.1]
  norm_num
  ring

end

end InfoTheory.PaperProofs.FifoExponentialDelay

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.FifoExponentialDelay.delayedExponential_noFeedbackGain,
      ``InfoTheory.PaperProofs.FifoExponentialDelay.delayedExponential_instance,
      ``InfoTheory.PaperProofs.FifoExponentialDelay.noFeedbackCapacity_paired,
      ``InfoTheory.PaperProofs.FifoExponentialDelay.fullFeedback_paired,
      ``InfoTheory.PaperProofs.FifoExponentialDelay.unitCode_log_le,
      ``InfoTheory.PaperProofs.FifoExponentialDelay.waitingInformation_add_klDiv,
      ``InfoTheory.PaperProofs.FifoExponentialDelay.delayedExponentialService_pdf,
      ``InfoTheory.PaperProofs.FifoExponentialDelay.delayedExponentialService_mean] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
