import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.StationaryQueueRateBalance
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! The actual independent slot law at the priority endpoint (p₂=1). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

noncomputable section

/-- Access parameters at the priority face: user 1 is silent with
probability `clear`, and user 3 attempts with probability `contend`. -/
structure PriorityFaceAccess where
  clear : unitInterval
  contend : unitInterval
  clear_pos : 0 < (clear : ℝ)
  contend_pos : 0 < (contend : ℝ)
  contend_lt : (contend : ℝ) < 1

abbrev PriorityFaceQueues := ℕ × ℕ
abbrev PriorityFaceBits := Bool × Bool
abbrev PriorityFaceSample := PriorityFaceQueues × (PriorityFaceBits × PriorityFaceQueues)

def priorityBitMeasure (p : unitInterval) : Measure Bool := bernoulliMeasure true false p

instance (p : unitInterval) : IsProbabilityMeasure (priorityBitMeasure p) := by
  unfold priorityBitMeasure
  infer_instance

theorem priority_integral_bits (p : unitInterval) (f : Bool → ℝ) :
    (∫ b, f b ∂priorityBitMeasure p) =
      (p : ℝ) * f true + (1 - (p : ℝ)) * f false := by
  simpa [priorityBitMeasure, smul_eq_mul] using
    integral_bernoulliMeasure true false p f

def priorityAccessMeasure (P : PriorityFaceAccess) : Measure PriorityFaceBits :=
  (priorityBitMeasure P.clear).prod (priorityBitMeasure P.contend)

instance (P : PriorityFaceAccess) : IsProbabilityMeasure (priorityAccessMeasure P) := by
  unfold priorityAccessMeasure
  infer_instance

def prioritySlotMeasure (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) :
    Measure PriorityFaceSample :=
  π.toMeasure.prod ((priorityAccessMeasure P).prod (A2.toMeasure.prod A3.toMeasure))

instance (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues) (A2 A3 : PMF ℕ) :
    IsProbabilityMeasure (prioritySlotMeasure P π A2 A3) := by
  unfold prioritySlotMeasure
  infer_instance

/-- User 2 transmits whenever busy, and wins if user 1 is silent and
user 3 is either idle or does not attempt. -/
def priorityDeparture2 (q : PriorityFaceQueues) (b : PriorityFaceBits) : ℕ :=
  if b.1 = true ∧ q.1 ≠ 0 ∧ (q.2 = 0 ∨ b.2 = false) then 1 else 0

/-- User 3 can succeed only when its queue is busy and queue 2 is idle. -/
def priorityDeparture3 (q : PriorityFaceQueues) (b : PriorityFaceBits) : ℕ :=
  if b.1 = true ∧ b.2 = true ∧ q.1 = 0 ∧ q.2 ≠ 0 then 1 else 0

def priorityPostService (q : PriorityFaceQueues) (b : PriorityFaceBits) :
    PriorityFaceQueues :=
  (q.1 - priorityDeparture2 q b, q.2 - priorityDeparture3 q b)

def priorityNextQueues (z : PriorityFaceSample) : PriorityFaceQueues :=
  let q := priorityPostService z.1 z.2.1
  (q.1 + z.2.2.1, q.2 + z.2.2.2)

def priorityInvariant (P : PriorityFaceAccess) (π : PMF PriorityFaceQueues)
    (A2 A3 : PMF ℕ) : Prop :=
  (prioritySlotMeasure P π A2 A3).map priorityNextQueues = π.toMeasure

def priorityFastNext (n : ℕ) (b : Bool) (a : ℕ) : ℕ :=
  n - (if b then 1 else 0) + a

def priorityFastMeasure (P : PriorityFaceAccess) (A2 : PMF ℕ) : Measure (Bool × ℕ) :=
  (priorityBitMeasure P.clear).prod A2.toMeasure

instance (P : PriorityFaceAccess) (A2 : PMF ℕ) :
    IsProbabilityMeasure (priorityFastMeasure P A2) := by
  unfold priorityFastMeasure
  infer_instance

def priorityFastAverage (P : PriorityFaceAccess) (A2 : PMF ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∫ z, f (priorityFastNext n z.1 z.2) ∂priorityFastMeasure P A2

def priorityIdleTest (f : ℕ → ℝ) (q : PriorityFaceQueues) : ℝ :=
  if q.2 = 0 then f q.1 else 0

def priorityIdleAverage (π : PMF PriorityFaceQueues) (f : ℕ → ℝ) : ℝ :=
  ∫ q, priorityIdleTest f q ∂π.toMeasure

/-- Uniformly bounded real tests are integrable on the finite discrete
measures used by the priority model. -/
theorem priority_integrable_bound {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] [Countable X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) : Integrable f μ := by
  refine (integrable_const |C|).mono' Measurable.of_discrete.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [← Real.norm_eq_abs]
  exact (h x).trans (le_abs_self C)

open Lean Elab Command in
run_cmd do
  for n in [``PriorityFaceAccess, ``priority_integral_bits, ``priorityAccessMeasure,
      ``prioritySlotMeasure, ``priorityDeparture2, ``priorityDeparture3,
      ``priorityPostService, ``priorityNextQueues, ``priorityInvariant,
      ``priorityFastNext, ``priorityFastMeasure, ``priorityFastAverage,
      ``priorityIdleTest, ``priorityIdleAverage, ``priority_integrable_bound] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
