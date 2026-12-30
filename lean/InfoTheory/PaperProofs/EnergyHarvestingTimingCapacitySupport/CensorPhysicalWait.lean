import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ClippedCausalLaw

/-! Censor a physical timing law, then use the max-coupling to complete it
with immediate transmission from the cutoff onward. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace MeasurableCausalLaw

variable {q : ℝ} {α : Type*} [MeasurableSpace α]

/-- Cap the physical decision at `m` to get an experiment on clipped arrivals. -/
def censorTiming (L : MeasurableCausalLaw q α) (m : ℕ) : ClippedCausalLaw q m α where
  auxiliaryLaw := L.auxiliaryLaw
  wait a g := min (L.wait a g) m
  measurable_wait g := (measurable_of_countable (fun t : ℕ => min t m)).comp (L.measurable_wait g)
  wait_ge a g hg hm := le_min (L.wait_ge a g hg) hm
  finiteMean := by
    apply summable_of_ne_finset_zero (s := Finset.range (m + 1))
    intro t ht
    have ht' := Finset.mem_range.not.mp ht
    have h (a : α) (g : ℕ) : min (L.wait a (min g m)) m ≠ t := by
      have := min_le_right (L.wait a (min g m)) m
      omega
    simp only [waitTableOutput, causalWaitMass, h, ↓reduceIte, tsum_zero, integral_zero, mul_zero]

/-- Clipped availability computes exactly the censored original output. -/
theorem censorTiming_decision (L : MeasurableCausalLaw q α) {m : ℕ} (hm : 1 ≤ m) (a : α) (g : ℕ) :
    (L.censorTiming m).decision a g = min (L.wait a g) m := by
  change min (L.wait a (min g m)) m = min (L.wait a g) m
  by_cases h : g ≤ m
  · rw [min_eq_left h]
  · have hg : m ≤ g := by omega
    rw [min_eq_right hg, min_eq_right (L.wait_ge a m hm),
      min_eq_right (hg.trans (L.wait_ge a g (hm.trans hg)))]

/-- The physical completion transmits immediately for all tail arrivals. -/
theorem censorTiming_physicalWait_tail (L : MeasurableCausalLaw q α) {m : ℕ}
    (a : α) {g : ℕ} (hg : m ≤ g) : (L.censorTiming m).physicalWait a g = g := by
  change max (min (L.wait a (min g m)) m) g = g
  exact max_eq_right ((min_le_right _ _).trans hg)

/-- Before the cutoff the physical completion uses the original prefix wait,
with an attempt at the cutoff whenever that prefix had no available attempt. -/
theorem censorTiming_physicalWait_prefix (L : MeasurableCausalLaw q α) {m : ℕ}
    (a : α) {g : ℕ} (hg : g ≤ m) :
    (L.censorTiming m).physicalWait a g = min (L.wait a g) m := by
  change max (min (L.wait a (min g m)) m) g = _
  rw [min_eq_left hg]
  have hw : g ≤ L.wait a g := by
    cases g with
    | zero => exact Nat.zero_le _
    | succ k => exact L.wait_ge a (k + 1) (by omega)
  exact max_eq_left (le_min hw hg)

end MeasurableCausalLaw

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``MeasurableCausalLaw.censorTiming_decision, ``MeasurableCausalLaw.censorTiming_physicalWait_tail,
      ``MeasurableCausalLaw.censorTiming_physicalWait_prefix] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
