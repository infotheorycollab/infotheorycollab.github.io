import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.MeasurableCausalEntropy
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.BinaryOperationalCapacity

/-! The measurable-auxiliary extension of the causal timing formula. -/

noncomputable section

open Classical MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

namespace Continuation

private lemma measurable_firstAttempt_of_pos {g : ℕ} (hg : 1 ≤ g) :
    Measurable (fun C : Continuation 0 => C.firstAttempt g) := by
  intro S _
  have heq (t : ℕ) : {C : Continuation 0 | C.firstAttempt g = t} =
      ⋃ k : ℕ, ({C : Continuation 0 | C.s k < g} ∩ {C : Continuation 0 | g ≤ C.s (k + 1)}) ∩
        {C : Continuation 0 | C.s (k + 1) = t} := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro ht
      obtain ⟨k, hlo, hhi, hsend⟩ := C.exists_edge_firstAttempt hg
      exact ⟨k, ⟨hlo, hhi⟩, hsend.symm.trans ht⟩
    · rintro ⟨k, ⟨hlo, hhi⟩, hs⟩
      exact (C.firstAttempt_eq_edge k hlo hhi).trans hs
  have hpre : (fun C : Continuation 0 => C.firstAttempt g) ⁻¹' S =
      ⋃ t : S, {C : Continuation 0 | C.firstAttempt g = (t : ℕ)} := by
    ext C
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨t, ht⟩ => ht.symm ▸ t.property⟩
  rw [hpre]
  apply MeasurableSet.iUnion
  intro t
  rw [heq]
  exact MeasurableSet.iUnion fun k =>
    ((measurableSet_lt (measurable_schedule_coordinate k) measurable_const).inter
      (measurableSet_le measurable_const (measurable_schedule_coordinate (k + 1)))).inter
      (measurable_schedule_coordinate (k + 1) (measurableSet_singleton _))

private def measurableScheduleWait (C : Continuation 0) (g : ℕ) : ℕ :=
  if g = 0 then 0 else C.firstAttempt g

private lemma measurableScheduleWait_mass (q : ℝ) (C : Continuation 0) (t : ℕ) :
    causalWaitMass q (measurableScheduleWait C) t =
      ∑' g : ℕ, if C.firstAttempt g = t then geomPMF q g else 0 := by
  unfold causalWaitMass
  apply tsum_congr
  intro g
  by_cases hg : g = 0 <;> simp [measurableScheduleWait, hg, geomPMF]

/-- First-attempt transmission makes a random schedule an actual measurable
causal timing law. -/
def toMeasurableCausalLaw (q : ℝ) (μ : ProbabilityMeasure (Continuation 0))
    (hμ : ScheduleLawFiniteMean q (μ : Measure (Continuation 0))) :
    MeasurableCausalLaw q (Continuation 0) where
  auxiliaryLaw := μ
  wait := measurableScheduleWait
  measurable_wait g := by
    by_cases h : g = 0
    · simpa only [measurableScheduleWait, h, ite_true] using
        (measurable_const : Measurable (fun _ : Continuation 0 => (0 : ℕ)))
    · simpa only [measurableScheduleWait, h, ite_false] using measurable_firstAttempt_of_pos (by omega)
  wait_ge C g hg := by
    simp only [measurableScheduleWait, show g ≠ 0 by omega, ite_false]
    exact C.firstAttempt_ge g
  finiteMean := by
    simp_rw [measurableScheduleWait_mass]
    exact hμ

theorem toMeasurableCausalLaw_rate (q : ℝ) (μ : ProbabilityMeasure (Continuation 0))
    (hμ : ScheduleLawFiniteMean q (μ : Measure (Continuation 0))) :
    (toMeasurableCausalLaw q μ hμ).mutualInfo / (toMeasurableCausalLaw q μ hμ).mean =
      scheduleLawRate q (μ : Measure (Continuation 0)) := by
  simp only [MeasurableCausalLaw.mutualInfo, MeasurableCausalLaw.mean, MeasurableCausalLaw.output,
    toMeasurableCausalLaw, measurableScheduleWait_mass, scheduleLawRate, scheduleLawMean,
    scheduleLawMutualInfo, scheduleLawOutput]

end Continuation

/-- The supremum over measurable auxiliary spaces and genuine causal waits. -/
def measurableTimingCapacity (q : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (α : Type) (m : MeasurableSpace α) (L : @MeasurableCausalLaw q α m),
    r = L.mutualInfo / L.mean}

/-- Allowing arbitrary measurable auxiliaries gives the same supremum as
the countable single-letter formula. -/
theorem measurableTimingCapacity_eq_causalTimingCapacity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    measurableTimingCapacity q = causalTimingCapacity q := by
  obtain ⟨_, _, _, μ, hμ, hOpt, _, _⟩ := scheduleMixture_attains_with_unique_output hq0 hq1
  let R := {r : ℝ | ∃ (α : Type) (m : MeasurableSpace α) (L : @MeasurableCausalLaw q α m),
    r = L.mutualInfo / L.mean}
  have hUpper : ∀ r ∈ R, r ≤ causalTimingCapacity q := by
    rintro r ⟨α, m, L, rfl⟩
    exact L.rate_le_causalTimingCapacity hq0 hq1
  have hMem : causalTimingCapacity q ∈ R := by
    refine ⟨Continuation 0, inferInstance, Continuation.toMeasurableCausalLaw q μ hμ, ?_⟩
    rw [Continuation.toMeasurableCausalLaw_rate, hOpt, causalTimingCapacity_eq_scheduleMixtureCapacity hq0 hq1]
  exact le_antisymm (csSup_le ⟨_, hMem⟩ hUpper) (le_csSup ⟨_, hUpper⟩ hMem)

/-- Eq. (3) with all measurable waiting laws, using the published coding
equivalence for the countable timing formula. -/
theorem binaryEnergyHarvestingCapacityBits_eq_measurableTimingCapacity
    (citation : Tutuncuoglu2017TimingEquivalence) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    binaryEnergyHarvestingCapacityBits q = measurableTimingCapacity q / Real.log 2 := by
  rw [measurableTimingCapacity_eq_causalTimingCapacity hq0 hq1]
  exact citation hq0 hq1

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``measurableTimingCapacity_eq_causalTimingCapacity,
      ``binaryEnergyHarvestingCapacityBits_eq_measurableTimingCapacity] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
