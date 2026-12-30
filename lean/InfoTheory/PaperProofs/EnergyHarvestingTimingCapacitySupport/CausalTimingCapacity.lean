import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalFlowRefinement
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FiniteScheduleCausal
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleApproximation
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleCapacityFlow

/-! Capacity of causal timing strategies with countable auxiliary alphabets.
The journal theorem of Tutuncuoglu et al. identifies this supremum with
the timing capacity in its operational coding formulation. -/

noncomputable section

open scoped BigOperators Topology
open Classical Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The supremum in Tutuncuoglu et al. (2017), Theorem 1, Eq. (9), expressed
in nats per slot and with the geometric availability shifted to positive times. -/
def causalTimingCapacity (q : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ D : DiscreteStrategy q, r = D.rate}

/-- The countable causal timing supremum equals the supremum over unit flows
and hence the maximum over finite-mean infinite schedule laws. -/
theorem causalTimingCapacity_eq_capNats {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    causalTimingCapacity q = capNats q := by
  let R := {r : ℝ | ∃ D : DiscreteStrategy q, r = D.rate}
  have hUpper : ∀ r ∈ R, r ≤ capNats q := by
    rintro r ⟨D, rfl⟩
    exact D.rate_le_flowCapacity hq0 hq1
  have hB : BddAbove R := ⟨capNats q, hUpper⟩
  obtain ⟨_, _, _, μ, hμ, hμopt, _, _⟩ := scheduleMixture_attains_with_unique_output hq0 hq1
  obtain ⟨ν, _, hfinite, _, hν⟩ := Continuation.exists_finite_schedule_rate_approximation hq0 hq1 μ hμ
  have hmem (n : ℕ) : scheduleLawRate q (ν n : Measure (Continuation 0)) ∈ R := by
    obtain ⟨ι, hι, a, C, ha, ha_sum, hC, heq⟩ := hfinite n
    letI : Fintype ι := hι
    let D := Continuation.finiteScheduleStrategy q a C ha ha_sum hC
    have hrate := Continuation.finiteScheduleStrategy_rate hq0 hq1 a C ha ha_sum hC
    refine ⟨D, ?_⟩
    rw [heq]
    exact hrate.symm
  change sSup R = capNats q
  apply le_antisymm (csSup_le ⟨_, hmem 0⟩ hUpper)
  rw [← scheduleMixtureCapacity_eq_capNats hq0 hq1, ← hμopt]
  exact le_of_tendsto hν (Eventually.of_forall (fun n => le_csSup hB (hmem n)))

theorem causalTimingCapacity_eq_scheduleMixtureCapacity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    causalTimingCapacity q = scheduleMixtureCapacity q :=
  (causalTimingCapacity_eq_capNats hq0 hq1).trans (scheduleMixtureCapacity_eq_capNats hq0 hq1).symm

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``causalTimingCapacity_eq_capNats
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "causalTimingCapacity_eq_capNats depends on disallowed axioms: {extra}"
