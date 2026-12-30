import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.FlowMarkovLaw
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.ScheduleLawOptimality
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure


/-! Capacity and optimal output laws on probability mixtures of infinite
schedules, identified with their unit-flow formulation. -/

noncomputable section

open MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- Mutual information per expected slot of a schedule law. -/
def scheduleLawRate (q : ℝ) (μ : Measure (Continuation 0)) : ℝ :=
  scheduleLawMutualInfo q μ / scheduleLawMean q μ

/-- The supremum over all probability mixtures of finite aggregate mean. -/
def scheduleMixtureCapacity (q : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ μ : ProbabilityMeasure (Continuation 0),
    ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) ∧
      v = scheduleLawRate q (μ : Measure (Continuation 0))}

theorem scheduleLawRate_eq_flow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ] (hμ : ScheduleLawFiniteMean q μ) :
    scheduleLawRate q μ = (Continuation.flowOfMeasure q μ).rate := by
  unfold scheduleLawRate DAGFlow.rate
  rw [scheduleLawMutualInfo_eq_flow hq0 hq1 μ hμ, scheduleLawMean_eq_flow]

/-- The Markov law realizes the output, the mean, and the information rate of
any finite-mean unit flow. -/
theorem DAGFlow.markovScheduleLaw_functionals {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (F : DAGFlow q) (hF : F.FiniteMean) :
    ScheduleLawFiniteMean q F.markovScheduleLaw ∧
      (∀ j, scheduleLawOutput q F.markovScheduleLaw j = F.outP j) ∧
      scheduleLawMean q F.markovScheduleLaw = F.mean ∧
      scheduleLawMutualInfo q F.markovScheduleLaw = F.mutualInfo := by
  let G := Continuation.flowOfMeasure q F.markovScheduleLaw
  have hp (j : ℕ) : G.outP j = F.outP j := by
    unfold G DAGFlow.outP
    simp_rw [F.markovScheduleLaw_flow]
  have hG : G.FiniteMean := by
    unfold DAGFlow.FiniteMean at hF ⊢
    simpa only [hp] using hF
  have hμ := (scheduleLawFiniteMean_iff q F.markovScheduleLaw).mpr hG
  refine ⟨hμ, fun j => (scheduleLawOutput_eq_flow q F.markovScheduleLaw j).trans (hp j), ?_, ?_⟩
  · rw [scheduleLawMean_eq_flow]
    change G.mean = F.mean
    simp only [DAGFlow.mean, hp]
  · rw [scheduleLawMutualInfo_eq_flow hq0 hq1 _ hμ]
    change G.mutualInfo = F.mutualInfo
    have hc : G.condEnt = F.condEnt := by
      unfold G DAGFlow.condEnt
      simp_rw [F.markovScheduleLaw_flow]
    simp only [DAGFlow.mutualInfo, DAGFlow.margEnt, hp, hc]

/-- The measure and DAG-flow rate suprema are equal, including all measures
on infinite schedules of finite aggregate mean. -/
theorem scheduleMixtureCapacity_eq_capNats {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    scheduleMixtureCapacity q = capNats q := by
  unfold scheduleMixtureCapacity capNats
  congr 1
  ext x
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨Continuation.flowOfMeasure q (μ : Measure (Continuation 0)),
      (scheduleLawFiniteMean_iff q _).mp hμ, scheduleLawRate_eq_flow hq0 hq1 _ hμ⟩
  · rintro ⟨F, hF, rfl⟩
    obtain ⟨hμ, _, hm, hi⟩ := F.markovScheduleLaw_functionals hq0 hq1 hF
    refine ⟨⟨F.markovScheduleLaw, inferInstance⟩, hμ, ?_⟩
    change F.rate = scheduleLawRate q F.markovScheduleLaw
    rw [scheduleLawRate, hm, hi]
    rfl

/-- An optimal schedule law exists. Its output law is shared by all optimal
schedule laws and by all optimizing flows. -/
theorem scheduleMixture_attains_with_unique_output {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ P : DAGFlow q, P.FiniteMean ∧ lagrangian q P = 0 ∧
      ∃ μ : ProbabilityMeasure (Continuation 0),
        ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) ∧
        scheduleLawRate q (μ : Measure (Continuation 0)) = scheduleMixtureCapacity q ∧
        (∀ j, scheduleLawOutput q (μ : Measure (Continuation 0)) j = P.outP j) ∧
        ∀ ν : ProbabilityMeasure (Continuation 0),
          ScheduleLawFiniteMean q (ν : Measure (Continuation 0)) →
          scheduleLawRate q (ν : Measure (Continuation 0)) = scheduleMixtureCapacity q →
          ∀ j, scheduleLawOutput q (ν : Measure (Continuation 0)) j = P.outP j := by
  obtain ⟨_, P, hP, hPopt, huniq, _, _, _, _⟩ :=
    proposition2_attainment_of_exists hq0 hq1 (capNats_attained_flow hq0 hq1)
  obtain ⟨hμ, hp, hm, hi⟩ := P.markovScheduleLaw_functionals hq0 hq1 hP
  refine ⟨P, hP, hPopt, ⟨P.markovScheduleLaw, inferInstance⟩, hμ, ?_, hp, ?_⟩
  · change scheduleLawRate q P.markovScheduleLaw = _
    rw [scheduleLawRate, hm, hi, scheduleMixtureCapacity_eq_capNats hq0 hq1]
    have hmean : 0 < P.mean :=
      one_pos.trans_le ((P.toDistN hq0 hq1).mean_ge_one hP)
    exact (div_eq_iff hmean.ne').mpr (sub_eq_zero.mp hPopt)
  · intro ν hν hνopt j
    have hF := (scheduleLawFiniteMean_iff q (ν : Measure (Continuation 0))).mp hν
    rw [scheduleLawRate_eq_flow hq0 hq1 _ hν, scheduleMixtureCapacity_eq_capNats hq0 hq1] at hνopt
    let F := Continuation.flowOfMeasure q (ν : Measure (Continuation 0))
    have hm : 0 < F.mean := one_pos.trans_le ((F.toDistN hq0 hq1).mean_ge_one hF)
    have ho : lagrangian q F = 0 :=
      sub_eq_zero.mpr ((div_eq_iff hm.ne').mp hνopt)
    exact (scheduleLawOutput_eq_flow q _ j).trans (huniq F hF ho j)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for result in [``scheduleMixtureCapacity_eq_capNats, ``scheduleMixture_attains_with_unique_output] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
