import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalTimingCapacity

/-! Attainment and variational characterization for the schedule-mixture
problem at the single-letter causal timing capacity. -/

noncomputable section

open scoped BigOperators Topology
open Classical Filter MeasureTheory

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The schedule-law objective at the causal timing capacity. -/
def causalScheduleObjective (q : ℝ) (μ : Measure (Continuation 0)) : ℝ :=
  scheduleLawMutualInfo q μ - causalTimingCapacity q * scheduleLawMean q μ

private lemma causalScheduleObjective_eq_flow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (μ : Measure (Continuation 0)) [IsProbabilityMeasure μ] (hμ : ScheduleLawFiniteMean q μ) :
    causalScheduleObjective q μ = lagrangian q (Continuation.flowOfMeasure q μ) := by
  unfold causalScheduleObjective lagrangian
  rw [causalTimingCapacity_eq_capNats hq0 hq1, scheduleLawMean_eq_flow,
    scheduleLawMutualInfo_eq_flow hq0 hq1 μ hμ]

/-- Proposition 2 of the manuscript, on general probability measures over
actual infinite attempt schedules. -/
theorem proposition2_causal_schedule_attainment {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ μ : ProbabilityMeasure (Continuation 0),
      ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) →
      ∃ ν : ℕ → ProbabilityMeasure (Continuation 0),
        (∀ n, ∃ S : Finset (Continuation 0), (ν n : Measure (Continuation 0)) (↑S)ᶜ = 0) ∧
        (∀ n, ScheduleLawFiniteMean q (ν n : Measure (Continuation 0))) ∧
        Tendsto (fun n => scheduleLawRate q (ν n : Measure (Continuation 0))) atTop
          (𝓝 (scheduleLawRate q (μ : Measure (Continuation 0))))) ∧
    scheduleMixtureCapacity q = causalTimingCapacity q ∧
    (0 < causalTimingCapacity q ∧ causalTimingCapacity q < Real.log 2) ∧
    sSup {r : ℝ | ∃ μ : ProbabilityMeasure (Continuation 0),
      ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) ∧
      r = causalScheduleObjective q (μ : Measure (Continuation 0))} = 0 ∧
    ∃ μ : ProbabilityMeasure (Continuation 0),
      ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) ∧
      causalScheduleObjective q (μ : Measure (Continuation 0)) = 0 ∧
      let p := scheduleLawOutput q (μ : Measure (Continuation 0))
      let c := causalTimingCapacity q
      (∀ ν : ProbabilityMeasure (Continuation 0),
        ScheduleLawFiniteMean q (ν : Measure (Continuation 0)) →
        causalScheduleObjective q (ν : Measure (Continuation 0)) = 0 →
        scheduleLawOutput q (ν : Measure (Continuation 0)) = p) ∧
      (∀ t, 1 ≤ t → 0 < p t) ∧
      (∀ ν : ProbabilityMeasure (Continuation 0),
        ScheduleLawFiniteMean q (ν : Measure (Continuation 0)) →
        (∑' t, bregman (scheduleLawOutput q (ν : Measure (Continuation 0)) t) (p t)) ≤
          -causalScheduleObjective q (ν : Measure (Continuation 0))) ∧
      (∀ S : Continuation 0, (S.pathFlow q).FiniteMean →
        (∑' t, bregman ((S.pathFlow q).outP t) (p t)) ≤ c * (S.pathFlow q).mean) ∧
      (∀ᵐ S : Continuation 0 ∂(μ : Measure (Continuation 0)),
        (∑' t, bregman ((S.pathFlow q).outP t) (p t)) = c * (S.pathFlow q).mean) ∧
      (∀ t, 1 ≤ t → (1 - xGrid q t) * zPotential c p t ≤
        binEnt (xGrid q t) + xGrid q t * geomEnt q + c * xGrid q t * ((t : ℝ) + 1 / q)) ∧
      limsup (zPotential c p) atTop ≤ 0 := by
  obtain ⟨hclt, P, hP, hPopt, hUniq, hpos, hvar, hzt, hlim⟩ :=
    proposition2_attainment_of_exists hq0 hq1 (capNats_attained_flow hq0 hq1)
  obtain ⟨hμ, hOut, hm, hi⟩ := P.markovScheduleLaw_functionals hq0 hq1 hP
  let μ : ProbabilityMeasure (Continuation 0) := ⟨P.markovScheduleLaw, inferInstance⟩
  have hcap := causalTimingCapacity_eq_capNats hq0 hq1
  have hp : scheduleLawOutput q (μ : Measure (Continuation 0)) = P.outP := funext hOut
  have hμOpt : causalScheduleObjective q (μ : Measure (Continuation 0)) = 0 := by
    change scheduleLawMutualInfo q P.markovScheduleLaw -
      causalTimingCapacity q * scheduleLawMean q P.markovScheduleLaw = 0
    rwa [hm, hi, hcap]
  refine ⟨?_, (causalTimingCapacity_eq_scheduleMixtureCapacity hq0 hq1).symm, ?_, ?_, ?_⟩
  · intro ν hν
    obtain ⟨νn, hsupport, _, hfin, hconv⟩ :=
      Continuation.exists_finite_schedule_rate_approximation hq0 hq1 ν hν
    exact ⟨νn, hsupport, hfin, hconv⟩
  · simpa only [hcap] using hclt
  · let R := {r : ℝ | ∃ ν : ProbabilityMeasure (Continuation 0),
        ScheduleLawFiniteMean q (ν : Measure (Continuation 0)) ∧
        r = causalScheduleObjective q (ν : Measure (Continuation 0))}
    have hZero : (0 : ℝ) ∈ R := ⟨μ, hμ, hμOpt.symm⟩
    have hUpper : ∀ r ∈ R, r ≤ 0 := by
      rintro r ⟨ν, hν, rfl⟩
      rw [causalScheduleObjective_eq_flow hq0 hq1 _ hν]
      exact lagrangian_nonpos hq0 hq1 _ ((scheduleLawFiniteMean_iff q _).mp hν)
    exact le_antisymm (csSup_le ⟨0, hZero⟩ hUpper) (le_csSup ⟨0, hUpper⟩ hZero)
  · refine ⟨μ, hμ, hμOpt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ν hν hνOpt
      rw [causalScheduleObjective_eq_flow hq0 hq1 _ hν] at hνOpt
      funext t
      rw [hp, scheduleLawOutput_eq_flow]
      exact hUniq _ ((scheduleLawFiniteMean_iff q _).mp hν) hνOpt t
    · simpa only [hp] using hpos
    · intro ν hν
      rw [hp, causalScheduleObjective_eq_flow hq0 hq1 _ hν]
      simp_rw [scheduleLawOutput_eq_flow]
      exact hvar _ ((scheduleLawFiniteMean_iff q _).mp hν)
    · intro S hS
      rw [hp, hcap]
      have h := hvar (S.pathFlow q) hS
      change ((S.pathFlow q).toDistN hq0 hq1).klDiv (P.toDistN hq0 hq1) ≤ _
      simpa only [lagrangian, S.pathFlow_mutualInfo q, zero_sub, neg_neg] using h
    · obtain ⟨P', hP', hP'opt, _, _, hae⟩ := scheduleLaw_optimal_bellman_identity hq0 hq1
      have hOut' : P'.outP = P.outP := funext (hUniq P' hP' hP'opt)
      have hEq : scheduleLawMutualInfo q (μ : Measure (Continuation 0)) =
          capNats q * scheduleLawMean q (μ : Measure (Continuation 0)) := by
        rw [← hcap]
        exact sub_eq_zero.mp hμOpt
      filter_upwards [hae (μ : Measure (Continuation 0)) hμ hEq] with S hS
      rw [hp, hcap]
      change (∑' t, bregman ((S.pathFlow q).outP t) (P'.outP t)) = _ at hS
      simpa only [hOut'] using hS
    · simpa only [hp, hcap] using hzt
    · simpa only [hp, hcap] using hlim

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  let axioms ← collectAxioms ``proposition2_causal_schedule_attainment
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "proposition2_causal_schedule_attainment depends on disallowed axioms: {extra}"
