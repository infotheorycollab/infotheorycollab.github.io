import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CensoredOptimum
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalPhaseAttainment

/-! The fixed-output optimum and uniqueness in Theorem 1(1). -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The greedy earliest-first flow is the unique mutual-information
maximizer at each prescribed feasible finite-mean output. -/
theorem earliestFirst_fixedOutput_flow_optimal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (p : DistN) (hp : p.Feasible q) (hmean : p.FiniteMean)
    (F : DAGFlow q) (hout : ∀ t, F.outP t = p.p t) :
    let E := efFlow hq0 hq1 p hp
    F.mutualInfo ≤ E.mutualInfo ∧
      (F.mutualInfo = E.mutualInfo → ∀ i j, F.pi i j = E.pi i j) := by
  intro E
  have hEout (t : ℕ) : E.outP t = p.p t := efFlow_outP hq0 hq1 p hp t
  have hF : F.FiniteMean := by simpa only [DAGFlow.FiniteMean, DistN.FiniteMean, hout] using hmean
  have hE : E.FiniteMean := by simpa only [DAGFlow.FiniteMean, DistN.FiniteMean, hEout] using hmean
  have hEqOut (t : ℕ) : E.outP t = F.outP t := (hEout t).trans (hout t).symm
  have hncout (m : ℕ) : (E.censor m).NonCrossing := by
    intro i h j k hih hhj hjk hk
    exact E.censor_nonCrossing (efFlow_nonCrossing hq0 hq1 p hp) m hih hhj hjk hk
  have hCout (m j : ℕ) (_ : 1 ≤ j) (hj : j ≤ m + 1) :
      (E.censor m).outP j = (F.censor m).outP j := by
    by_cases hj' : j ≤ m
    · rw [E.censor_outP_eq hj', F.censor_outP_eq hj', hEqOut]
    · have he : j = m + 1 := by omega
      rw [he, E.censor_outP_sink hq0 hq1, F.censor_outP_sink hq0 hq1]
      simp only [DistN.surv, DAGFlow.toDistN, hEqOut]
  have hOpt (m : ℕ) := (F.censor m).noncrossing_optimal_with_penalty hq0 hq1 (E.censor m) (hncout m) (hCout m)
  refine ⟨?_, ?_⟩
  · apply sub_nonneg.mp
    exact E.mutualInfo_gap_of_censor_gap hq0 hq1 F hE hF hEqOut
      (Eventually.of_forall (fun m => sub_nonneg.mpr (hOpt m).1))
  · intro hMI
    by_contra hneq
    have hnc : ¬ F.NonCrossing := fun h => hneq (nonCrossing_unique_eq_efFlow hq0 hq1 p hp F hout h)
    unfold DAGFlow.NonCrossing at hnc
    push_neg at hnc
    obtain ⟨i, h, j, k, hih, hhj, hjk, h₁, h₂⟩ := hnc
    let δ := min (F.pi i k) (F.pi h j) * crossingPenalty (xGrid q i) (xGrid q h) (xGrid q j) (xGrid q k)
    have hδ : 0 < δ := mul_pos
      (lt_min (lt_of_le_of_ne (F.nonneg _ _) (Ne.symm h₁)) (lt_of_le_of_ne (F.nonneg _ _) (Ne.symm h₂)))
      (crossingPenalty_pos (xGrid_pos hq1 k).le (xGrid_strictAnti hq0 hq1 hjk)
        (xGrid_strictAnti hq0 hq1 hhj) (xGrid_strictAnti hq0 hq1 hih))
    have hCuts : ∀ᶠ m in atTop, δ ≤ (F.censor m).condEnt - (E.censor m).condEnt := by
      refine (eventually_ge_atTop k).mono (fun m hm => ?_)
      have hBound := (hOpt m).2 i h j k hih hhj hjk (by omega)
      simpa only [δ, DAGFlow.censor, hm, show j ≤ m by omega, show i ≤ m by omega,
        show h ≤ m by omega, censoredGrid, ↓reduceIte] using hBound
    have hLim := E.mutualInfo_gap_of_censor_gap hq0 hq1 F hE hF hEqOut hCuts
    linarith

/-- Theorem 1(1) in the schedule-law model. The actual uniform-phase law
attains the optimum and every maximizing law has its same edge flow. -/
theorem theorem1_earliestFirst_fixedOutput_optimal {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (p : DistN) (hp : p.Feasible q) (hmean : p.FiniteMean) :
    let E := efFlow hq0 hq1 p hp
    let μ := phaseScheduleLaw E (efFlow_bCum_tendsto_atTop hq0 hq1 p hp)
    ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) ∧
      (∀ t, scheduleLawOutput q (μ : Measure (Continuation 0)) t = p.p t) ∧
      ∀ ν : ProbabilityMeasure (Continuation 0),
        ScheduleLawFiniteMean q (ν : Measure (Continuation 0)) →
        (∀ t, scheduleLawOutput q (ν : Measure (Continuation 0)) t = p.p t) →
        scheduleLawMutualInfo q (ν : Measure (Continuation 0)) ≤ scheduleLawMutualInfo q (μ : Measure (Continuation 0)) ∧
        (scheduleLawMutualInfo q (ν : Measure (Continuation 0)) = scheduleLawMutualInfo q (μ : Measure (Continuation 0)) →
          ∀ i j, (Continuation.flowOfMeasure q (ν : Measure (Continuation 0))).pi i j = E.pi i j) := by
  intro E μ
  obtain ⟨hμ, hout, _, hi⟩ := earliestFirst_phaseScheduleLaw_functionals hq0 hq1 p hp hmean
  refine ⟨hμ, hout, fun ν hν hνOut => ?_⟩
  let F := Continuation.flowOfMeasure q (ν : Measure (Continuation 0))
  have hF (t : ℕ) : F.outP t = p.p t := (scheduleLawOutput_eq_flow q _ t).symm.trans (hνOut t)
  rw [hi, scheduleLawMutualInfo_eq_flow hq0 hq1 _ hν]
  exact earliestFirst_fixedOutput_flow_optimal hq0 hq1 p hp hmean F hF

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``earliestFirst_fixedOutput_flow_optimal, ``theorem1_earliestFirst_fixedOutput_optimal] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
