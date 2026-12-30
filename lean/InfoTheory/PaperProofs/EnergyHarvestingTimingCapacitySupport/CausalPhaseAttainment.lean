import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalEarliestFirst
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.EarliestFirstPhaseEdges

/-! Exact uniform-phase realization of earliest-first, including at capacity. -/

noncomputable section

open Classical MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

/-- The first `n` decisions of the actual phase schedule have at most `n + 1` patterns. -/
theorem phaseSchedule_prefix_card_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (p : DistN) (hp : p.Feasible q) (n : ℕ) :
    ∃ P : Finset (Fin n → Bool), P.card ≤ n + 1 ∧
      ∀ u : Set.Ico (0 : ℝ) 1, (fun j : Fin n =>
        decide (∃ k, (phaseSchedule (efFlow hq0 hq1 p hp)
          (efFlow_bCum_tendsto_atTop hq0 hq1 p hp) u).s (k + 1) = j.val + 1)) ∈ P := by
  let F := efFlow hq0 hq1 p hp
  let hF := efFlow_bCum_tendsto_atTop hq0 hq1 p hp
  obtain ⟨P, hP, hphase⟩ := phasePrefix_card_le F n
  refine ⟨P, hP, fun u => ?_⟩
  have heq : (fun j : Fin n => decide (∃ k, (phaseSchedule F hF u).s (k + 1) = j.val + 1)) =
      phasePrefix F n u := by
    funext j
    unfold phasePrefix
    have h := phaseSchedule_visits_iff F hF u (j.val + 1)
    by_cases hj : phaseInSched F u (j.val + 1)
    · simp [hj, h.mpr hj]
    · have hn : ¬∃ k, (phaseSchedule F hF u).s (k + 1) = j.val + 1 := fun hk => hj (h.mp hk)
      simp [hj, hn]
  exact heq.symm ▸ hphase u u.property.1 u.property.2

/-- The earliest-first phase law has the matching marginal and flow
functionals for every feasible finite-mean output distribution. -/
theorem earliestFirst_phaseScheduleLaw_functionals {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (p : DistN) (hp : p.Feasible q) (hfin : p.FiniteMean) :
    let F := efFlow hq0 hq1 p hp
    let μ := phaseScheduleLaw F (efFlow_bCum_tendsto_atTop hq0 hq1 p hp)
    ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) ∧
      (∀ j, scheduleLawOutput q (μ : Measure (Continuation 0)) j = p.p j) ∧
      scheduleLawMean q (μ : Measure (Continuation 0)) = F.mean ∧
      scheduleLawMutualInfo q (μ : Measure (Continuation 0)) = F.mutualInfo := by
  intro F μ
  let G := Continuation.flowOfMeasure q (μ : Measure (Continuation 0))
  have hEdge (i j : ℕ) : G.pi i j = F.pi i j := earliestFirst_phaseScheduleLaw_edges hq0 hq1 p hp i j
  have hOut (j : ℕ) : G.outP j = F.outP j := by simp only [DAGFlow.outP, hEdge]
  have hμOut (j : ℕ) : scheduleLawOutput q (μ : Measure (Continuation 0)) j = p.p j :=
    (scheduleLawOutput_eq_flow q _ j).trans ((hOut j).trans (efFlow_outP hq0 hq1 p hp j))
  have hμFin : ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) := by
    simpa only [ScheduleLawFiniteMean, DistN.FiniteMean, hμOut] using hfin
  refine ⟨hμFin, hμOut, ?_, ?_⟩
  · rw [scheduleLawMean_eq_flow]
    change G.mean = F.mean
    simp only [DAGFlow.mean, hOut]
  · rw [scheduleLawMutualInfo_eq_flow hq0 hq1 _ hμFin]
    change G.mutualInfo = F.mutualInfo
    simp only [DAGFlow.mutualInfo, DAGFlow.margEnt, DAGFlow.condEnt, hOut, hEdge]

/-- Theorem 1(3): the unique optimal output's earliest-first flow can be
realized at timing capacity with the single uniform phase. -/
theorem capacity_earliestFirst_phaseLaw_attains {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ (p : DistN) (hp : p.Feasible q), p.FiniteMean ∧
      let ν := phaseScheduleLaw (efFlow hq0 hq1 p hp) (efFlow_bCum_tendsto_atTop hq0 hq1 p hp)
      ScheduleLawFiniteMean q (ν : Measure (Continuation 0)) ∧
      causalScheduleObjective q (ν : Measure (Continuation 0)) = 0 ∧
      (∀ μ : ProbabilityMeasure (Continuation 0), ScheduleLawFiniteMean q (μ : Measure (Continuation 0)) →
        causalScheduleObjective q (μ : Measure (Continuation 0)) = 0 →
        (Continuation.flowOfMeasure q (μ : Measure (Continuation 0))).NonCrossing ∧
        ∀ i j, (Continuation.flowOfMeasure q (μ : Measure (Continuation 0))).pi i j =
          (efFlow hq0 hq1 p hp).pi i j) := by
  obtain ⟨P, hP, hPOpt, hp, hUniq⟩ := capacity_earliestFirst_edges hq0 hq1
  let p := P.toDistN hq0 hq1
  let F := efFlow hq0 hq1 p hp
  let μ : ProbabilityMeasure (Continuation 0) := ⟨P.markovScheduleLaw, inferInstance⟩
  obtain ⟨hμFin, _, hMean, hMI⟩ := P.markovScheduleLaw_functionals hq0 hq1 hP
  have hμOpt : causalScheduleObjective q (μ : Measure (Continuation 0)) = 0 := by
    change scheduleLawMutualInfo q P.markovScheduleLaw - causalTimingCapacity q *
      scheduleLawMean q P.markovScheduleLaw = 0
    rwa [hMI, hMean, causalTimingCapacity_eq_capNats hq0 hq1]
  have hpi (i j : ℕ) : P.pi i j = F.pi i j := by
    rw [← P.markovScheduleLaw_flow i j]
    exact (hUniq μ hμFin hμOpt).2 i j
  have hPFout (j : ℕ) : P.outP j = F.outP j := by simp only [DAGFlow.outP, hpi]
  obtain ⟨hνFin, _, hνMean, hνMI⟩ := earliestFirst_phaseScheduleLaw_functionals hq0 hq1 p hp hP
  refine ⟨p, hp, hP, hνFin, ?_, hUniq⟩
  unfold causalScheduleObjective
  rw [hνMean, hνMI, causalTimingCapacity_eq_capNats hq0 hq1]
  have hObj : F.mutualInfo - capNats q * F.mean = P.mutualInfo - capNats q * P.mean := by
    simp only [DAGFlow.mutualInfo, DAGFlow.margEnt, DAGFlow.condEnt, DAGFlow.mean, hPFout, hpi]
  exact hObj.trans hPOpt

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``phaseSchedule_prefix_card_le, ``earliestFirst_phaseScheduleLaw_functionals,
      ``capacity_earliestFirst_phaseLaw_attains] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
