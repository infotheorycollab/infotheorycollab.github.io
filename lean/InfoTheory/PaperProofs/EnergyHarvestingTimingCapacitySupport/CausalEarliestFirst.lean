import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.CausalBellman
import InfoTheory.PaperProofs.EnergyHarvestingTimingCapacitySupport.MeasurableTimingCapacity

/-! Earliest-first edge identification for capacity-achieving schedule laws. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

private lemma DiscreteStrategy.outP_prefix_le {q : ℝ} (D : DiscreteStrategy q) (hq0 : 0 < q)
    (hq1 : q < 1) (n : ℕ) :
    (∑ t ∈ Finset.range (n + 1), D.outP t) ≤ 1 - xGrid q n := by
  have hcol (u : ℕ) : (∑ t ∈ Finset.range (n + 1), D.condOut u t) ≤ 1 - xGrid q n := by
    have h := D.conditionalDist_feasible hq0 hq1 u n
    rw [DistN.surv_eq_one_sub_sum] at h
    change xGrid q n ≤ 1 - ∑ t ∈ Finset.range (n + 1), D.condOut u t at h
    linarith
  have hs : Summable (fun u => D.prob u * ∑ t ∈ Finset.range (n + 1), D.condOut u t) := by
    simp_rw [Finset.mul_sum]
    exact summable_sum (fun t _ => D.prob_mul_condOut_summable hq0 hq1 t)
  unfold DiscreteStrategy.outP
  rw [← Summable.tsum_finsetSum (fun t _ => D.prob_mul_condOut_summable hq0 hq1 t)]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑' u, D.prob u * (1 - xGrid q n) := hs.tsum_le_tsum
      (fun u => mul_le_mul_of_nonneg_left (hcol u) (D.prob_nonneg u)) (D.prob_hasSum.summable.mul_right _)
    _ = _ := by rw [tsum_mul_right, D.prob_hasSum.tsum_eq, one_mul]

private lemma MeasurableCausalLaw.outputDist_feasible {q : ℝ} {α : Type*} [MeasurableSpace α]
    (L : MeasurableCausalLaw q α) (hq0 : 0 < q) (hq1 : q < 1) : (L.outputDist hq0 hq1).Feasible q := by
  intro n
  rw [DistN.surv_eq_one_sub_sum]
  let D := L.encodedProfileStrategy hq0 hq1 (n + 1)
  have hOut (t : ℕ) (ht : t ∈ Finset.range (n + 1)) : D.outP t = L.output t :=
    L.encodedProfile_output_eq hq0 hq1 (Finset.mem_range.mp ht)
  have h := D.outP_prefix_le hq0 hq1 n
  rw [Finset.sum_congr rfl hOut] at h
  change xGrid q n ≤ 1 - ∑ t ∈ Finset.range (n + 1), L.output t
  linarith

/-- The marginal output of a finite-mean timing flow is feasible. -/
theorem DAGFlow.output_feasible {q : ℝ} (F : DAGFlow q) (hq0 : 0 < q) (hq1 : q < 1)
    (hF : F.FiniteMean) : (F.toDistN hq0 hq1).Feasible q := by
  obtain ⟨hμ, hOut, _, _⟩ := F.markovScheduleLaw_functionals hq0 hq1 hF
  let μ : ProbabilityMeasure (Continuation 0) := ⟨F.markovScheduleLaw, inferInstance⟩
  let L := Continuation.toMeasurableCausalLaw q μ hμ
  have hout (t : ℕ) : L.output t = F.outP t := by
    refine Eq.trans ?_ (hOut t)
    unfold MeasurableCausalLaw.output scheduleLawOutput
    apply integral_congr_ae
    exact Eventually.of_forall (fun C => by
      change (∑' g : ℕ, if (if g = 0 then 0 else C.firstAttempt g) = t then geomPMF q g else 0) = _
      apply tsum_congr
      intro g
      by_cases hg : g = 0 <;> simp [hg, geomPMF])
  intro t
  have h := L.outputDist_feasible hq0 hq1 t
  simpa only [DistN.surv, MeasurableCausalLaw.outputDist, DAGFlow.toDistN, hout] using h

/-- Every capacity-achieving schedule law has the same noncrossing
consecutive-edge flow, obtained by earliest-first from the optimal output. -/
theorem capacity_earliestFirst_edges {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ P : DAGFlow q, P.FiniteMean ∧ lagrangian q P = 0 ∧
      ∃ hp : (P.toDistN hq0 hq1).Feasible q,
        ∀ ν : ProbabilityMeasure (Continuation 0),
          ScheduleLawFiniteMean q (ν : Measure (Continuation 0)) →
          causalScheduleObjective q (ν : Measure (Continuation 0)) = 0 →
          let F := Continuation.flowOfMeasure q (ν : Measure (Continuation 0))
          F.NonCrossing ∧ ∀ i j, F.pi i j = (efFlow hq0 hq1 (P.toDistN hq0 hq1) hp).pi i j := by
  obtain ⟨P, hP, hopt, huniq, _, _, _, _, _, _, _, hslack, _, htight, houtgoing, _, _, _⟩ :=
    lemma1_optimal_bellman_potential hq0 hq1
  have hp := P.output_feasible hq0 hq1 hP
  refine ⟨P, hP, hopt, hp, ?_⟩
  intro ν hν hνopt F
  have hF : F.FiniteMean := (scheduleLawFiniteMean_iff q _).mp hν
  have hFo : lagrangian q F = 0 := by
    unfold causalScheduleObjective at hνopt
    rw [causalTimingCapacity_eq_capNats hq0 hq1, scheduleLawMean_eq_flow,
      scheduleLawMutualInfo_eq_flow hq0 hq1 _ hν] at hνopt
    exact hνopt
  exact theorem1_capacity_flow_unique hq0 hq1 (P.toDistN hq0 hq1) hp _ _ hslack
    (fun i _ => houtgoing i) F (huniq F hF hFo) (htight F hF hFo)

end InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity

open Lean InfoTheory.PaperProofs.EnergyHarvestingTimingCapacity in
run_cmd do
  for decl in #[``DAGFlow.output_feasible, ``capacity_earliestFirst_edges] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
