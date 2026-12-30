import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationEfficientCover
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationRationalBalance
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationRationalStage

/-! Recover the analytic parameter choices by bounded rational searches. -/

noncomputable section

open scoped Classical ENNReal
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

theorem stoppedCoverStep_rational_parameters {n : ℕ} {T H : DiGraph (Fin n)} [DecidableRel T.edge]
    {state : StoppedCoverState T H} [DecidableRel state.residual.edge] {r : ℚ}
    (hr : 0 < r) (hr' : r < 1) (stage : StoppedCoverStep state (r : ℝ)) :
    stage.k = rationalStageLength r state.degree (36 * n) ∧
      stage.t = rationalStageThreshold r state.degree stage.k n := by
  have hk := rationalStageLength_eq hr hr' state.positive (stage.exact_k ▸ stage.k_cap)
  have htCap : stage.t ≤ n := by
    have hHalf := stage.half
    have hDegree := state.degree_cap
    omega
  have ht := rationalStageThreshold_eq hr state.positive (stage.exact_t ▸ htCap)
  refine ⟨stage.exact_k.trans hk.symm, ?_⟩
  rw [stage.exact_k, ht, stage.exact_t]

/-- Given an adjacency table, choose a rational balance no worse than the
specified real balance. Every step of the same stopped execution uses
the two bounded rational searches. -/
theorem directedDemandCover_rational_stoppingLaw (hHS : HarrisSrinivasanSwapInput.{0}) :
    ∃ C > 0, ∃ D : ℕ,
      ∀ {n d : ℕ} {p : ℝ} (T H : DiGraph (Fin n)) [DecidableRel T.edge],
        2 ≤ n → 1 ≤ d → IsTournament T → 1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
        (∀ v, demandIncidentDegree H v ≤ d) →
        let r := rationalTournamentBalance T
        ∃ (start : StoppedCoverState T H) (plan : StoppedCoverPlan T H (r : ℝ) D),
          start.columns.1 = 0 ∧ start.degree = min d (2 * (n - 1)) ∧
          (∀ state h,
            (plan.stage state h).k = rationalStageLength r state.degree (36 * n) ∧
              (plan.stage state h).t = rationalStageThreshold r state.degree (plan.stage state h).k n) ∧
          (∀ cover ∈ (plan.completedCoverLaw start).support, PermCoversDemand T H cover.1 cover.2 ∧
            (cover.1 : ℝ) ≤ Real.log (d : ℝ) / Real.log (1 / p) + C) ∧
          expectedSequentialCost plan.step plan.graphReads (2 * n) start ≤
            ((2 * n : ℕ) : ℝ≥0∞) * (((74 * n ^ 3 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1)) ∧
          expectedSequentialCost plan.step plan.labelDraws (2 * n) start ≤
            ((2 * n : ℕ) : ℝ≥0∞) * (((36 * n ^ 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1)) := by
  obtain ⟨C, hC, D, hD⟩ := directedDemandCover_stoppingLaw hHS
  refine ⟨C, hC, D, ?_⟩
  intro n d p T H _ hn hd hT hp hp' hBalance hDegree
  let r := rationalTournamentBalance T
  obtain ⟨hr₁, hr₂, hrBalance⟩ := rationalTournamentBalance_spec T hn hp hBalance
  change 1 / 2 ≤ (r : ℝ) at hr₁
  change (r : ℝ) ≤ p at hr₂
  have hr₃ : (r : ℝ) ≤ 3 / 4 := hr₂.trans hp'
  have hr : 0 < (r : ℝ) := by linarith only [hr₁]
  have hr' : (r : ℝ) < 1 := by linarith only [hr₃]
  have hPos : 0 < p := by linarith only [hp]
  have hLog : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hPos).mpr (by linarith only [hp']))
  have hCompare : Real.log (1 / p) ≤ Real.log (1 / (r : ℝ)) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hr hr₂)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hRatio : Real.log (d : ℝ) / Real.log (1 / (r : ℝ)) ≤ Real.log (d : ℝ) / Real.log (1 / p) :=
    div_le_div_of_nonneg_left (Real.log_nonneg hdR) hLog hCompare
  obtain ⟨start, plan, hEmpty, hStart, hCover, hReads, hDraws⟩ :=
    hD T H hn hd hT hr₁ hr₃ hrBalance hDegree
  refine ⟨start, plan, hEmpty, hStart, ?_, ?_, hReads, hDraws⟩
  · intro state h
    exact stoppedCoverStep_rational_parameters (by exact_mod_cast hr) (by exact_mod_cast hr') (plan.stage state h)
  · intro cover hCoverMem
    exact ⟨(hCover cover hCoverMem).1, (hCover cover hCoverMem).2.trans (add_le_add hRatio le_rfl)⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
