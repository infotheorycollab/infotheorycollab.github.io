import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverTotalCost
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationIntegerSearch
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationLabelBits
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationImageTable
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationResidualTable

/-! Exact integer parameters and an expected operation count on the same cover. -/

noncomputable section

open scoped Classical ENNReal
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Allow a factor `2n` for simulating each bounded uniform label with fair
bits. Scaling the graph and cleanup counts by the same factor still gives
an explicit polynomial. -/
theorem StoppedCoverPlan.expectedCompleteCost_scaled_le {n D : ℕ} {p : ℝ}
    {T H : DiGraph (Fin n)} [DecidableRel T.edge] (plan : StoppedCoverPlan T H p D)
    (start : StoppedCoverState T H) (hn : 1 ≤ n) (hEmpty : start.columns.1 = 0) :
    (2 * (n : ℝ≥0∞)) * plan.expectedCompleteCost start ≤
      ((2346 + 26 * (2 * D + 1) : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞) ^ 7 := by
  calc
    _ ≤ (2 * (n : ℝ≥0∞)) * (((1173 + 13 * (2 * D + 1) : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞) ^ 6) :=
      mul_le_mul' le_rfl (plan.expectedCompleteCost_le_polynomial start hn hEmpty)
    _ = _ := by push_cast; ring

/-- The integer searches give the parameters whose stopped law has the
required length and polynomial expected scan, draw, and cleanup counts. -/
theorem directedDemandCover_integer_implementation (hHS : HarrisSrinivasanSwapInput.{0}) :
    ∃ C > 0, ∃ D : ℕ,
      ∀ {n d : ℕ} {p : ℝ} (T H : DiGraph (Fin n)) [DecidableRel T.edge],
        2 ≤ n → 1 ≤ d → IsTournament T → 1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
        (∀ v, demandIncidentDegree H v ≤ d) →
        ∃ a b : ℕ, 0 < b ∧ a ≤ 2 * n ∧ b ≤ 2 * n ∧
          ∃ (start : StoppedCoverState T H) (plan : StoppedCoverPlan T H (rationalTournamentBalance T : ℝ) D),
            start.columns.1 = 0 ∧ start.degree = min d (2 * (n - 1)) ∧
            (∀ state h,
              (plan.stage state h).k = integerStageLength a b state.degree (36 * n) ∧
                (plan.stage state h).t = integerStageThreshold a b state.degree (plan.stage state h).k n) ∧
            (∀ cover ∈ (plan.completedCoverLaw start).support, PermCoversDemand T H cover.1 cover.2 ∧
              (cover.1 : ℝ) ≤ Real.log (d : ℝ) / Real.log (1 / p) + C) ∧
            (2 * (n : ℝ≥0∞)) * plan.expectedCompleteCost start ≤
              ((2346 + 26 * (2 * D + 1) : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞) ^ 7 := by
  obtain ⟨C, hC, D, hD⟩ := directedDemandCover_expected_cost hHS
  refine ⟨C, hC, D, ?_⟩
  intro n d p T H _ hn hd hT hp hp' hBalance hDegree
  obtain ⟨a, b, hb, ha, hbSize, hr⟩ := rationalTournamentBalance_small_fraction T hn
  obtain ⟨start, plan, hEmpty, hStart, hParameters, hCover, _⟩ := hD T H hn hd hT hp hp' hBalance hDegree
  refine ⟨a, b, hb, ha, hbSize, start, plan, hEmpty, hStart, ?_, hCover,
    plan.expectedCompleteCost_scaled_le start (by omega) hEmpty⟩
  intro state h
  simpa only [integerStageLength_eq a b _ _ hb, integerStageThreshold_eq a b _ _ _ hb, ← hr]
    using hParameters state h

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
