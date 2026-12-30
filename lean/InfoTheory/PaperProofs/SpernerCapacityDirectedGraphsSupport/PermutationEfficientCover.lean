import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverExecution
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCleanupCost

/-! The stopped construction has the logarithmic length and polynomial operation bounds together. -/

noncomputable section

open scoped Classical ENNReal Topology
open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The stopped construction, its covering length, and the expected costs
of this same execution. -/
def StoppedDemandCoverGuarantee (C : ℝ) (D : ℕ) : Prop :=
    ∀ {n d : ℕ} {p : ℝ} (T H : DiGraph (Fin n)) [DecidableRel T.edge],
      2 ≤ n → 1 ≤ d → IsTournament T → 1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
      (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ (start : StoppedCoverState T H) (plan : StoppedCoverPlan T H p D),
        start.columns.1 = 0 ∧ start.degree = min d (2 * (n - 1)) ∧
        (∀ cover ∈ (plan.completedCoverLaw start).support,
          PermCoversDemand T H cover.1 cover.2 ∧ (cover.1 : ℝ) ≤ Real.log (d : ℝ) / Real.log (1 / p) + C) ∧
        expectedSequentialCost plan.step plan.graphReads (2 * n) start ≤
          ((2 * n : ℕ) : ℝ≥0∞) * (((74 * n ^ 3 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1)) ∧
        expectedSequentialCost plan.step plan.labelDraws (2 * n) start ≤
          ((2 * n : ℕ) : ℝ≥0∞) * (((36 * n ^ 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1))

/-- The actual stopped construction produces a cover with the required
length and polynomial expected graph scan and random label counts. -/
theorem directedDemandCover_stoppingLaw (hHS : HarrisSrinivasanSwapInput.{0}) :
    ∃ C > 0, ∃ D : ℕ, StoppedDemandCoverGuarantee C D := by
  obtain ⟨D, hD⟩ := stoppedCoverPlan_exists hHS
  let B := 5 / (((2 : ℝ) ^ (1 / 8 : ℝ) - 1) * Real.log (4 / 3))
  let C := ((2 * D + 1 : ℕ) : ℝ) + B
  have hB : 0 < B := by
    have h₂ := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 8)
    have hLog := Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3)
    exact div_pos (by norm_num) (mul_pos (sub_pos.mpr h₂) hLog)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, D, ?_⟩
  intro n d p T H _ hn hd hT hp hp' hBalance hDegree
  obtain ⟨plan⟩ := hD T H hn hT hp hp' hBalance
  let d₀ := min d (2 * (n - 1))
  have hd₀ : 1 ≤ d₀ := Nat.le_min.mpr ⟨hd, by omega⟩
  have hDeg₀ (v : Fin n) : demandIncidentDegree H v ≤ d₀ :=
    Nat.le_min.mpr ⟨hDegree v, demandIncidentDegree_le_twice H v⟩
  let start := StoppedCoverState.initial T H d₀ hd₀ (min_le_right _ _) hDeg₀
  let P (e : ℕ) := Real.log (e : ℝ) / Real.log (1 / p) - B * (e : ℝ) ^ (-(1 / 8 : ℝ))
  have hp0 : 0 < p := by linarith
  have hLog : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  have hStep (state : StoppedCoverState T H) (h : D < state.degree) :
      ((plan.stage state h).k : ℝ) + P (plan.stage state h).t ≤ P state.degree := by
    let stage := plan.stage state h
    have hs : (stage.t : ℝ) ≤ (state.degree : ℝ) / 2 := by
      have he : 2 * (stage.t : ℝ) ≤ (state.degree : ℝ) := by exact_mod_cast stage.half
      linarith
    have hPay := coverStage_potential_budget hp hp' (by exact_mod_cast state.positive)
      (by exact_mod_cast stage.t_pos) stage.length_budget hs
    change (stage.k : ℝ) + Real.log (stage.t : ℝ) / Real.log (1 / p) - B * (stage.t : ℝ) ^ (-(1 / 8 : ℝ)) ≤
      Real.log (state.degree : ℝ) / Real.log (1 / p) - B * (state.degree : ℝ) ^ (-(1 / 8 : ℝ)) at hPay
    change (stage.k : ℝ) + P stage.t ≤ P state.degree
    unfold P
    linarith only [hPay]
  have hLower (e : ℕ) (he : 1 ≤ e) : -B ≤ P e := by
    have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hRatio : 0 ≤ Real.log (e : ℝ) / Real.log (1 / p) := div_nonneg (Real.log_nonneg heR) hLog.le
    have hErr : B * (e : ℝ) ^ (-(1 / 8 : ℝ)) ≤ B := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (Real.rpow_le_one_of_one_le_of_nonpos heR (by norm_num)) hB.le
    dsimp only [P]
    linarith only [hRatio, hErr]
  refine ⟨start, plan, rfl, rfl, ?_, plan.expected_graphReads_le start, plan.expected_labelDraws_le start⟩
  intro cover hCover
  refine ⟨plan.completedCoverLaw_covers hT start hCover, ?_⟩
  have hLen := plan.completedCoverLaw_length_le P (-B) hStep hLower start hCover
  have hD₀ : Real.log (d₀ : ℝ) ≤ Real.log (d : ℝ) := Real.log_le_log
    (by exact_mod_cast (show 0 < d₀ by omega)) (by exact_mod_cast (min_le_left d (2 * (n - 1))))
  have hRatio := div_le_div_of_nonneg_right hD₀ hLog.le
  have hErr : 0 ≤ B * (d₀ : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
  change (cover.1 : ℝ) ≤ (0 : ℝ) + P d₀ - (-B) + ((2 * D + 1 : ℕ) : ℝ) at hLen
  dsimp [C, P] at hLen ⊢
  linarith only [hLen, hRatio, hErr]

/-- The construction gives the covering length and both full-alphabet
thresholds with the same absolute constant. -/
theorem directedDemandCover_stopped_and_fullAlphabet (hHS : HarrisSrinivasanSwapInput.{0}) :
    ∃ C > 0, (∃ D : ℕ, StoppedDemandCoverGuarantee C D) ∧
      (∀ᶠ n : ℕ in atTop, ∀ T : DiGraph (Fin n), IsTournament T →
        (∀ v : Fin n, ((Finset.univ.filter (T.edge v)).card : ℝ) ≤
          ((n : ℝ) - 1) / 2 + (n : ℝ) ^ (2 / 3 : ℝ) ∧
          ((Finset.univ.filter (fun u => T.edge u v)).card : ℝ) ≤
            ((n : ℝ) - 1) / 2 + (n : ℝ) ^ (2 / 3 : ℝ)) →
        ∃ k : ℕ, fullAlphabetLength T = (k : ℕ∞) ∧
          (k : ℝ) ≤ log2 (n : ℝ) + (C + 3)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        1 - ε ≤ randomTournamentProb n (fun ω =>
          let L := log2 (n : ℝ)
          ∃ k : ℕ, fullAlphabetLength (tournamentOfBits n ω) = (k : ℕ∞) ∧
            L - 3 * log2 L - 4 < (k : ℝ) ∧ (k : ℝ) ≤ L + (C + 3))) := by
  obtain ⟨C, hC, D, hD⟩ := directedDemandCover_stoppingLaw hHS
  have hCover : DirectedDemandCoverBound C := by
    intro n T H p hn hT hp hp' hBalance d hd hDeg
    obtain ⟨start, plan, _, _, hResult, _, _⟩ := hD T H hn hd hT hp hp' hBalance hDeg
    obtain ⟨cover, hCover⟩ := (plan.completedCoverLaw start).support_nonempty
    exact ⟨cover.1, cover.2, (hResult cover hCover).1, (hResult cover hCover).2⟩
  exact ⟨C, hC, ⟨D, hD⟩, thm3_part2_balanced_length hCover,
    fun _ hε => thm3_part2_random_length hCover hε⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
