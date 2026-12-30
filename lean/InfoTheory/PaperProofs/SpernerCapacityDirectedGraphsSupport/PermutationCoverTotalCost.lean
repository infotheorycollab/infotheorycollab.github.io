import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationRationalCover

/-! Charge the terminal cleanup together with the stages of the same cover. -/

noncomputable section

open scoped Classical ENNReal
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

namespace StoppedCoverPlan

variable {n D : ℕ} {p : ℝ} {T H : DiGraph (Fin n)} [DecidableRel T.edge]

/-- Each step appends at most 36 n columns, bounding the number of previous
columns tested when evaluating a residual adjacency entry. -/
theorem columns_le (plan : StoppedCoverPlan T H p D) :
    ∀ (m : ℕ) {start last : StoppedCoverState T H},
      last ∈ (permutationExecutionLaw plan.step m start).support →
      last.columns.1 ≤ start.columns.1 + m * (36 * n) := by
  intro m
  induction m with
  | zero =>
    intro start last h
    have he : last = start := by simpa [permutationExecutionLaw] using h
    simp [he]
  | succ m ih =>
    intro start last h
    change last ∈ ((plan.step start).bind (permutationExecutionLaw plan.step m)).support at h
    obtain ⟨next, hNext, hLast⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    have hRest := ih hLast
    have hFirst : next.columns.1 ≤ start.columns.1 + 36 * n := by
      by_cases hLarge : D < start.degree
      · let stage := plan.stage start hLarge
        have hStage : next ∈ stage.transition.support := by simpa [step, hLarge, stage] using hNext
        obtain ⟨π, hπ, rfl⟩ := start.mem_support_advanceDistribution _ _ _ _ _ hStage
        exact Nat.add_le_add_left stage.k_cap _
      · have hEq : next = start := by simpa [step, hLarge] using hNext
        simp [hEq]
    rw [Nat.succ_mul]
    omega

/-- Read all demand entries and charge greedy coloring and matching
construction. Each color query can traverse one update per arc. -/
def cleanupCost (_plan : StoppedCoverPlan T H p D) (last : StoppedCoverState T H) : ℕ :=
  let arcs := demandArcList last.residual
  n ^ 2 * (last.columns.1 + 1) +
    (demandCleanupColorWithCount D arcs).2 * (arcs.length + 5) +
    (2 * D + 1) * n ^ 2 * (arcs.length + n + 5)

theorem cleanupCost_le (plan : StoppedCoverPlan T H p D) {start last : StoppedCoverState T H}
    (hm : last ∈ (permutationExecutionLaw plan.step (2 * n) start).support) :
    plan.cleanupCost last ≤
      n ^ 2 * (start.columns.1 + 2 * n * (36 * n) + 1) +
        (2 * D + 1) * n ^ 4 * (n ^ 2 + 5) + (2 * D + 1) * n ^ 2 * (n ^ 2 + n + 5) := by
  have hLen := plan.columns_le (2 * n) hm
  have hArcs := demandArcList_length_le last.residual
  have hColor := demandCleanupColorWithCount_graph_le last.residual D
  dsimp only [cleanupCost]
  gcongr

/-- Include the expected cost of cleanup, paid for the actual final state. -/
def expectedCompleteCost (plan : StoppedCoverPlan T H p D) (start : StoppedCoverState T H) : ℝ≥0∞ :=
  expectedSequentialCost plan.step plan.graphReads (2 * n) start +
    expectedSequentialCost plan.step plan.labelDraws (2 * n) start +
    ∑' last, (permutationExecutionLaw plan.step (2 * n) start) last * (plan.cleanupCost last : ℝ≥0∞)

theorem expectedCompleteCost_le (plan : StoppedCoverPlan T H p D) (start : StoppedCoverState T H) :
    plan.expectedCompleteCost start ≤
      ((2 * n : ℕ) : ℝ≥0∞) * ((((74 * n ^ 3 : ℕ) : ℝ≥0∞) + ((36 * n ^ 2 : ℕ) : ℝ≥0∞)) *
        (ENNReal.ofReal (4 * (n : ℝ)) + 1)) +
      ((n ^ 2 * (start.columns.1 + 2 * n * (36 * n) + 1) +
        (2 * D + 1) * n ^ 4 * (n ^ 2 + 5) + (2 * D + 1) * n ^ 2 * (n ^ 2 + n + 5) : ℕ) : ℝ≥0∞) := by
  let law := permutationExecutionLaw plan.step (2 * n) start
  let U := n ^ 2 * (start.columns.1 + 2 * n * (36 * n) + 1) +
    (2 * D + 1) * n ^ 4 * (n ^ 2 + 5) + (2 * D + 1) * n ^ 2 * (n ^ 2 + n + 5)
  have hFinal : (∑' last, law last * (plan.cleanupCost last : ℝ≥0∞)) ≤ (U : ℝ≥0∞) := by
    calc
      _ ≤ ∑' last, law last * (U : ℝ≥0∞) := by
        apply tsum_le_tsum
        intro last
        by_cases h : last ∈ law.support
        · have hCost : (plan.cleanupCost last : ℝ≥0∞) ≤ (U : ℝ≥0∞) := by exact_mod_cast plan.cleanupCost_le h
          exact mul_le_mul' le_rfl hCost
        · have hZero : law last = 0 := by simpa [PMF.mem_support_iff] using h
          simp [hZero]
      _ = _ := by rw [ENNReal.tsum_mul_right, law.tsum_coe, one_mul]
  unfold expectedCompleteCost
  rw [add_mul, mul_add]
  exact add_le_add (add_le_add (plan.expected_graphReads_le start) (plan.expected_labelDraws_le start)) hFinal

theorem expectedCompleteCost_le_polynomial (plan : StoppedCoverPlan T H p D) (start : StoppedCoverState T H)
    (hn : 1 ≤ n) (hEmpty : start.columns.1 = 0) :
    plan.expectedCompleteCost start ≤ ((1173 + 13 * (2 * D + 1) : ℕ) : ℝ≥0∞) * (n : ℝ≥0∞) ^ 6 := by
  have h := plan.expectedCompleteCost_le start
  have hReal : ENNReal.ofReal (4 * (n : ℝ)) = ((4 * n : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [hEmpty, zero_add, hReal] at h
  have h₂ : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by decide)
  have h₄ : n ^ 4 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
  have h₅ : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
  have hn₂ : n ≤ n ^ 2 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 2 by decide)
  have hOne : 1 ≤ n ^ 2 := by simpa using Nat.pow_le_pow_right hn (show 0 ≤ 2 by decide)
  let K := 2 * D + 1
  have hStages : 2 * n * ((74 * n ^ 3 + 36 * n ^ 2) * (4 * n + 1)) ≤ 1100 * n ^ 5 := by
    calc
      _ ≤ 2 * n * ((74 * n ^ 3 + 36 * n ^ 3) * (4 * n + n)) := by gcongr
      _ = _ := by ring
  have hSetup : n ^ 2 * (2 * n * (36 * n) + 1) ≤ 73 * n ^ 4 := by
    calc
      _ ≤ n ^ 2 * (2 * n * (36 * n) + n ^ 2) := by gcongr
      _ = _ := by ring
  have hColor : K * n ^ 4 * (n ^ 2 + 5) ≤ 6 * K * n ^ 6 := by
    calc
      _ ≤ K * n ^ 4 * (n ^ 2 + 5 * n ^ 2) := by
        have hFive : 5 ≤ 5 * n ^ 2 := by simpa using Nat.mul_le_mul_left 5 hOne
        gcongr
      _ = _ := by ring
  have hMatch : K * n ^ 2 * (n ^ 2 + n + 5) ≤ 7 * K * n ^ 4 := by
    calc
      _ ≤ K * n ^ 2 * (n ^ 2 + n ^ 2 + 5 * n ^ 2) := by
        have hFive : 5 ≤ 5 * n ^ 2 := by simpa using Nat.mul_le_mul_left 5 hOne
        gcongr
      _ = _ := by ring
  have hTotal :
      2 * n * ((74 * n ^ 3 + 36 * n ^ 2) * (4 * n + 1)) +
        (n ^ 2 * (2 * n * (36 * n) + 1) + K * n ^ 4 * (n ^ 2 + 5) + K * n ^ 2 * (n ^ 2 + n + 5)) ≤
          (1173 + 13 * K) * n ^ 6 := by
    calc
      _ ≤ 1100 * n ^ 5 + (73 * n ^ 4 + 6 * K * n ^ 6 + 7 * K * n ^ 4) :=
        Nat.add_le_add hStages (Nat.add_le_add (Nat.add_le_add hSetup hColor) hMatch)
      _ ≤ 1100 * n ^ 6 + (73 * n ^ 6 + 6 * K * n ^ 6 + 7 * K * n ^ 6) := by gcongr
      _ = _ := by ring
  refine h.trans ?_
  exact_mod_cast hTotal

end StoppedCoverPlan

/-- The same rational-parameter execution supplies the covering length and
the expected operation bound after adding its terminal cleanup. -/
theorem directedDemandCover_expected_cost (hHS : HarrisSrinivasanSwapInput.{0}) :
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
          plan.expectedCompleteCost start ≤
            ((2 * n : ℕ) : ℝ≥0∞) * ((((74 * n ^ 3 : ℕ) : ℝ≥0∞) + ((36 * n ^ 2 : ℕ) : ℝ≥0∞)) *
              (ENNReal.ofReal (4 * (n : ℝ)) + 1)) +
            ((n ^ 2 * (2 * n * (36 * n) + 1) + (2 * D + 1) * n ^ 4 * (n ^ 2 + 5) +
              (2 * D + 1) * n ^ 2 * (n ^ 2 + n + 5) : ℕ) : ℝ≥0∞) := by
  obtain ⟨C, hC, D, hD⟩ := directedDemandCover_rational_stoppingLaw hHS
  refine ⟨C, hC, D, ?_⟩
  intro n d p T H _ hn hd hT hp hp' hBalance hDegree
  obtain ⟨start, plan, hEmpty, hStart, hParameters, hCover, _, _⟩ := hD T H hn hd hT hp hp' hBalance hDegree
  exact ⟨start, plan, hEmpty, hStart, hParameters, hCover,
    by simpa only [hEmpty, zero_add] using plan.expectedCompleteCost_le start⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
