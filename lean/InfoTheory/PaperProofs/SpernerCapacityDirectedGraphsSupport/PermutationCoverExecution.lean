import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCoverState

/-! The conditional costs and termination of the full degree-reduction execution. -/

noncomputable section

open scoped Classical ENNReal
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- At every state above the cutoff, specify the actual stopped transition
and bound its conditional operation counts. -/
structure StoppedCoverPlan {n : ℕ} (T H : DiGraph (Fin n)) [DecidableRel T.edge] (p : ℝ) (D : ℕ) where
  stage : ∀ state : StoppedCoverState T H, D < state.degree → StoppedCoverStep state p
  read_bound : ∀ state h, (stage state h).graphReads ≤
    ((74 * n ^ 3 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1)
  draw_bound : ∀ state h, (stage state h).labelDraws ≤
    ((36 * n ^ 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1)

namespace StoppedCoverPlan

variable {n D : ℕ} {p : ℝ} {T H : DiGraph (Fin n)} [DecidableRel T.edge]

def step (plan : StoppedCoverPlan T H p D) (state : StoppedCoverState T H) : PMF (StoppedCoverState T H) :=
  if h : D < state.degree then (plan.stage state h).transition else PMF.pure state

def graphReads (plan : StoppedCoverPlan T H p D) (state : StoppedCoverState T H) : ℝ≥0∞ :=
  if h : D < state.degree then (plan.stage state h).graphReads else 0

def labelDraws (plan : StoppedCoverPlan T H p D) (state : StoppedCoverState T H) : ℝ≥0∞ :=
  if h : D < state.degree then (plan.stage state h).labelDraws else 0

theorem degree_after_cap (plan : StoppedCoverPlan T H p D) {start last : StoppedCoverState T H}
    (h : last ∈ (permutationExecutionLaw plan.step (2 * n) start).support) : last.degree ≤ D := by
  refine permutationExecutionLaw_degree_le_cutoff plan.step StoppedCoverState.degree D n ?_ start.degree_cap h
  intro state next hNext
  by_cases hLarge : D < state.degree
  · have hn : next ∈ (plan.stage state hLarge).transition.support := by simpa [step, hLarge] using hNext
    have he := (plan.stage state hLarge).mem_support_transition_degree hn
    have ht := (plan.stage state hLarge).half
    have htPos := (plan.stage state hLarge).t_pos
    exact (show next.degree ≤ state.degree - 1 by omega).trans (le_max_right _ _)
  · have hEq : next = state := by simpa [step, hLarge] using hNext
    subst next
    exact (le_of_not_gt hLarge).trans (le_max_left _ _)

/-- A telescoping stage budget controls the accumulated columns along every
path of the execution. -/
theorem accumulatedLength_le (plan : StoppedCoverPlan T H p D) (potential : ℕ → ℝ)
    (hStep : ∀ state h, ((plan.stage state h).k : ℝ) + potential (plan.stage state h).t ≤ potential state.degree)
    (m : ℕ) {start last : StoppedCoverState T H}
    (h : last ∈ (permutationExecutionLaw plan.step m start).support) :
    (last.columns.1 : ℝ) + potential last.degree ≤ (start.columns.1 : ℝ) + potential start.degree := by
  let good (state : StoppedCoverState T H) :=
    (state.columns.1 : ℝ) + potential state.degree ≤ (start.columns.1 : ℝ) + potential start.degree
  apply permutationExecutionLaw_invariant plan.step good _ m start le_rfl last h
  intro state hState next hNext
  by_cases hLarge : D < state.degree
  · let stage := plan.stage state hLarge
    have hStage : next ∈ stage.transition.support := by simpa [step, hLarge, stage] using hNext
    obtain ⟨π, hπ, rfl⟩ := state.mem_support_advanceDistribution _ _ _ _ _ hStage
    have hPay := hStep state hLarge
    apply le_trans _ hState
    change ((state.columns.1 + stage.k : ℕ) : ℝ) + potential stage.t ≤
      (state.columns.1 : ℝ) + potential state.degree
    push_cast
    linarith only [hPay]
  · have he : next = state := by simpa [step, hLarge] using hNext
    subst next
    exact hState

/-- Run the degree reductions and then append the deterministic cleanup. -/
def completedCoverLaw (plan : StoppedCoverPlan T H p D) (start : StoppedCoverState T H) :
    PMF (PermutationCoverTuple n) :=
  (permutationExecutionLaw plan.step (2 * n) start).map fun last =>
    ⟨last.columns.1 + (2 * D + 1), Fin.addCases last.columns.2 (demandCleanupSchedule T last.residual D)⟩

theorem completedCoverLaw_covers (plan : StoppedCoverPlan T H p D) (hT : IsTournament T)
    (start : StoppedCoverState T H) {x : PermutationCoverTuple n} (hx : x ∈ (plan.completedCoverLaw start).support) :
    PermCoversDemand T H x.1 x.2 := by
  unfold completedCoverLaw at hx
  obtain ⟨last, hLast, rfl⟩ := (PMF.mem_support_map_iff _ _ x).mp hx
  exact last.finish hT D (plan.degree_after_cap hLast)

/-- The length bound for the same law follows by telescoping and paying for
the fixed number of cleanup permutations. -/
theorem completedCoverLaw_length_le (plan : StoppedCoverPlan T H p D) (potential : ℕ → ℝ) (lower : ℝ)
    (hStep : ∀ state h, ((plan.stage state h).k : ℝ) + potential (plan.stage state h).t ≤ potential state.degree)
    (hLower : ∀ d, 1 ≤ d → lower ≤ potential d)
    (start : StoppedCoverState T H) {x : PermutationCoverTuple n} (h : x ∈ (plan.completedCoverLaw start).support) :
    (x.1 : ℝ) ≤ (start.columns.1 : ℝ) + potential start.degree - lower + ((2 * D + 1 : ℕ) : ℝ) := by
  unfold completedCoverLaw at h
  obtain ⟨last, hLast, rfl⟩ := (PMF.mem_support_map_iff _ _ x).mp h
  have hBudget := plan.accumulatedLength_le potential hStep _ hLast
  have hMinimum := hLower last.degree last.positive
  change ((last.columns.1 + (2 * D + 1) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add]
  linarith only [hBudget, hMinimum]

theorem expected_graphReads_le (plan : StoppedCoverPlan T H p D) (start : StoppedCoverState T H) :
    expectedSequentialCost plan.step plan.graphReads (2 * n) start ≤
      ((2 * n : ℕ) : ℝ≥0∞) * (((74 * n ^ 3 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1)) := by
  refine expectedSequentialCost_le plan.step plan.graphReads (fun state => ?_) _ start
  by_cases h : D < state.degree
  · simpa [graphReads, h] using plan.read_bound state h
  · simp [graphReads, h]

theorem expected_labelDraws_le (plan : StoppedCoverPlan T H p D) (start : StoppedCoverState T H) :
    expectedSequentialCost plan.step plan.labelDraws (2 * n) start ≤
      ((2 * n : ℕ) : ℝ≥0∞) * (((36 * n ^ 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1)) := by
  refine expectedSequentialCost_le plan.step plan.labelDraws (fun state => ?_) _ start
  by_cases h : D < state.degree
  · simpa [labelDraws, h] using plan.draw_bound state h
  · simp [labelDraws, h]

end StoppedCoverPlan

theorem stoppedCoverPlan_exists (hHS : HarrisSrinivasanSwapInput.{0}) :
    ∃ D : ℕ, ∀ {n : ℕ} {p : ℝ} (T H : DiGraph (Fin n)) [DecidableRel T.edge],
      2 ≤ n → IsTournament T → 1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
      Nonempty (StoppedCoverPlan T H p D) := by
  obtain ⟨D, hD⟩ := stoppedCoverStep_exists hHS
  refine ⟨D, ?_⟩
  intro n p T H _ hn hT hp hp' hBalance
  have hStage (state : StoppedCoverState T H) (h : D < state.degree) :=
    hD T H state hn h hT hp hp' hBalance
  exact ⟨⟨fun state h => Classical.choose (hStage state h),
    fun state h => (Classical.choose_spec (hStage state h)).1,
    fun state h => (Classical.choose_spec (hStage state h)).2⟩⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
