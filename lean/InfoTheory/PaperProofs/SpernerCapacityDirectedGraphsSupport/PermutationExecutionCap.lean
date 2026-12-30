import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationSequentialCost

/-! A deterministic stage cap for a randomized execution. -/

noncomputable section

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The state law after a prescribed number of transitions. A finished
state can be made absorbing without affecting the execution. -/
def permutationExecutionLaw {State : Type*} (step : State → PMF State) : ℕ → State → PMF State
  | 0, start => PMF.pure start
  | m + 1, start => (step start).bind (permutationExecutionLaw step m)

/-- A property preserved by each sampled transition holds throughout the
capped execution. -/
theorem permutationExecutionLaw_invariant {State : Type*} (step : State → PMF State)
    (good : State → Prop) (hStep : ∀ start, good start → ∀ next ∈ (step start).support, good next) :
    ∀ (m : ℕ) (start : State), good start → ∀ last ∈ (permutationExecutionLaw step m start).support, good last := by
  intro m
  induction m with
  | zero =>
    intro start hStart last h
    have he : last = start := by simpa [permutationExecutionLaw] using h
    exact he ▸ hStart
  | succ m ih =>
    intro start hStart last h
    change last ∈ ((step start).bind (permutationExecutionLaw step m)).support at h
    obtain ⟨next, hNext, hLast⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    exact ih next (hStep start hStart next hNext) last hLast

/-- Decreasing the degree whenever it exceeds the cutoff bounds the number
of active stages along each path, even if the intermediate graphs are random. -/
theorem permutationExecutionLaw_degree_le {State : Type*} (step : State → PMF State)
    (degree : State → ℕ) (cutoff : ℕ)
    (hStep : ∀ state next, next ∈ (step state).support →
      degree next ≤ max cutoff (degree state - 1)) :
    ∀ (m : ℕ) (start last : State), last ∈ (permutationExecutionLaw step m start).support →
      degree last ≤ max cutoff (degree start - m) := by
  intro m
  induction m with
  | zero =>
    intro start last h
    have he : last = start := by simpa [permutationExecutionLaw] using h
    simp [he, le_max_right]
  | succ m ih =>
    intro start last h
    change last ∈ ((step start).bind (permutationExecutionLaw step m)).support at h
    obtain ⟨next, hNext, hLast⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
    have hFirst := hStep start next hNext
    have hRest := ih next last hLast
    simp only [Nat.max_def] at hFirst hRest ⊢
    split_ifs at hFirst hRest ⊢ <;> omega

/-- From the maximum possible initial incident degree of a loopless
`n`-vertex demand graph, a fixed cap suffices to complete reduction. -/
theorem permutationExecutionLaw_degree_le_cutoff {State : Type*} (step : State → PMF State)
    (degree : State → ℕ) (cutoff n : ℕ)
    (hStep : ∀ state next, next ∈ (step state).support →
      degree next ≤ max cutoff (degree state - 1))
    {start last : State} (hStart : degree start ≤ 2 * (n - 1))
    (hLast : last ∈ (permutationExecutionLaw step (2 * n) start).support) : degree last ≤ cutoff := by
  have h := permutationExecutionLaw_degree_le step degree cutoff hStep _ _ _ hLast
  have he : degree start - 2 * n = 0 := by omega
  simpa [he] using h

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
