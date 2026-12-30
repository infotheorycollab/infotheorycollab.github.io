import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationOperationalCover
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationExecutionCap

/-! The invariant of a partial randomized permutation cover. -/

noncomputable section

open scoped BigOperators Classical ENNReal
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A cover in progress carries an upper bound on the current residual degree. -/
structure StoppedCoverState {n : ℕ} (T H : DiGraph (Fin n)) where
  columns : PermutationCoverTuple n
  degree : ℕ
  positive : 1 ≤ degree
  degree_cap : degree ≤ 2 * (n - 1)
  residual_le : ∀ v, demandIncidentDegree (residualDemand T H columns.2) v ≤ degree

namespace StoppedCoverState

def residual {n : ℕ} {T H : DiGraph (Fin n)} (state : StoppedCoverState T H) : DiGraph (Fin n) :=
  residualDemand T H state.columns.2

/-- Initialize with no permutation columns. -/
def initial {n : ℕ} (T H : DiGraph (Fin n)) (d : ℕ) (hd : 1 ≤ d) (hCap : d ≤ 2 * (n - 1))
    (hDeg : ∀ v, demandIncidentDegree H v ≤ d) : StoppedCoverState T H where
  columns := ⟨0, Fin.elim0⟩
  degree := d
  positive := hd
  degree_cap := hCap
  residual_le v := by
    have h : demandIncidentDegree (residualDemand T H (k := 0) Fin.elim0) v = demandIncidentDegree H v := by
      unfold demandIncidentDegree
      congr 1
      · apply congrArg Finset.card
        ext x
        simp [residualDemand]
      · apply congrArg Finset.card
        ext x
        simp [residualDemand]
    exact h.trans_le (hDeg v)

/-- Append the new columns and use the residual-degree bound of the stopping state. -/
def advance {n k : ℕ} {T H : DiGraph (Fin n)} (state : StoppedCoverState T H)
    (π : Fin k → Equiv.Perm (Fin n)) (t : ℕ) (ht : 1 ≤ t) (hHalf : 2 * t ≤ state.degree)
    (hDeg : ∀ v, demandIncidentDegree (residualDemand T state.residual π) v ≤ t) : StoppedCoverState T H where
  columns := ⟨state.columns.1 + k, Fin.addCases state.columns.2 π⟩
  degree := t
  positive := ht
  degree_cap := by have h := state.degree_cap; omega
  residual_le v := by
    change demandIncidentDegree (residualDemand T H (Fin.addCases state.columns.2 π)) v ≤ t
    rw [residualDemand_append_degree T H state.columns.2 π v]
    exact hDeg v

/-- Apply the actual stage law on its stopping support. -/
def advanceDistribution {n k : ℕ} {T H : DiGraph (Fin n)} (state : StoppedCoverState T H)
    (stage : PMF (Fin k → Equiv.Perm (Fin n))) (t : ℕ) (ht : 1 ≤ t) (hHalf : 2 * t ≤ state.degree)
    (hDeg : ∀ π ∈ stage.support, ∀ v, demandIncidentDegree (residualDemand T state.residual π) v ≤ t) :
    PMF (StoppedCoverState T H) :=
  stage.bindOnSupport fun π hπ => PMF.pure (state.advance π t ht hHalf (hDeg π hπ))

theorem mem_support_advanceDistribution {n k : ℕ} {T H : DiGraph (Fin n)} (state : StoppedCoverState T H)
    (stage : PMF (Fin k → Equiv.Perm (Fin n))) (t : ℕ) (ht : 1 ≤ t) (hHalf : 2 * t ≤ state.degree)
    (hDeg : ∀ π ∈ stage.support, ∀ v, demandIncidentDegree (residualDemand T state.residual π) v ≤ t)
    {next : StoppedCoverState T H} (h : next ∈ (state.advanceDistribution stage t ht hHalf hDeg).support) :
    ∃ (π : Fin k → Equiv.Perm (Fin n)) (hπ : π ∈ stage.support),
      next = state.advance π t ht hHalf (hDeg π hπ) := by
  unfold advanceDistribution at h
  obtain ⟨π, hπ, hnext⟩ := (stage.mem_support_bindOnSupport_iff _ _).mp h
  exact ⟨π, hπ, by simpa using hnext⟩

/-- Add the bounded-degree cleanup to the accumulated columns. -/
theorem finish {n : ℕ} {T H : DiGraph (Fin n)} [DecidableRel T.edge]
    (hT : IsTournament T) (state : StoppedCoverState T H) (D : ℕ) (hD : state.degree ≤ D) :
    let final := demandCleanupSchedule T state.residual D
    PermCoversDemand T H (state.columns.1 + (2 * D + 1)) (Fin.addCases state.columns.2 final) := by
  exact permCover_concat T H state.columns.2 _
    (demandCleanupSchedule_covers T state.residual hT (fun v => (state.residual_le v).trans hD))

end StoppedCoverState

/-- Data of one execution of the swapping stage on a residual demand graph. -/
structure StoppedCoverStep {n : ℕ} {T H : DiGraph (Fin n)} [DecidableRel T.edge]
    (state : StoppedCoverState T H) [DecidableRel state.residual.edge] (p : ℝ) where
  k : ℕ
  t : ℕ
  exact_k : k = coverStageLength p (state.degree : ℝ)
  exact_t : t = coverStageThreshold p (state.degree : ℝ)
  t_pos : 1 ≤ t
  half : 2 * t ≤ state.degree
  length_budget : (t : ℝ) ≤ (state.degree : ℝ) * p ^ k * (1 + 5 * (state.degree : ℝ) ^ (-(1 / 8 : ℝ)))
  k_cap : k ≤ 36 * n
  finite : permutationSwapExpectedIterations
    (fun a : HighDegreeAtomIndex k T state.residual t => a.2.1) (selectHighDegreeStarAtom T state.residual t) < ∞

namespace StoppedCoverStep

variable {n : ℕ} {T H : DiGraph (Fin n)} [DecidableRel T.edge]
  {state : StoppedCoverState T H} [DecidableRel state.residual.edge] {p : ℝ}

def output (stage : StoppedCoverStep state p) : PMF (Fin stage.k → Equiv.Perm (Fin n)) :=
  permutationSwapStoppedLaw _ _ stage.finite

theorem output_residual_le (stage : StoppedCoverStep state p) {π : Fin stage.k → Equiv.Perm (Fin n)}
    (hπ : π ∈ stage.output.support) : ∀ v, demandIncidentDegree (residualDemand T state.residual π) v ≤ stage.t := by
  intro v
  have hStop := permutationSwapStoppedLaw_stops _ _ stage.finite hπ
  by_contra! hDegree
  obtain ⟨A, hA, hAtom⟩ := (highDegree_iff_exists_starAtom T state.residual v stage.t π).mp (le_of_lt hDegree)
  exact selectHighDegreeStarAtom_complete T state.residual π hStop ⟨v, ⟨A, hA⟩⟩ hAtom

def transition (stage : StoppedCoverStep state p) : PMF (StoppedCoverState T H) :=
  state.advanceDistribution stage.output stage.t stage.t_pos stage.half fun _ hπ => stage.output_residual_le hπ

theorem mem_support_transition_degree (stage : StoppedCoverStep state p) {next : StoppedCoverState T H}
    (h : next ∈ stage.transition.support) : next.degree = stage.t := by
  obtain ⟨π, hπ, rfl⟩ := state.mem_support_advanceDistribution _ _ _ _ _ h
  rfl

/-- The expected graph reads include one scan at the stopping state. -/
def graphReads (stage : StoppedCoverStep state p) : ℝ≥0∞ :=
  permutationSwapExpectedActiveLookups (fun a : HighDegreeAtomIndex stage.k T state.residual stage.t => a.2.1)
    (selectHighDegreeStarAtom T state.residual stage.t) (residualDegreeFullScanLookups T state.residual) +
  ∑ π, (residualDegreeFullScanLookups T state.residual π : ℝ≥0∞) * stage.output π

/-- The random label budget charges all resampling draws and the `k n` initial draws. -/
def labelDraws (stage : StoppedCoverStep state p) : ℝ≥0∞ :=
  permutationSwapExpectedActiveLookups (fun a : HighDegreeAtomIndex stage.k T state.residual stage.t => a.2.1)
    (selectHighDegreeStarAtom T state.residual stage.t) (activeAtomDrawCount (t := stage.t) T state.residual) +
  ((stage.k * n : ℕ) : ℝ≥0∞)

end StoppedCoverStep

/-- Every large residual graph admits one stopped stage with a common
expected cost bound, including the initial sample and the terminal scan. -/
theorem stoppedCoverStep_exists (hHS : HarrisSrinivasanSwapInput.{0}) :
    ∃ D : ℕ, ∀ {n : ℕ} {p : ℝ} (T H : DiGraph (Fin n)) [DecidableRel T.edge]
      (state : StoppedCoverState T H) [DecidableRel state.residual.edge],
      2 ≤ n → D < state.degree → IsTournament T → 1 / 2 ≤ p → p ≤ 3 / 4 →
      tournamentDirectionalBound T p → ∃ stage : StoppedCoverStep state p,
        stage.graphReads ≤ ((74 * n ^ 3 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1) ∧
        stage.labelDraws ≤ ((36 * n ^ 2 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1) := by
  obtain ⟨D, hD⟩ := coverStage_stoppedLaw_budget_exact hHS
  refine ⟨D, ?_⟩
  intro n p T H _ state _ hn hLarge hT hp hp' hBalance
  let k := coverStageLength p (state.degree : ℝ)
  let t := coverStageThreshold p (state.degree : ℝ)
  obtain ⟨ht, hHalf, hK, hCount, hFin, _, hReads, hDraws⟩ :=
    hD T state.residual hn hLarge state.degree_cap hT hp hp' hBalance state.residual_le
  let stage : StoppedCoverStep state p := ⟨k, t, rfl, rfl, ht, hHalf, hCount, hK, hFin⟩
  refine ⟨stage, hReads, ?_⟩
  have hInit : k * n ≤ 36 * n ^ 2 := by
    calc
      _ ≤ (36 * n) * n := Nat.mul_le_mul_right n hK
      _ = _ := by ring
  rw [mul_add, mul_one]
  exact add_le_add hDraws (by exact_mod_cast hInit)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
