import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationConcreteRuntime
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStageCost

/-! The polynomial operation bounds for the actual degree-reduction stage. -/

noncomputable section

open scoped BigOperators Classical ENNReal
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The random label draws prescribed by the atom selected at a state. -/
def activeAtomDrawCount {n k t : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) : ℕ :=
  match selectHighDegreeStarAtom T H t π with
  | none => 0
  | some a => ∑ i : Fin k, (swapAtomDomains a.2.1 i).length

theorem activeAtomDrawCount_le {n k t : ℕ} (T H : DiGraph (Fin n))
    [DecidableRel T.edge] [DecidableRel H.edge] (π : Fin k → Equiv.Perm (Fin n)) :
    activeAtomDrawCount (t := t) T H π ≤ k * n := by
  unfold activeAtomDrawCount
  split
  · exact Nat.zero_le _
  · exact swapAtomDraws_le _


/-- Successful stopping states meet the degree threshold. Resampling has
polynomial expected counts of graph lookups and random label draws. -/
theorem coverStage_expectedOperationBudget (hHS : HarrisSrinivasanSwapInput.{0}) :
    ∃ D : ℕ, ∀ {n d : ℕ} {p : ℝ} (T H : DiGraph (Fin n))
      [DecidableRel T.edge] [DecidableRel H.edge],
      2 ≤ n → D < d → d ≤ 2 * (n - 1) → IsTournament T →
      1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
      (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ k t : ℕ, 1 ≤ t ∧ 2 * t ≤ d ∧
        (t : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ))) ∧
        (∀ π : Fin k → Equiv.Perm (Fin n), selectHighDegreeStarAtom T H t π = none →
          ∀ v, demandIncidentDegree (residualDemand T H π) v < t) ∧
        let P := fun a : HighDegreeAtomIndex k T H t => a.2.1
        let select := selectHighDegreeStarAtom T H t
        permutationSwapExpectedActiveLookups P select (residualDegreeFullScanLookups T H) ≤
          ((74 * n ^ 3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * (n : ℝ)) ∧
        permutationSwapExpectedActiveLookups P select (activeAtomDrawCount (t := t) T H) ≤
          ((36 * n ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * (n : ℝ)) := by
  obtain ⟨D, hD⟩ := permConcreteStage_swap_runtime hHS
  refine ⟨D, ?_⟩
  intro n d p T H _ _ hn hd hdN hT hp hp' hBalance hDeg
  obtain ⟨k, t, ht1, hHalf, hBudget, hClean, hRuntime⟩ := hD T H hn hd hdN hT hp hp' hBalance hDeg
  have hCost (π : Fin k → Equiv.Perm (Fin n)) :
      residualDegreeFullScanLookups T H π ≤ 74 * n ^ 3 :=
    coverStage_scanLookups_le T H π (by omega) (by omega) hdN ht1 (by linarith) hp' hBudget
  have hK : k ≤ 36 * n := by
    have h := coverStagePermCount_le (by omega) ht1 (by linarith) hp' hBudget
    omega
  have hDraw (π : Fin k → Equiv.Perm (Fin n)) :
      activeAtomDrawCount (t := t) T H π ≤ 36 * n ^ 2 := by
    calc
      _ ≤ k * n := activeAtomDrawCount_le T H π
      _ ≤ (36 * n) * n := Nat.mul_le_mul_right _ hK
      _ = _ := by ring
  exact ⟨k, t, ht1, hHalf, hBudget, hClean,
    (permutationSwapExpectedActiveLookups_le _ _ _ _ hCost).trans (by gcongr),
    (permutationSwapExpectedActiveLookups_le _ _ _ _ hDraw).trans (by gcongr)⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
