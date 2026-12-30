import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationConcreteStage
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStarSwapping

/-! Expected resampling iterations at the concrete manuscript scales. -/

noncomputable section

open scoped Classical ENNReal
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- At each large-degree stage, the actual scanning and swapping process
uses at most `4n` expected resampling iterations. Every absorbing state
achieves the degree reduction at the same threshold as the covering proof. -/
theorem permConcreteStage_swap_runtime_exact (hHS : HarrisSrinivasanSwapInput.{0}) :
    ∃ D : ℕ, ∀ {n d : ℕ} {p : ℝ} (T H : DiGraph (Fin n))
      [DecidableRel T.edge] [DecidableRel H.edge],
      2 ≤ n → D < d → d ≤ 2 * (n - 1) → IsTournament T →
      1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
      (∀ v, demandIncidentDegree H v ≤ d) →
      let k := coverStageLength p (d : ℝ)
      let t := coverStageThreshold p (d : ℝ)
      1 ≤ t ∧ 2 * t ≤ d ∧
        (t : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ))) ∧
        (∀ π : Fin k → Equiv.Perm (Fin n), selectHighDegreeStarAtom T H t π = none →
          ∀ v, demandIncidentDegree (residualDemand T H π) v < t) ∧
        permutationSwapExpectedIterations (fun a : HighDegreeAtomIndex k T H t => a.2.1)
          (selectHighDegreeStarAtom T H t) ≤ ENNReal.ofReal (4 * (n : ℝ)) := by
  obtain ⟨D, hD⟩ := permConcreteStage_data_exact
  refine ⟨D, ?_⟩
  intro n d p T H _ _ hn hd hdN hT hp hp' hBalance hDeg
  let k := coverStageLength p (d : ℝ)
  let t := coverStageThreshold p (d : ℝ)
  obtain ⟨ht1, hHalf, hBudget, hTail, hMass⟩ := hD T H hn hd hdN hT hp hp' hBalance hDeg
  refine ⟨ht1, hHalf, hBudget, ?_, ?_⟩
  · intro π hπ v
    by_contra! hBad
    obtain ⟨A, hA, hCanonical⟩ := (highDegree_iff_exists_starAtom T H v t π).mp hBad
    exact selectHighDegreeStarAtom_complete T H π hπ ⟨v, ⟨A, hA⟩⟩ hCanonical
  · have hTail1 (v : Fin n) :
        permProb n k (fun π => t ≤ demandIncidentDegree (residualDemand T H π) v) ≤ 1 :=
      (hTail v).trans (Real.exp_le_one_iff.mpr (by have := Real.sqrt_nonneg (d : ℝ); linarith))
    simpa only [mul_one] using highDegreeStarSwapping_expectedIterations_le hHS T H hMass hTail1

/-- The actual randomized stage meets the residual and resampling bounds. -/
theorem permConcreteStage_swap_runtime (hHS : HarrisSrinivasanSwapInput.{0}) :
    ∃ D : ℕ, ∀ {n d : ℕ} {p : ℝ} (T H : DiGraph (Fin n))
      [DecidableRel T.edge] [DecidableRel H.edge],
      2 ≤ n → D < d → d ≤ 2 * (n - 1) → IsTournament T →
      1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
      (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ k t : ℕ, 1 ≤ t ∧ 2 * t ≤ d ∧
        (t : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ))) ∧
        (∀ π : Fin k → Equiv.Perm (Fin n), selectHighDegreeStarAtom T H t π = none →
          ∀ v, demandIncidentDegree (residualDemand T H π) v < t) ∧
        permutationSwapExpectedIterations (fun a : HighDegreeAtomIndex k T H t => a.2.1)
          (selectHighDegreeStarAtom T H t) ≤ ENNReal.ofReal (4 * (n : ℝ)) := by
  obtain ⟨D, hD⟩ := permConcreteStage_swap_runtime_exact hHS
  refine ⟨D, ?_⟩
  intro n d p T H _ _ hn hd hdN hT hp hp' hBalance hDeg
  exact ⟨coverStageLength p (d : ℝ), coverStageThreshold p (d : ℝ),
    hD T H hn hd hdN hT hp hp' hBalance hDeg⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
