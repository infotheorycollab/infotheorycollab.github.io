import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationRuntimeBudget
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationStoppedLaw

/-! The completed degree-reduction stage and the cost of its terminal scan. -/

noncomputable section

open scoped BigOperators Classical ENNReal
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A finitely supported law averages a pointwise bound on its support. -/
private theorem pmf_expected_nat_le {Ω : Type*} [Fintype Ω] (law : PMF Ω) (cost : Ω → ℕ)
    (B : ℕ) (hCost : ∀ ω ∈ law.support, cost ω ≤ B) :
    (∑ ω, (cost ω : ℝ≥0∞) * law ω) ≤ (B : ℝ≥0∞) := by
  calc
    _ ≤ ∑ ω, (B : ℝ≥0∞) * law ω := by
      apply Finset.sum_le_sum
      intro ω _
      by_cases h : ω ∈ law.support
      · have hCast : (cost ω : ℝ≥0∞) ≤ (B : ℝ≥0∞) := by exact_mod_cast hCost ω h
        gcongr
      · have hZero : law ω = 0 := by simpa [PMF.mem_support_iff] using h
        simp [hZero]
    _ = _ := by
      rw [← Finset.mul_sum]
      have hSum : (∑ ω : Ω, law ω) = 1 := by simpa only [tsum_fintype] using law.tsum_coe
      rw [hSum, mul_one]

/-- The actual degree-reduction process stops with probability one, with
its output law supported on the promised residual-degree threshold. The
lookup count includes the terminal scan. -/
theorem coverStage_stoppedLaw_budget_exact (hHS : HarrisSrinivasanSwapInput.{0}) :
    ∃ D : ℕ, ∀ {n d : ℕ} {p : ℝ} (T H : DiGraph (Fin n))
      [DecidableRel T.edge] [DecidableRel H.edge],
      2 ≤ n → D < d → d ≤ 2 * (n - 1) → IsTournament T →
      1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
      (∀ v, demandIncidentDegree H v ≤ d) →
      let k := coverStageLength p (d : ℝ)
      let t := coverStageThreshold p (d : ℝ)
      1 ≤ t ∧ 2 * t ≤ d ∧ k ≤ 36 * n ∧
        (t : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ))) ∧
        let P := fun a : HighDegreeAtomIndex k T H t => a.2.1
        let select := selectHighDegreeStarAtom T H t
        ∃ h : permutationSwapExpectedIterations P select < ∞,
          let output := permutationSwapStoppedLaw P select h
          (∀ π ∈ output.support, ∀ v, demandIncidentDegree (residualDemand T H π) v < t) ∧
          (permutationSwapExpectedActiveLookups P select (residualDegreeFullScanLookups T H) +
              ∑ π, (residualDegreeFullScanLookups T H π : ℝ≥0∞) * output π) ≤
            ((74 * n ^ 3 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1) ∧
          permutationSwapExpectedActiveLookups P select (activeAtomDrawCount (t := t) T H) ≤
            ((36 * n ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * (n : ℝ)) := by
  obtain ⟨D, hD⟩ := permConcreteStage_swap_runtime_exact hHS
  refine ⟨D, ?_⟩
  intro n d p T H _ _ hn hd hdN hT hp hp' hBalance hDeg
  let k := coverStageLength p (d : ℝ)
  let t := coverStageThreshold p (d : ℝ)
  obtain ⟨ht1, hHalf, hBudget, hClean, hRuntime⟩ := hD T H hn hd hdN hT hp hp' hBalance hDeg
  let P := fun a : HighDegreeAtomIndex k T H t => a.2.1
  let select := selectHighDegreeStarAtom (k := k) T H t
  have hFinite : permutationSwapExpectedIterations P select < ∞ :=
    lt_of_le_of_lt hRuntime ENNReal.ofReal_lt_top
  let law := permutationSwapStoppedLaw P select hFinite
  have hK : k ≤ 36 * n := by
    have h := coverStagePermCount_le (by omega) ht1 (by linarith) hp' hBudget
    omega
  have hCost (π : Fin k → Equiv.Perm (Fin n)) :
      residualDegreeFullScanLookups T H π ≤ 74 * n ^ 3 :=
    coverStage_scanLookups_le T H π (by omega) (by omega) hdN ht1 (by linarith) hp' hBudget
  have hDraw (π : Fin k → Equiv.Perm (Fin n)) :
      activeAtomDrawCount (t := t) T H π ≤ 36 * n ^ 2 := by
    calc
      _ ≤ k * n := activeAtomDrawCount_le T H π
      _ ≤ (36 * n) * n := Nat.mul_le_mul_right _ hK
      _ = _ := by ring
  refine ⟨ht1, hHalf, hK, hBudget, hFinite, ?_, ?_, ?_⟩
  · intro π hπ
    exact hClean π (permutationSwapStoppedLaw_stops P select hFinite hπ)
  · rw [mul_add, mul_one]
    exact add_le_add ((permutationSwapExpectedActiveLookups_le _ _ _ _ hCost).trans (by gcongr))
      (pmf_expected_nat_le law _ _ (fun π _ => hCost π))
  · exact (permutationSwapExpectedActiveLookups_le _ _ _ _ hDraw).trans (by gcongr)

/-- The stopped degree-reduction stage with its two operation bounds. -/
theorem coverStage_stoppedLaw_budget (hHS : HarrisSrinivasanSwapInput.{0}) :
    ∃ D : ℕ, ∀ {n d : ℕ} {p : ℝ} (T H : DiGraph (Fin n))
      [DecidableRel T.edge] [DecidableRel H.edge],
      2 ≤ n → D < d → d ≤ 2 * (n - 1) → IsTournament T →
      1 / 2 ≤ p → p ≤ 3 / 4 → tournamentDirectionalBound T p →
      (∀ v, demandIncidentDegree H v ≤ d) →
      ∃ k t : ℕ, 1 ≤ t ∧ 2 * t ≤ d ∧ k ≤ 36 * n ∧
        (t : ℝ) ≤ (d : ℝ) * p ^ k * (1 + 5 * (d : ℝ) ^ (-(1 / 8 : ℝ))) ∧
        let P := fun a : HighDegreeAtomIndex k T H t => a.2.1
        let select := selectHighDegreeStarAtom T H t
        ∃ h : permutationSwapExpectedIterations P select < ∞,
          let output := permutationSwapStoppedLaw P select h
          (∀ π ∈ output.support, ∀ v, demandIncidentDegree (residualDemand T H π) v < t) ∧
          (permutationSwapExpectedActiveLookups P select (residualDegreeFullScanLookups T H) +
              ∑ π, (residualDegreeFullScanLookups T H π : ℝ≥0∞) * output π) ≤
            ((74 * n ^ 3 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (4 * (n : ℝ)) + 1) ∧
          permutationSwapExpectedActiveLookups P select (activeAtomDrawCount (t := t) T H) ≤
            ((36 * n ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * (n : ℝ)) := by
  obtain ⟨D, hD⟩ := coverStage_stoppedLaw_budget_exact hHS
  refine ⟨D, ?_⟩
  intro n d p T H _ _ hn hd hdN hT hp hp' hBalance hDeg
  exact ⟨coverStageLength p (d : ℝ), coverStageThreshold p (d : ℝ),
    hD T H hn hd hdN hT hp hp' hBalance hDeg⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
