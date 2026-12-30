import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoB2Bound
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCriticalOverlapLimits

/-! The exact mean and Poisson approximation of the reversing-involution count. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- In the shrinking window the true sum of distinct dependent pairs is
uniformly small. -/
theorem eventually_lengthTwo_b2_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n → lengthTwoB2 n m < δ :=
  eventually_lengthTwo_critical_b2_of_overlap_bound (by norm_num)
    (eventually_lengthTwo_b2_bound eventually_lengthTwo_upperOrder_centered) hδ

/-- The candidate count in Theorem 1(ii) has its exact falling-factorial
mean and is asymptotically Poisson along every sequence in the critical window. -/
theorem thm1_lengthTwo_involution_count_limit (hCS : ChenSteinInput) (n m : ℕ → ℕ)
    (hn : Tendsto n atTop atTop)
    (hWindow : ∀ᶠ i in atTop, |(m i : ℝ) - lengthTwoXn (n i)| ≤ lengthTwoEtaN (n i)) :
    (∀ i, randomTournamentExpect (n i) (fun ω => (lengthTwoZ (n i) (m i) ω : ℝ)) = lengthTwoMu (n i) (m i)) ∧
    Tendsto (fun i => tvDistPoisson (n i) (lengthTwoZ (n i) (m i)) (lengthTwoMu (n i) (m i))) atTop (𝓝 0) :=
  ⟨fun i => lengthTwoZ_expectation (n i) (m i),
    lengthTwo_critical_poisson_limit hCS (fun {_} h => eventually_lengthTwo_b2_small h) n m hn hWindow⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
