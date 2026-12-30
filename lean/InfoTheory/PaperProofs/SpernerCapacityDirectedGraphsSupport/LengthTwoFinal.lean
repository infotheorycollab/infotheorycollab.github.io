import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAsymptoticAssembly
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoInvolutionLimit
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoNonInvolutiveBound

/-! The length-two theorem for the uniform random tournament. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem eventually_lengthTwo_nonInvolutive_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n → lengthTwoNonInvolutiveSum n m < δ :=
  eventually_lengthTwo_critical_nonInvolutive_of_overlap_bound (by positivity)
    (eventually_lengthTwo_nonInvolutive_bound eventually_lengthTwo_upperOrder_centered) hδ

private theorem lengthTwo_upper_bad_tendsto :
    Tendsto (fun n => randomTournamentProb n (fun ω =>
      lengthTwoUpperExcludedOrder n ≤ spernerMaxCode (tournamentOfBits n ω) 2)) atTop (𝓝 0) :=
  lengthTwo_upper_bad_tendsto_of_overlap_bound
    (eventually_lengthTwo_nonInvolutive_bound (eventually_lengthTwo_endpoint_orders.mono fun _ h => h.2.1))

/-- Theorem 1(i): with probability tending to one, the largest length-two code
and largest self-converse subtournament have the same order, one of the two
specified rounded endpoints. -/
theorem thm1_lengthTwo_concentration :
    Tendsto (fun n => randomTournamentProb n (fun ω =>
      let W := spernerMaxCode (tournamentOfBits n ω) 2
      let S := maxSelfConverseOrder (tournamentOfBits n ω)
      W = S ∧ (W = lengthTwoLowerOrder n ∨ W = lengthTwoUpperOrder n))) atTop (𝓝 1) :=
  lengthTwo_concentration_tendsto_of_count_limits
    (lengthTwo_lower_bad_tendsto_of_overlap_bound (by norm_num)
      (eventually_lengthTwo_b2_bound (eventually_lengthTwo_endpoint_orders.mono fun _ h => h.1)))
    lengthTwo_upper_bad_tendsto (fun {_} h => eventually_lengthTwo_nonInvolutive_small h)

/-- Theorem 1(ii): along any sequence in the critical window, the actual
reversing-involution count is asymptotically Poisson, and the maximum code
order occurs at the window's integer with the corresponding zero-complement
probability. The mean is the exact falling-factorial expression. -/
theorem thm1_lengthTwo_poisson_limit (hCS : ChenSteinInput) (n m : ℕ → ℕ)
    (hn : Tendsto n atTop atTop)
    (hWindow : ∀ᶠ i in atTop, |(m i : ℝ) - lengthTwoXn (n i)| ≤ lengthTwoEtaN (n i)) :
    (∀ i, randomTournamentExpect (n i) (fun ω => (lengthTwoZ (n i) (m i) ω : ℝ)) = lengthTwoMu (n i) (m i)) ∧
    Tendsto (fun i => tvDistPoisson (n i) (lengthTwoZ (n i) (m i)) (lengthTwoMu (n i) (m i))) atTop (𝓝 0) ∧
    Tendsto (fun i => randomTournamentProb (n i) (fun ω =>
      spernerMaxCode (tournamentOfBits (n i) ω) 2 = m i) -
        (1 - Real.exp (-lengthTwoMu (n i) (m i)))) atTop (𝓝 0) :=
  let hCount := thm1_lengthTwo_involution_count_limit hCS n m hn hWindow
  ⟨hCount.1, hCount.2,
    lengthTwo_order_probability_tendsto_of_count_limits hCS
      (fun {_} h => eventually_lengthTwo_b2_small h) lengthTwo_upper_bad_tendsto
      (fun {_} h => eventually_lengthTwo_nonInvolutive_small h) n m hn hWindow⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
