import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoEndpointProbability

/-! Assemble the printed concentration and Poisson conclusions from the
quantitative estimates for the true pair and non-involutive counts. -/

noncomputable section

open Filter
open scoped Topology
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem tournamentProb_bounds (n : ℕ) (P : TournamentBits n → Prop) :
    0 ≤ randomTournamentProb n P ∧ randomTournamentProb n P ≤ 1 := by
  have h (Q : TournamentBits n → Prop) : 0 ≤ randomTournamentProb n Q := by unfold randomTournamentProb; positivity
  exact ⟨h P, by linarith only [h (fun ω => ¬ P ω), threshold_prob_add_compl P]⟩

private theorem lengthTwo_exact_order_no_witness_le {n m : ℕ} (hm : 1 ≤ m) :
    randomTournamentProb n (fun ω => spernerMaxCode (tournamentOfBits n ω) 2 = m ∧ lengthTwoZ n m ω = 0) ≤
      lengthTwoNonInvolutiveSum n m :=
  (threshold_prob_mono (fun _ h => ⟨h.1.ge, h.2⟩)).trans (lengthTwo_no_involution_witness_prob_le hm)

/-- The rounded-order and self-converse conclusions hold together on an
event whose probability tends to one. -/
theorem lengthTwo_concentration_tendsto_of_count_limits
    (hLow : Tendsto (fun n => randomTournamentProb n (fun ω => lengthTwoZ n (lengthTwoLowerOrder n) ω = 0))
      atTop (𝓝 0))
    (hHigh : Tendsto (fun n => randomTournamentProb n (fun ω =>
      lengthTwoUpperExcludedOrder n ≤ spernerMaxCode (tournamentOfBits n ω) 2)) atTop (𝓝 0))
    (hCritical : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n → lengthTwoNonInvolutiveSum n m < δ) :
    Tendsto (fun n => randomTournamentProb n (fun ω =>
      let W := spernerMaxCode (tournamentOfBits n ω) 2
      let S := maxSelfConverseOrder (tournamentOfBits n ω)
      W = S ∧ (W = lengthTwoLowerOrder n ∨ W = lengthTwoUpperOrder n))) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let δ := η / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  filter_upwards [hLow.eventually_le_const hδ, hHigh.eventually_le_const hδ,
    hCritical hδ, eventually_lengthTwo_two_endpoint_orders, eventually_lengthTwoWindow_size]
    with n hLow hHigh hCritical hOrders hSize
  have hProb := lengthTwo_concentration_prob_of_bad_events hOrders.2.1 hLow hHigh (by
    intro hStrict
    have hWin := hOrders.2.2 hStrict
    have hm : 1 ≤ lengthTwoUpperOrder n := le_trans (by decide) (hSize _ hWin).1
    exact (lengthTwo_exact_order_no_witness_le hm).trans (hCritical _ hWin).le)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (tournamentProb_bounds n _).2)]
  linarith only [hProb, show δ = η / 4 from rfl, hη]

/-- The probability of the critical order differs from the printed
Poisson zero complement by `o(1)`. -/
theorem lengthTwo_order_probability_tendsto_of_count_limits (hCS : ChenSteinInput)
    (hB2 : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n → lengthTwoB2 n m < δ)
    (hHigh : Tendsto (fun n => randomTournamentProb n (fun ω =>
      lengthTwoUpperExcludedOrder n ≤ spernerMaxCode (tournamentOfBits n ω) 2)) atTop (𝓝 0))
    (hCritical : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n → lengthTwoNonInvolutiveSum n m < δ)
    (n m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hWindow : ∀ᶠ i in atTop, |(m i : ℝ) - lengthTwoXn (n i)| ≤ lengthTwoEtaN (n i)) :
    Tendsto (fun i => randomTournamentProb (n i) (fun ω => spernerMaxCode (tournamentOfBits (n i) ω) 2 = m i) -
      (1 - Real.exp (-lengthTwoMu (n i) (m i)))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let δ := η / 4
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  filter_upwards [hWindow, hn.eventually (hHigh.eventually_le_const hδ), hn.eventually (hCritical hδ),
    hn.eventually (eventually_lengthTwo_tv_lt hCS hB2 hδ), hn.eventually eventually_lengthTwo_critical_eq_upper,
    hn.eventually eventually_lengthTwoWindow_size] with i hWin hUpper hNon hTV hOrder hSize
  have hUpperEq : m i + 1 = lengthTwoUpperExcludedOrder (n i) :=
    congrArg (fun j : ℕ => j + 1) (hOrder (m i) hWin)
  have hTail : randomTournamentProb (n i) (fun ω => m i < spernerMaxCode (tournamentOfBits (n i) ω) 2) ≤ δ := by
    simpa only [← hUpperEq, Nat.succ_le_iff] using hUpper
  have hm : 1 ≤ m i := le_trans (by decide) (hSize _ hWin).1
  have hError := lengthTwo_order_error hTail ((lengthTwo_exact_order_no_witness_le hm).trans (hNon _ hWin).le)
  rw [Real.dist_eq, sub_zero]
  linarith only [hError, hTV _ hWin, show δ = η / 4 from rfl, hη]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
