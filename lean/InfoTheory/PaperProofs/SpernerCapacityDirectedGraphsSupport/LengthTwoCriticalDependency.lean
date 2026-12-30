import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCriticalMean
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoNeighborhoodCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The first Chen–Stein sum vanishes uniformly in the critical window. -/

noncomputable section

open Filter
open scoped BigOperators Classical Topology
open InfoTheory (log2)

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem half_le_choose_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / 2 ≤ (n.choose 2 : ℝ) := by
  have h : n - 1 ≤ n.choose 2 := by
    cases n with
    | zero => omega
    | succ n => rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h' : ((n - 1 : ℕ) : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
  linarith

/-- For every positive tolerance, the first dependence sum is eventually
below it for all integer pairs in the critical window. -/
theorem eventually_lengthTwo_b1_lt_of_window {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, |(m : ℝ) - lengthTwoXn n| ≤ lengthTwoEtaN n →
      (∑ a : lengthTwoCandidates n m, ∑ b ∈ lengthTwoNeighbor a,
        randomTournamentProb n (lengthTwoCandidateEvent a.1) *
          randomTournamentProb n (lengthTwoCandidateEvent b.1)) < δ := by
  let C := (6 : ℝ) ^ 4 / Real.log 2 ^ 4
  have hLn2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hLog := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : 0 < (1 / 4 : ℝ))).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hPower := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hSmall : Tendsto (fun n : ℕ => 2 * C * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hPower.const_mul (2 * C)
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_lengthTwoWindow_size,
    eventually_lengthTwoMu_le_rpow_of_window (by norm_num : (0 : ℝ) < 1 / 8),
    hLog.bound (by norm_num : (0 : ℝ) < 1), hSmall.eventually_lt_const hδ]
    with n hn hSize hMeans hLogs hδn m hm
  obtain ⟨hm2, hmN, hmScale, _⟩ := hSize m hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hμ : 0 ≤ lengthTwoMu n m := by unfold lengthTwoMu; positivity
  have hμ2 : lengthTwoMu n m ^ 2 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    refine (pow_le_pow_left₀ hμ (hMeans m hm) 2).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hLogN : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hLog4 : Real.log (n : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    change ‖Real.log (n : ℝ) ^ (4 : ℝ)‖ ≤ 1 * ‖(n : ℝ) ^ (1 / 4 : ℝ)‖ at hLogs
    rw [← Real.rpow_natCast]
    norm_num only [Nat.cast_ofNat]
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hLogN _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _), one_mul] using hLogs
  have hChooseM : (m.choose 2 : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow m 2
  have hNum : (m.choose 2 : ℝ) ^ 2 ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hBound : (m : ℝ) ^ 4 ≤ (6 * log2 (n : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) hmScale 4
    calc
      _ ≤ ((m : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hChooseM 2
      _ = (m : ℝ) ^ 4 := by ring
      _ ≤ (6 * log2 (n : ℝ)) ^ 4 := hBound
      _ = C * Real.log (n : ℝ) ^ 4 := by unfold log2 C; rw [mul_pow, div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLog4 hC
  have hDen : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  refine (lengthTwo_b1_le hm2 (by omega)).trans_lt ?_
  calc
    _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (C * (n : ℝ) ^ (1 / 4 : ℝ) / ((n : ℝ) / 2)) := by
      have hQ := div_le_div₀ (by positivity : 0 ≤ C * (n : ℝ) ^ (1 / 4 : ℝ)) hNum hDen
        (half_le_choose_two hn)
      exact mul_le_mul hμ2 hQ (by positivity) (by positivity)
    _ = 2 * C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hn0, Real.rpow_one]
      rw [show (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) by
        rw [← Real.rpow_add hn0]; norm_num]
      ring
    _ < δ := hδn

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
