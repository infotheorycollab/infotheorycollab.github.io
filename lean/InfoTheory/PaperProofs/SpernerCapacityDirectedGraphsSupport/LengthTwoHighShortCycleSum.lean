import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialShortCycleCount
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoHighShortCycleTerm
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoCandidateOverlapCount
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoOverlapFiberSum

/-! Sum the successful partial reversals with most vertices in short cycles. -/

noncomputable section

open Filter
open scoped BigOperators Topology Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Each high-short-cycle fiber contributes at most its residual geometric
factor times the involution mean. -/
theorem eventually_lengthTwo_highShortCycle_actual_term_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ b d : ℕ, d ≤ b → b ≤ m n → (9 / 10 : ℝ) * (m n : ℝ) < (d : ℝ) →
      (∑ a : LengthTwoConsistentPartialFiber n (m n) b d, randomTournamentProb n (lengthTwoPartialEvent a.val)) ≤
        lengthTwoMu n (m n) * (2 * (n : ℝ) ^ (-((m n - d : ℕ) : ℝ) / 4)) := by
  filter_upwards [eventually_lengthTwo_highShortCycle_term_le hm, eventually_lengthTwoCenteredOrder_size hm]
    with n hTerm hSize b d hdb hbm hd
  let F := LengthTwoConsistentPartialFiber n (m n) b d
  let N : ℝ := (lengthTwoCandidates n (m n)).card
  let p := 1 / (2 : ℝ) ^ lengthTwoR (m n)
  let c := (lengthTwoI d : ℝ) + ((b.choose 2 : ℝ) - (d.choose 2 : ℝ)) / 3
  let saving := (lengthTwoI (m n) : ℝ) - c
  let t := m n - d
  let u := m n - b
  have h1 : 1 ≤ m n := (by decide : 1 ≤ 2).trans hSize.1
  have h2 : 2 * m n ≤ n := by omega
  have hbD : d.choose 2 ≤ b.choose 2 := Nat.choose_le_choose _ hdb
  have hC : ((d * d / 4 + (b.choose 2 - d.choose 2) / 3 : ℕ) : ℝ) ≤ c := by
    have hNat := Nat.div_mul_le_self (b.choose 2 - d.choose 2) 3
    have hReal : (((b.choose 2 - d.choose 2) / 3 : ℕ) : ℝ) * 3 ≤ (b.choose 2 : ℝ) - (d.choose 2 : ℝ) := by
      rw [← Nat.cast_sub hbD]
      exact_mod_cast hNat
    unfold c lengthTwoI
    rw [Nat.cast_add]
    linarith only [hReal]
  have hProb (a : F) : randomTournamentProb n (lengthTwoPartialEvent a.val) ≤ p * (2 : ℝ) ^ (-saving) := by
    have h := (lengthTwoPartialEvent_probability_bounds a.val).2
    rw [a.property.1, a.property.2.1] at h
    calc
      _ ≤ (2 : ℝ) ^ (d * d / 4 + (b.choose 2 - d.choose 2) / 3) /
          (2 : ℝ) ^ (m n).choose 2 := h
      _ ≤ (2 : ℝ) ^ c / (2 : ℝ) ^ (m n).choose 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hC
      _ = _ := by
        unfold saving p
        rw [neg_sub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
          choose_two_eq_lengthTwoI_add_R h1, pow_add]
        field_simp
  have hCard : (Fintype.card F : ℝ) ≤ N * (n : ℝ) ^ u * (4 * (m n : ℝ) ^ 3) ^ t :=
    lengthTwoConsistentPartialFiber_card_le_powers h1 hdb hbm h2
  have hMean : lengthTwoMu n (m n) = N * p := by rw [lengthTwoMu_eq_card_div]; unfold N p; ring
  calc
    _ ≤ ∑ _a : F, p * (2 : ℝ) ^ (-saving) := Finset.sum_le_sum fun a _ => hProb a
    _ = (Fintype.card F : ℝ) * (p * (2 : ℝ) ^ (-saving)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (N * (n : ℝ) ^ u * (4 * (m n : ℝ) ^ 3) ^ t) * (p * (2 : ℝ) ^ (-saving)) :=
      mul_le_mul_of_nonneg_right hCard (by unfold p; positivity)
    _ = lengthTwoMu n (m n) * ((n : ℝ) ^ u * (4 * (m n : ℝ) ^ 3) ^ t * (2 : ℝ) ^ (-saving)) := by
      rw [hMean]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by rw [hMean]; unfold N p; positivity)
      have hSaving : saving = (lengthTwoI (m n) : ℝ) - (lengthTwoI d : ℝ) -
          ((b.choose 2 : ℝ) - (d.choose 2 : ℝ)) / 3 := by
        unfold saving c
        ring
      rw [hSaving]
      exact hTerm b d hdb hbm hd

/-- Summing over the residual size and overlap deficit gives the full
large-short-cycle contribution. -/
theorem eventually_lengthTwo_highShortCycle_actual_sum_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let I := (Finset.range (m n + 1)).filter (fun t => 1 ≤ t ∧ (9 / 10 : ℝ) * (m n : ℝ) < ((m n - t : ℕ) : ℝ))
      (∑ t ∈ I, ∑ u ∈ Finset.range (t + 1),
        ∑ a : LengthTwoConsistentPartialFiber n (m n) (m n - u) (m n - t),
          randomTournamentProb n (lengthTwoPartialEvent a.val)) ≤ 8 * lengthTwoMu n (m n) * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hDecay : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_lengthTwo_highShortCycle_actual_term_le hm, eventually_ge_atTop (1 : ℕ),
    hDecay.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hTerm hn hr I
  let r := (n : ℝ) ^ (-(1 / 4 : ℝ))
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hI (t : ℕ) (ht : t ∈ I) := Finset.mem_filter.mp ht
  have hGeom := lengthTwo_overlap_fiber_sum_le I (fun t => Finset.range (t + 1))
    (r := r) (by dsimp only [r]; positivity) hr (fun t ht => (hI t ht).2.1)
    (fun _ _ _ hu => Nat.le_of_lt_succ (Finset.mem_range.mp hu))
  calc
    _ ≤ ∑ t ∈ I, ∑ _u ∈ Finset.range (t + 1), lengthTwoMu n (m n) * (2 * r ^ t) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨htRange, _, htHigh⟩ := hI t ht
      have htM := Nat.le_of_lt_succ (Finset.mem_range.mp htRange)
      apply Finset.sum_le_sum
      intro u hu
      have huT := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
      have hApply := hTerm (m n - u) (m n - t) (Nat.sub_le_sub_left huT _) (Nat.sub_le _ _) htHigh
      have hPower : r ^ t = (n : ℝ) ^ (-(t : ℝ) / 4) := by
        unfold r
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        congr 1
        ring
      simpa only [Nat.sub_sub_self htM, ← hPower] using hApply
    _ = lengthTwoMu n (m n) * (∑ t ∈ I, ∑ u ∈ Finset.range (t + 1), 2 * r ^ t) := by
      simp only [Finset.mul_sum]
    _ ≤ lengthTwoMu n (m n) * (8 * r) :=
      mul_le_mul_of_nonneg_left hGeom (by unfold lengthTwoMu; positivity)
    _ = _ := by unfold r; ring

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
