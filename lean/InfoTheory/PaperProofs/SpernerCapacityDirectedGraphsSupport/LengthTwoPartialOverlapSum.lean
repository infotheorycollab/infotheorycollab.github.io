import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialSupportCount
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoPartialReversalEvent
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoMiddleOverlap
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoOverlapScale

/-! Bound partial-bijection fibers at small overlap and low short-cycle count. -/

noncomputable section

open Filter
open scoped BigOperators Topology Classical
open InfoTheory (log2)
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- Replace the falling factorial in the disjoint mean by the corresponding power. -/
def lengthTwoDisjointProxy (n m : ℕ) : ℝ :=
  (n : ℝ) ^ (2 * m) / (m.factorial : ℝ) / (2 : ℝ) ^ m.choose 2

abbrev LengthTwoPartialOverlapSubtype (n m b : ℕ)
    (P : LengthTwoPartialCandidate n m → Prop) :=
  {a : LengthTwoPartialCandidate n m // (a.2.1.val ∩ a.1.val).card = b ∧ P a}

/-- Bound one overlap fiber by a uniform parity-cycle discount. -/
theorem partialOverlap_actual_fiber_sum_le {n m b : ℕ} (hn : 0 < n) (hb : b ≤ m)
    (P : LengthTwoPartialCandidate n m → Prop) (e : ℝ)
    (hProb : ∀ a : LengthTwoPartialOverlapSubtype n m b P,
      randomTournamentProb n (lengthTwoPartialEvent a.val) ≤ (2 : ℝ) ^ e / (2 : ℝ) ^ m.choose 2) :
    (∑ a : LengthTwoPartialOverlapSubtype n m b P, randomTournamentProb n (lengthTwoPartialEvent a.val)) ≤
      lengthTwoDisjointProxy n m * (((m : ℝ) ^ 2 / (n : ℝ)) ^ b * (2 : ℝ) ^ e) := by
  let F := LengthTwoPartialOverlapSubtype n m b P
  let A := {a : LengthTwoPartialCandidate n m // (a.2.1.val ∩ a.1.val).card = b}
  let g (a : F) : A := ⟨a.val, a.property.1⟩
  have hG : Function.Injective g := by
    intro a c h
    exact Subtype.ext (congrArg (fun x : A => x.val) h)
  have hRaw : Fintype.card F * m.factorial ≤ n ^ (2 * m - b) * m ^ (2 * b) :=
    (Nat.mul_le_mul_right _ (Fintype.card_le_of_injective g hG)).trans (lengthTwoPartialCandidate_overlap_card_le_powers hb)
  have hFact : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hCard : (Fintype.card F : ℝ) ≤ (n : ℝ) ^ (2 * m - b) * (m : ℝ) ^ (2 * b) / m.factorial := by
    apply (le_div_iff₀ hFact).mpr
    exact_mod_cast hRaw
  have hPow : (n : ℝ) ^ (2 * m - b) = (n : ℝ) ^ (2 * m) / (n : ℝ) ^ b := by
    apply (eq_div_iff (pow_ne_zero _ hN.ne')).mpr
    rw [← pow_add, Nat.sub_add_cancel (by omega : b ≤ 2 * m)]
  have hMPow : (m : ℝ) ^ (2 * b) = ((m : ℝ) ^ 2) ^ b := pow_mul _ _ _
  calc
    _ ≤ ∑ _a : F, (2 : ℝ) ^ e / (2 : ℝ) ^ m.choose 2 := Finset.sum_le_sum fun a _ => hProb a
    _ = (Fintype.card F : ℝ) * ((2 : ℝ) ^ e / (2 : ℝ) ^ m.choose 2) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((n : ℝ) ^ (2 * m - b) * (m : ℝ) ^ (2 * b) / m.factorial) *
          ((2 : ℝ) ^ e / (2 : ℝ) ^ m.choose 2) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by rw [hPow, hMPow, lengthTwoDisjointProxy, div_pow]; ring

/-- The exact small-overlap partial-bijection sum is at most twice the
power proxy for the disjoint mean. -/
theorem eventually_lengthTwo_smallPartialOverlap_actual_sum_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let S := (Finset.range (m n + 1)).filter (fun (b : ℕ) => (b : ℝ) ≤ (19 / 20 : ℝ) * (m n : ℝ))
      (∑ b ∈ S, ∑ a : LengthTwoPartialOverlapSubtype n (m n) b lengthTwoNonInvolutive,
        randomTournamentProb n (lengthTwoPartialEvent a.val)) ≤ 2 * lengthTwoDisjointProxy n (m n) := by
  have hDecay : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 40 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_lengthTwo_smallOverlap_term_le hm, eventually_lengthTwoCenteredOrder_size hm,
    eventually_ge_atTop (1 : ℕ), hDecay.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hTerm hSize hn hr S
  let r := (n : ℝ) ^ (-(1 / 40 : ℝ))
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hDen : 0 < (n : ℝ) - (m n : ℝ) := sub_pos.mpr (by exact_mod_cast (show m n < n by omega))
  have hBase : 0 ≤ ((m n : ℝ) ^ 2) / (n : ℝ) :=
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hDiv : ((m n : ℝ) ^ 2) / (n : ℝ) ≤ ((m n : ℝ) ^ 2) / ((n : ℝ) - (m n : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hDen (sub_le_self _ (Nat.cast_nonneg _))
  have hP : 0 ≤ lengthTwoDisjointProxy n (m n) := by unfold lengthTwoDisjointProxy; positivity
  have hGeom := lengthTwo_geometric_sum_le_of_ge S 0 (r := r) (by positivity) hr (fun _ _ => Nat.zero_le _)
  calc
    _ ≤ ∑ b ∈ S, lengthTwoDisjointProxy n (m n) * r ^ b := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨hbN, hbSize⟩ := Finset.mem_filter.mp hb
      have hbM := Nat.le_of_lt_succ (Finset.mem_range.mp hbN)
      refine (partialOverlap_actual_fiber_sum_le (by omega) hbM lengthTwoNonInvolutive ((b : ℝ) ^ 2 / 4) ?_).trans ?_
      · intro a
        have h := (lengthTwoPartialEvent_probability_bounds a.val).1
        rw [Finset.inter_comm, a.property.1] at h
        exact h
      · refine mul_le_mul_of_nonneg_left ?_ hP
        have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBase hDiv b)
          (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ((b : ℝ) ^ 2 / 4))
        refine h.trans ((hTerm b hbSize).trans_eq ?_)
        unfold r
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        congr 1
        ring
    _ = lengthTwoDisjointProxy n (m n) * (∑ b ∈ S, r ^ b) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      calc
        _ ≤ lengthTwoDisjointProxy n (m n) * 2 :=
          mul_le_mul_of_nonneg_left (by simpa only [pow_zero, mul_one] using hGeom) hP
        _ = _ := mul_comm _ _

/-- The power proxy is at most `e` times the exact disjoint mean at every
bounded distance from the center, for all sufficiently large orders. -/
theorem eventually_lengthTwo_disjointProxy_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop, lengthTwoDisjointProxy n (m n) ≤ Real.exp 1 * lengthTwoNu n (m n) := by
  have hLog : Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop
  have hSquare : Tendsto (fun n : ℕ => log2 (n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.logb 2 x ^ 2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 2 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_lengthTwoCenteredOrder_size hm, eventually_ge_atTop (1 : ℕ),
    hLog.eventually_ge_atTop 1, (lengthTwoCenteredOrder_tendsto hm).eventually_lt_const (by norm_num : (4 : ℝ) < 5),
    hSquare.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 200)] with n hSize hn hL hRatio hSquare
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM := ((div_lt_iff₀ (by linarith : 0 < log2 (n : ℝ))).mp hRatio).le
  have hmSq := pow_le_pow_left₀ (Nat.cast_nonneg (m n)) hM 2
  have hSq := (div_le_iff₀ hn0).mp hSquare
  have hSmall : 2 * ((2 * m n : ℕ) : ℝ) ^ 2 / (n : ℝ) ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ hn0, one_mul]
    nlinarith only [hmSq, hSq]
  have hLogFall := (log_descFactorial_error (n := n) (m := 2 * m n) hn (by omega : 2 * (2 * m n) ≤ n)).2
  have hLogBound : Real.log ((n : ℝ) ^ (2 * m n)) ≤ 1 + Real.log (n.descFactorial (2 * m n) : ℝ) := by
    rw [Real.log_pow]
    linarith only [hSmall, hLogFall]
  have hFall : (0 : ℝ) < (n.descFactorial (2 * m n) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show 2 * m n ≤ n by omega)
  have hPower : (n : ℝ) ^ (2 * m n) ≤ Real.exp 1 * (n.descFactorial (2 * m n) : ℝ) := by
    calc
      _ = Real.exp (Real.log ((n : ℝ) ^ (2 * m n))) := (Real.exp_log (pow_pos hn0 _)).symm
      _ ≤ Real.exp (1 + Real.log (n.descFactorial (2 * m n) : ℝ)) := Real.exp_le_exp.mpr hLogBound
      _ = _ := by rw [Real.exp_add, Real.exp_log hFall]
  unfold lengthTwoDisjointProxy lengthTwoNu
  calc
    _ ≤ (Real.exp 1 * (n.descFactorial (2 * m n) : ℝ)) / (m n).factorial / (2 : ℝ) ^ (m n).choose 2 :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hPower (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by ring

private theorem cast_choose_two (j : ℕ) : (j.choose 2 : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
  by_cases h : j = 0
  · simp [h]
  · rw [Nat.choose_two_right, Nat.cast_div_charZero (Nat.even_mul_pred_self j).two_dvd,
      Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), Nat.cast_one, Nat.cast_ofNat]

private theorem refined_cycle_exponent_le {b d : ℕ} (hdb : d ≤ b) :
    ((d * d / 4 + (b.choose 2 - d.choose 2) / 3 : ℕ) : ℝ) ≤
      (b : ℝ) ^ 2 / 6 + (d : ℝ) ^ 2 / 12 := by
  have hd : (d : ℝ) ≤ b := by exact_mod_cast hdb
  have hId : (4 : ℝ) * ((d * d / 4 : ℕ) : ℝ) ≤ (d : ℝ) * (d : ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm 4] using Nat.div_mul_le_self (d * d) 4)
  have hDiff : (3 : ℝ) * (((b.choose 2 - d.choose 2) / 3 : ℕ) : ℝ) ≤ (b.choose 2 : ℝ) - (d.choose 2 : ℝ) := by
    rw [← Nat.cast_sub (Nat.choose_le_choose _ hdb)]
    exact_mod_cast (by simpa only [Nat.mul_comm 3] using Nat.div_mul_le_self (b.choose 2 - d.choose 2) 3)
  rw [cast_choose_two, cast_choose_two] at hDiff
  rw [Nat.cast_add]
  nlinarith only [hId, hDiff, hd]

/-- The partial candidates with large overlap but few short-cycle vertices. -/
def lengthTwoMiddleRegime {n m : ℕ} (a : LengthTwoPartialCandidate n m) : Prop :=
  lengthTwoNonInvolutive a ∧ ((lengthTwoPartialShortSet a).card : ℝ) ≤ (9 / 10 : ℝ) * (m : ℝ)

/-- The middle regime contributes at most twice the same disjoint proxy. -/
theorem eventually_lengthTwo_middlePartialOverlap_actual_sum_le {m : ℕ → ℕ} {C : ℝ}
    (hm : ∀ᶠ n : ℕ in atTop, |(m n : ℝ) - lengthTwoXn n| ≤ C) :
    ∀ᶠ n : ℕ in atTop,
      let S := (Finset.range (m n + 1)).filter (fun (b : ℕ) => (19 / 20 : ℝ) * (m n : ℝ) < (b : ℝ))
      (∑ b ∈ S, ∑ a : LengthTwoPartialOverlapSubtype n (m n) b lengthTwoMiddleRegime,
        randomTournamentProb n (lengthTwoPartialEvent a.val)) ≤ 2 * lengthTwoDisjointProxy n (m n) := by
  have hDecay : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 100 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_lengthTwo_middleOverlap_term_le hm, eventually_lengthTwoCenteredOrder_size hm,
    eventually_ge_atTop (1 : ℕ), hDecay.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hTerm hSize hn hr S
  let r := (n : ℝ) ^ (-(1 / 100 : ℝ))
  let D := ⌊(9 / 10 : ℝ) * (m n : ℝ)⌋₊
  let E (b : ℕ) := (b : ℝ) ^ 2 / 6 + (D : ℝ) ^ 2 / 12
  have hD : (D : ℝ) ≤ (9 / 10 : ℝ) * (m n : ℝ) := Nat.floor_le (by positivity)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hDen : 0 < (n : ℝ) - (m n : ℝ) := sub_pos.mpr (by exact_mod_cast (show m n < n by omega))
  have hBase : 0 ≤ ((m n : ℝ) ^ 2) / (n : ℝ) :=
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hDiv : ((m n : ℝ) ^ 2) / (n : ℝ) ≤ ((m n : ℝ) ^ 2) / ((n : ℝ) - (m n : ℝ)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hDen (sub_le_self _ (Nat.cast_nonneg _))
  have hP : 0 ≤ lengthTwoDisjointProxy n (m n) := by unfold lengthTwoDisjointProxy; positivity
  have hGeom := lengthTwo_geometric_sum_le_of_ge S 0 (r := r) (by positivity) hr (fun _ _ => Nat.zero_le _)
  calc
    _ ≤ ∑ b ∈ S, lengthTwoDisjointProxy n (m n) * r ^ b := by
      apply Finset.sum_le_sum
      intro b hb
      obtain ⟨hbN, hbSize⟩ := Finset.mem_filter.mp hb
      have hbM := Nat.le_of_lt_succ (Finset.mem_range.mp hbN)
      refine (partialOverlap_actual_fiber_sum_le (by omega) hbM lengthTwoMiddleRegime (E b) ?_).trans ?_
      · intro a
        let d := (lengthTwoPartialShortSet a.val).card
        have hdD : d ≤ D := Nat.le_floor a.property.2.2
        have hdb : d ≤ b := by
          have hSub := partialReversalShortVertices_subset_overlap
            (lengthTwoPartialDomain a.val) (lengthTwoPartialImage a.val)
          have hCard := Finset.card_le_card hSub
          rw [lengthTwoPartialOverlap_eq, Finset.inter_comm, a.property.1] at hCard
          exact hCard
        have h := (lengthTwoPartialEvent_probability_bounds a.val).2
        rw [Finset.inter_comm, a.property.1] at h
        refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hSq := pow_le_pow_left₀ (Nat.cast_nonneg d) (by exact_mod_cast hdD : (d : ℝ) ≤ D) 2
        exact (refined_cycle_exponent_le hdb).trans (by unfold E; linarith only [hSq])
      · refine mul_le_mul_of_nonneg_left ?_ hP
        have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBase hDiv b)
          (Real.rpow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (E b))
        refine h.trans ((hTerm b D (E b) hbM hbSize hD le_rfl).trans_eq ?_)
        unfold r
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        congr 1
        ring
    _ = lengthTwoDisjointProxy n (m n) * (∑ b ∈ S, r ^ b) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      calc
        _ ≤ lengthTwoDisjointProxy n (m n) * 2 :=
          mul_le_mul_of_nonneg_left (by simpa only [pow_zero, mul_one] using hGeom) hP
        _ = _ := mul_comm _ _

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
