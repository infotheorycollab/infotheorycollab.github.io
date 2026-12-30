import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateCutoffScales

/-! Summing the three ranges of failure estimates in the all-length theorem. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- The intermediate errors have a uniform bound over every finite end length. -/
private theorem inverseCube_tail_sum {J K : ℕ} (hJ : 2 ≤ J) (hJK : J ≤ K) :
    ∑ k ∈ Finset.range K, (if J ≤ k then 2 / (k : ℝ) ^ 3 else 0) ≤
      2 / ((J : ℝ) - 1) - 2 / ((K : ℝ) - 1) := by
  induction K, hJK using Nat.le_induction with
  | base =>
    have hzero : (∑ k ∈ Finset.range J, (if J ≤ k then 2 / (k : ℝ) ^ 3 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [if_neg (not_le.mpr (Finset.mem_range.mp hk))]
    rw [hzero, sub_self]
  | succ K hJK ih =>
    have hK : 2 ≤ K := hJ.trans hJK
    have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hK0 : (0 : ℝ) < K := by linarith
    have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
    have hstep : 2 / (K : ℝ) ^ 3 ≤ 2 / ((K : ℝ) - 1) - 2 / (K : ℝ) := by
      rw [div_sub_div _ _ hKm1.ne' hK0.ne']
      have hDen : ((K : ℝ) - 1) * (K : ℝ) ≤ (K : ℝ) ^ 3 := by
        calc
          _ ≤ (K : ℝ) * (K : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hK0.le
          _ ≤ _ := by
            have hh : (1 : ℝ) ≤ K := by linarith
            simpa only [pow_two] using pow_le_pow_right₀ hh (by decide : (2 : ℕ) ≤ 3)
      rw [show 2 * (K : ℝ) - ((K : ℝ) - 1) * 2 = 2 by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hDen
    rw [Finset.sum_range_succ, if_pos hJK, Nat.cast_succ, add_sub_cancel_right]
    linarith only [ih, hstep]

/-- A common short-length error and summable intermediate tails can be added to
one high-length grid error without reference to the number of all larger lengths. -/
theorem rate_errors_sum_le {J K : ℕ} (hJ : 2 ≤ J) (hJK : J ≤ K) {e : ℝ} (he : 0 ≤ e) :
    ∑ k : Fin K, (if k.1 < 2 then 0 else if k.1 < J then e else 2 / (k.1 : ℝ) ^ 3) ≤
      (J : ℝ) * e + 2 / ((J : ℝ) - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < 2 then 0 else if k < J then e else 2 / (k : ℝ) ^ 3)]
  have h1 : ∑ k ∈ Finset.range K, (if k < J then e else 0) = (J : ℝ) * e := by
    rw [← Finset.sum_filter]
    have hset : (Finset.range K).filter (fun k => k < J) = Finset.range J := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun hk => ⟨hk.trans_le hJK, hk⟩⟩
    rw [hset, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 := inverseCube_tail_sum hJ hJK
  have hK0 : (0 : ℝ) ≤ (K : ℝ) - 1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ K by omega))
  have hnonneg : 0 ≤ 2 / ((K : ℝ) - 1) := by positivity
  have hsum : ∑ k ∈ Finset.range K, (if k < 2 then 0 else if k < J then e else 2 / (k : ℝ) ^ 3) ≤
      (∑ k ∈ Finset.range K, (if k < J then e else 0)) +
        ∑ k ∈ Finset.range K, (if J ≤ k then 2 / (k : ℝ) ^ 3 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk2 : k < 2
    · have hkJ := hk2.trans_le hJ
      simp [hk2, hkJ, not_le.mpr hkJ, he]
    · by_cases hkJ : k < J
      · simp [hk2, hkJ, not_le.mpr hkJ]
      · simp [hk2, hkJ, le_of_not_gt hkJ]
  linarith

/-- A uniform bound for the total contribution of all short lengths. -/
theorem rate_short_errors_decay {L J t n z : ℝ} (hL : 1 ≤ L) (hJ0 : 0 ≤ J)
    (hJ : J ≤ L ^ (1 / 32 : ℝ)) (hLt : L ≤ t) (htL : t ≤ 2 * L)
    (hlog : Real.log L ≤ L ^ (1 / 32 : ℝ)) (hLn : L ≤ n ^ 2) (hz : L ^ (-(1 / 16 : ℝ)) ≤ z) :
    let q := t ^ (-(1 / 2 : ℝ))
    J * ((q * (1 - Real.log q) ^ 2 + (4 / Real.exp 1) * (J / n ^ 2)) / z ^ 2) ≤
      8 * L ^ (-(9 / 32 : ℝ)) := by
  intro q
  have hL0 := zero_lt_one.trans_le hL
  have hz0 := (Real.rpow_pos_of_pos hL0 _).trans_le hz
  have ht0 := hL0.trans_le hLt
  have ht1 := hL.trans hLt
  let u := L ^ (1 / 32 : ℝ)
  have hu : 1 ≤ u := Real.one_le_rpow hL (by norm_num)
  have hq0 : 0 < q := Real.rpow_pos_of_pos ht0 _
  have htlog := Real.log_le_log ht0 htL
  rw [Real.log_mul (by norm_num) hL0.ne'] at htlog
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hG : 0 ≤ 1 - Real.log q ∧ 1 - Real.log q ≤ 2 * u := by
    dsimp [q]
    rw [Real.log_rpow ht0]
    exact ⟨by linarith [Real.log_nonneg ht1], by linarith⟩
  have hq : q ≤ L ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hL0 hLt (by norm_num)
  have h1 : q * (1 - Real.log q) ^ 2 ≤ 4 * L ^ (-(7 / 16 : ℝ)) := by
    calc
      _ ≤ L ^ (-(1 / 2 : ℝ)) * (2 * u) ^ 2 :=
        mul_le_mul hq (pow_le_pow_left₀ hG.1 hG.2 _) (sq_nonneg _) (by positivity)
      _ = _ := by
        dsimp only [u]
        rw [mul_pow, ← Real.rpow_natCast (L ^ (1 / 32 : ℝ)) 2, ← Real.rpow_mul hL0.le,
          mul_left_comm, ← Real.rpow_add hL0]
        norm_num
  have h2 : (4 / Real.exp 1) * (J / n ^ 2) ≤ 4 * L ^ (-(7 / 16 : ℝ)) := by
    have he : (4 : ℝ) / Real.exp 1 ≤ 4 := (div_le_iff₀ (Real.exp_pos _)).mpr (by
      linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)])
    calc
      _ ≤ 4 * (u / L) := mul_le_mul he ((div_le_div_of_nonneg_left hJ0 hL0 hLn).trans (div_le_div_of_nonneg_right hJ hL0.le)) (by positivity) (by norm_num)
      _ = 4 * L ^ (-(31 / 32 : ℝ)) := by
        dsimp only [u]
        rw [show L ^ (1 / 32 : ℝ) / L = L ^ (1 / 32 - 1 : ℝ) by
          rw [Real.rpow_sub hL0, Real.rpow_one]]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)
  have hz2 : L ^ (-(1 / 8 : ℝ)) ≤ z ^ 2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hL0.le _) hz 2
    rw [← Real.rpow_natCast (L ^ (-(1 / 16 : ℝ))) 2, ← Real.rpow_mul hL0.le,
      show (-(1 / 16 : ℝ)) * ↑(2 : ℕ) = -(1 / 8) by norm_num] at h
    exact h
  calc
    _ ≤ u * ((8 * L ^ (-(7 / 16 : ℝ))) / L ^ (-(1 / 8 : ℝ))) := by
      apply mul_le_mul hJ _ (by positivity) (by positivity)
      have hnum : q * (1 - Real.log q) ^ 2 + 4 / Real.exp 1 * (J / n ^ 2) ≤ 8 * L ^ (-(7 / 16 : ℝ)) := by linarith
      exact (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL0 _) hz2).trans
        (div_le_div_of_nonneg_right hnum (by positivity))
    _ = _ := by
      dsimp only [u]
      rw [← mul_div_assoc, mul_left_comm, ← Real.rpow_add hL0, mul_div_assoc, ← Real.rpow_sub hL0]
      norm_num

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
