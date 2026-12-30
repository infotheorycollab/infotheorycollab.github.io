import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Overlapping

/-! The quantitative overlapping-array estimate at the short lengths in Theorem 5. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A single failure event in the short-length injective bound has probability at most `n⁻²`. -/
theorem short_injective_good_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {u : ℝ} (hku : (k : ℝ) ≤ u) (huL : u ≤ Real.log (n : ℝ))
    (hlog : Real.log (Real.log (n : ℝ)) ≤ u) (hsmall : 16 * u ^ 2 ≤ Real.log (n : ℝ)) :
    randomTournamentProb n (fun ω => (2 : ℝ) ^ (k + 1) * (k : ℝ) * Real.log (n : ℝ) <
      (injectiveSpernerMax (tournamentOfBits n ω) k : ℝ)) ≤ ((n : ℝ) ^ 2)⁻¹ := by
  let L := Real.log (n : ℝ)
  let T := (2 : ℝ) ^ (k + 1) * (k : ℝ) * L
  let m := ⌈T⌉₊
  change 16 * u ^ 2 ≤ L at hsmall
  change Real.log L ≤ u at hlog
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hu0 : 0 ≤ u := hk0.le.trans hku
  have hL2 : 2 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hT0 : 0 < T := by dsimp [T]; positivity
  have hmge : T ≤ (m : ℝ) := Nat.le_ceil _
  have hp2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hm6 : (6 : ℝ) ≤ m := by
    have hpower : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 := mul_le_mul hpower hk2 (by norm_num) (by positivity : 0 ≤ (2 : ℝ) ^ (k + 1))
    have h2 := mul_le_mul h1 hL2 (by norm_num) (show 0 ≤ (2 : ℝ) ^ (k + 1) * (k : ℝ) by positivity)
    have h3 : 16 ≤ T := by simpa only [T, show (4 : ℝ) * 2 * 2 = 16 by norm_num] using h2
    linarith
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hmUpper : (m : ℝ) ≤ (2 : ℝ) ^ (k + 2) * (k : ℝ) * L := by
    have hceil := Nat.ceil_lt_add_one hT0.le
    have hT1 : 1 ≤ T := by
      dsimp [T]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp2 (by linarith)) (by linarith)
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    calc
      _ ≤ T + 1 := hceil.le
      _ ≤ T + T := add_le_add (le_refl _) hT1
      _ = _ := by dsimp [T]; ring
  have hKmlog : Real.log ((k * m : ℕ) : ℝ) ≤ 6 * u := by
    have hM : ((k * m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) * (k : ℝ) ^ 2 * L := by
      rw [Nat.cast_mul]
      calc
        _ ≤ (k : ℝ) * ((2 : ℝ) ^ (k + 2) * (k : ℝ) * L) := mul_le_mul_of_nonneg_left hmUpper hk0.le
        _ = _ := by ring
    have hlogM := Real.log_le_log (by exact_mod_cast (show 0 < k * m by positivity)) hM
    rw [Real.log_mul (by positivity) hL0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlogM
    have hklog := (Real.log_le_log hk0 (hku.trans huL)).trans hlog
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    push_cast at hlogM ⊢
    linarith only [hlogM, hklog, hlog, hk2, hku,
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (k : ℝ) + 2)]
  have hlam := lambdaK_bounds hk
  have hlam0 : 0 < lambdaK k := (zpow_pos (by norm_num) _).trans_le hlam.1
  have hlam1 : lambdaK k ≤ 1 := hlam.2.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hmTerm : 2 * L ≤ (lambdaK k / (2 * (k : ℝ))) * (m : ℝ) := by
    have hprod : (2 : ℝ) ^ (1 - (k : ℤ)) * (2 : ℝ) ^ (k + 1) = 4 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), show 1 - (k : ℤ) + ((k + 1 : ℕ) : ℤ) = 2 by omega]
      norm_num
    calc
      _ = ((2 : ℝ) ^ (1 - (k : ℤ)) * (2 : ℝ) ^ (k + 1)) * L / 2 := by rw [hprod]; ring
      _ = (((2 : ℝ) ^ (1 - (k : ℤ))) / (2 * (k : ℝ))) * T := by
        dsimp [T]
        field_simp [hk0.ne'] <;> ring
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right hlam.1 (by positivity)) hmge hT0.le (by positivity)
  have hconst : lambdaK k / (2 * (k : ℝ)) * (1 + (k : ℝ) * (k.choose 2 : ℝ)) ≤ u ^ 2 := by
    have hcho : (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow k 2
    have hksq := pow_le_pow_left₀ hk0.le hku 2
    calc
      _ ≤ (1 / (2 * (k : ℝ))) * (1 + (k : ℝ) * (k : ℝ) ^ 2) := by
        gcongr
      _ ≤ (k : ℝ) ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))]
        nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ k) (n := 3)]
      _ ≤ _ := hksq
  have herr : (k : ℝ) * Real.log ((k * m : ℕ) : ℝ) ≤ 6 * u ^ 2 := by
    calc
      _ ≤ (k : ℝ) * (6 * u) := mul_le_mul_of_nonneg_left hKmlog hk0.le
      _ ≤ u * (6 * u) := mul_le_mul_of_nonneg_right hku (mul_nonneg (by norm_num) hu0)
      _ = _ := by ring
  have hExpCoeff : L + (k : ℝ) * Real.log ((k * m : ℕ) : ℝ) -
      (lambdaK k / (2 * (k : ℝ))) * ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ)) ≤ -L / 2 := by
    calc
      _ = L + (k : ℝ) * Real.log ((k * m : ℕ) : ℝ) +
          (lambdaK k / (2 * (k : ℝ))) * (1 + (k : ℝ) * (k.choose 2 : ℝ)) -
          (lambdaK k / (2 * (k : ℝ))) * (m : ℝ) := by ring
      _ ≤ L + 6 * u ^ 2 + u ^ 2 - 2 * L := by linarith only [herr, hconst, hmTerm]
      _ ≤ _ := by linarith only [hsmall, sq_nonneg u]
  change randomTournamentProb n (fun ω => T < (injectiveSpernerMax (tournamentOfBits n ω) k : ℝ)) ≤ _
  have hsubset : randomTournamentProb n (fun ω => T < (injectiveSpernerMax (tournamentOfBits n ω) k : ℝ)) ≤
      randomTournamentProb n (fun ω => m ≤ injectiveSpernerMax (tournamentOfBits n ω) k) := by
    have hSub ω (h : T < (injectiveSpernerMax (tournamentOfBits n ω) k : ℝ)) :
        m ≤ injectiveSpernerMax (tournamentOfBits n ω) k := Nat.ceil_le.mpr h.le
    simpa only [Finset.sum_singleton] using probability_le_sum_of_cover ({()} : Finset Unit)
      (fun ω => T < (injectiveSpernerMax (tournamentOfBits n ω) k : ℝ))
      (fun _ ω => m ≤ injectiveSpernerMax (tournamentOfBits n ω) k)
      (fun ω h => ⟨(), Finset.mem_singleton_self _, hSub ω h⟩)
  refine hsubset.trans ((injectiveSpernerMax_upper_prob_le (by omega) hk hm1).trans ?_)
  have hterm (b : ℕ) (hb : b ∈ Finset.Icc m (min n (k * m))) :
      Real.exp ((b : ℝ) * (L + (k : ℝ) * Real.log ((k * m : ℕ) : ℝ) -
        (lambdaK k / (2 * (k : ℝ))) * ((m : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ)))) ≤ Real.exp (-3 * L) := by
    apply Real.exp_le_exp.mpr
    have hbm : (m : ℝ) ≤ b := by exact_mod_cast (Finset.mem_Icc.mp hb).1
    have hb6 : (6 : ℝ) ≤ b := hm6.trans hbm
    exact (mul_le_mul_of_nonneg_left hExpCoeff (Nat.cast_nonneg _)).trans (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb6) hL0.le])
  have hcard : (Finset.Icc m (min n (k * m))).card ≤ n := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ _b ∈ Finset.Icc m (min n (k * m)), Real.exp (-3 * L) := Finset.sum_le_sum hterm
    _ ≤ (n : ℝ) * Real.exp (-3 * L) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.exp_pos _).le
    _ = _ := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [show (n : ℝ) * Real.exp (-3 * L) = Real.exp (L + -3 * L) by
        rw [Real.exp_add, show Real.exp L = (n : ℝ) from Real.exp_log hn0]]
      have he2 : Real.exp (2 * L) = (n : ℝ) ^ 2 := by
        simpa only [Nat.cast_ofNat, show Real.exp L = (n : ℝ) from Real.exp_log hn0] using Real.exp_nat_mul L 2
      rw [show L + -3 * L = -(2 * L) by ring, Real.exp_neg, he2]

/-- At all lengths in the short cutoff the total failure probability is at most
`J / n²`. This event is common to each of the small-length variance bounds. -/
theorem short_injective_bad_union {n J : ℕ} (hn : 2 ≤ n)
    {u : ℝ} (hJu : (J : ℝ) ≤ u) (huL : u ≤ Real.log (n : ℝ))
    (hlog : Real.log (Real.log (n : ℝ)) ≤ u) (hsmall : 16 * u ^ 2 ≤ Real.log (n : ℝ)) :
    randomTournamentProb n (fun ω => ∃ k ∈ Finset.Icc 2 J,
      (2 : ℝ) ^ (k + 1) * (k : ℝ) * Real.log (n : ℝ) <
        (injectiveSpernerMax (tournamentOfBits n ω) k : ℝ)) ≤ (J : ℝ) / (n : ℝ) ^ 2 := by
  let Q (k : ℕ) (ω : TournamentBits n) :=
    (2 : ℝ) ^ (k + 1) * (k : ℝ) * Real.log (n : ℝ) <
      (injectiveSpernerMax (tournamentOfBits n ω) k : ℝ)
  refine (probability_le_sum_of_cover (Finset.Icc 2 J) _ Q (fun _ h => h)).trans ?_
  have hcard : (Finset.Icc 2 J).card ≤ J := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ _k ∈ Finset.Icc 2 J, ((n : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk2, hkJ⟩ := Finset.mem_Icc.mp hk
      exact short_injective_good_bound hn hk2 ((by exact_mod_cast hkJ : (k : ℝ) ≤ J).trans hJu) huL hlog hsmall
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
