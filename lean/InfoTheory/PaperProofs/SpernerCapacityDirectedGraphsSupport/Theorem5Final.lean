import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem5AtCutoffs
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateLargeLengthGridBound

/-! The printed simultaneous all-length concentration rate for random tournaments. -/

noncomputable section

open scoped BigOperators Classical
open Filter Asymptotics InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem final_error_scale_tendsto :
    Tendsto (fun L : ℝ => 8 * L ^ (-(9 / 32 : ℝ)) + 2 / ((rateShortCutoff L : ℝ) - 1) +
      40 * L ^ (-(2 : ℝ))) atTop (nhds 0) := by
  have hJ := (tendsto_natCast_atTop_atTop (R := ℝ)).comp rateShortCutoff_tendsto
  have hJ' : Tendsto (fun L : ℝ => (rateShortCutoff L : ℝ) - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [hJ.eventually_ge_atTop (a + 1)] with L hL
    change a + 1 ≤ (rateShortCutoff L : ℝ) at hL
    change a ≤ (rateShortCutoff L : ℝ) - 1
    linarith
  have hJinv : Tendsto (fun L : ℝ => 2 / ((rateShortCutoff L : ℝ) - 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hJ'
  have h1 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 9 / 32 by norm_num)).const_mul (8 : ℝ)
  have h2 := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).const_mul (40 : ℝ)
  simpa only [mul_zero, add_zero] using (h1.add hJinv).add h2

set_option maxHeartbeats 2000000 in
/-- Theorem 5. For every positive tolerance on the failure probability, the entire
family of rates obeys the displayed triple-logarithmic estimate for all large `n`. -/
theorem thm5_simultaneous_all_length_concentration (hBLM : BoucheronLugosiMassartInput)
    (hES : InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap.EfronStein)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      randomTournamentProb n (fun ω => ∀ k : ℕ, 1 ≤ k →
        |spernerLogRate (tournamentOfBits n ω) k -
          randomTournamentExpect n (fun η => spernerLogRate (tournamentOfBits n η) k)| ≤
            108 * (Real.log (Real.log (Real.log (n : ℝ)))) ^ (3 / 2 : ℝ) /
              (Real.log (Real.log (n : ℝ))) ^ (1 / 4 : ℝ)) ≥ 1 - ε := by
  let L (n : ℕ) := Real.log (n : ℝ)
  let J (n : ℕ) := rateShortCutoff (L n)
  let t (n : ℕ) := ⌈L n⌉₊
  let z (n : ℕ) := rateTolerance (J n : ℝ)
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hJ := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (rateShortCutoff_tendsto.comp hL)
  have hZ := rateTolerance_tendsto.comp hJ
  have hB := Real.tendsto_log_atTop.comp hL
  have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).comp hL
  have hlg := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 32 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (16 : ℕ), ceil_log_transitive_size,
    hL.eventually_ge_atTop 2, hL.eventually_ge_atTop (Real.exp (6 * (1 + Real.log 2))),
    hB.eventually_ge_atTop 64, hJ.eventually_ge_atTop 2, hJ.eventually_ge_atTop (Real.exp 3),
    hJ.eventually_ge_atTop (3 * Real.exp 1), hZ.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hpow.eventually_ge_atTop 16, hL.eventually hlg, hL.eventually rateTolerance_cutoff_lower,
    hL.eventually (largeLength_tail_superpolynomial 10),
    (final_error_scale_tendsto.comp hL).eventually (Iic_mem_nhds hε)] with
    n hn htn hL2 hLexp hB64 hJ2 hJexp hJbig hz1 hpow16 hlogu hzL hlarge herr
  let B := Real.log (L n)
  let u := L n ^ (1 / 8 : ℝ)
  let p := 2 * L n ^ (-(10 : ℝ))
  change (2 : ℝ) ≤ L n at hL2
  change Real.exp (6 * (1 + Real.log 2)) ≤ L n at hLexp
  change (64 : ℝ) ≤ B at hB64
  change (2 : ℝ) ≤ (J n : ℝ) at hJ2
  change Real.exp 3 ≤ (J n : ℝ) at hJexp
  change 3 * Real.exp 1 ≤ (J n : ℝ) at hJbig
  change z n ≤ 1 at hz1
  change 16 ≤ L n ^ (3 / 4 : ℝ) at hpow16
  change ‖B‖ ≤ 1 * ‖L n ^ (1 / 32 : ℝ)‖ at hlogu
  change L n ^ (-(1 / 16 : ℝ)) ≤ z n at hzL
  have hL₀ : 0 < L n := by linarith
  have hL₁ : 1 ≤ L n := by linarith
  have hB₀ : 0 < B := by linarith
  have hB1 : 1 ≤ B := by linarith
  have hlogu' : B ≤ L n ^ (1 / 32 : ℝ) := by
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg hB₀.le,
      abs_of_nonneg (Real.rpow_nonneg hL₀.le _)] using hlogu
  have hLt : L n ≤ (t n : ℝ) := Nat.le_ceil _
  have ht1 : 1 < (t n : ℝ) := by linarith
  have ht1Nat : 1 < t n := by exact_mod_cast ht1
  have ht₀ : 0 < (t n : ℝ) := by linarith
  have hLt2 : (t n : ℝ) ≤ 2 * L n := by
    have h := Nat.ceil_lt_add_one hL₀.le
    change (t n : ℝ) < L n + 1 at h
    linarith
  have htlog : 6 * (1 + Real.log 2) ≤ Real.log (t n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) (hLexp.trans hLt)
    rwa [Real.log_exp] at h
  have hJnat : 2 ≤ J n := by exact_mod_cast hJ2
  have hJ₀ : (0 : ℝ) < J n := by linarith
  have hJlog : 3 ≤ Real.log (J n : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hJexp
    rwa [Real.log_exp] at h
  have hJLarge : 3 / (J n : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, div_le_iff₀ hJ₀, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
    exact hJbig
  have hJfloor : (J n : ℝ) ≤ Real.sqrt B / 4 := Nat.floor_le (by positivity)
  have hJb : (J n : ℝ) ≤ B := by
    have h : Real.sqrt B ≤ B := (Real.sqrt_le_left hB₀.le).mpr (by
      nlinarith only [mul_nonneg hB₀.le (sub_nonneg.mpr hB1)])
    exact hJfloor.trans (by linarith)
  have hJratio : (J n : ℝ) ^ 2 ≤ Real.log (t n : ℝ) / 16 := by
    have h := pow_le_pow_left₀ hJ₀.le hJfloor 2
    rw [div_pow, Real.sq_sqrt hB₀.le] at h
    have htL : B ≤ Real.log (t n : ℝ) := Real.log_le_log hL₀ hLt
    norm_num at h
    linarith
  have hJu' : (J n : ℝ) ≤ L n ^ (1 / 32 : ℝ) := hJb.trans hlogu'
  have hJquarter : (J n : ℝ) ≤ (t n : ℝ) ^ (1 / 4 : ℝ) := hJu'.trans
    ((Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)).trans (Real.rpow_le_rpow hL₀.le hLt (by norm_num)))
  have hJt : (J n : ℝ) ≤ Real.sqrt (t n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact hJquarter.trans (Real.rpow_le_rpow_of_exponent_le ht1.le (by norm_num))
  have hJu : (J n : ℝ) ≤ u := hJu'.trans (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num))
  have huL : u ≤ L n := by
    change L n ^ (1 / 8 : ℝ) ≤ L n
    calc
      _ ≤ L n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)
      _ = _ := Real.rpow_one _
  have hlog : B ≤ u := hlogu'.trans (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num))
  have hsmall : 16 * u ^ 2 ≤ L n := by
    change 16 * (L n ^ (1 / 8 : ℝ)) ^ (2 : ℕ) ≤ L n
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le,
      show (1 / 8 : ℝ) * ↑(2 : ℕ) = 1 / 4 by norm_num]
    calc
      _ ≤ L n ^ (3 / 4 : ℝ) * L n ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hpow16 (by positivity)
      _ = _ := by rw [← Real.rpow_add hL₀]; norm_num
  have hz : 0 < z n := (Real.rpow_pos_of_pos hL₀ _).trans_le hzL
  have hzJ : 108 * Real.log (J n : ℝ) ^ 3 ≤ z n ^ 2 * (J n : ℝ) := by
    change _ ≤ rateTolerance (J n : ℝ) ^ 2 * (J n : ℝ)
    rw [rateTolerance_calibration (one_le_two.trans hJ2)]
    have hnn := pow_nonneg (show 0 ≤ Real.log (J n : ℝ) by linarith) 3
    linarith
  have hq : (t n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-1) := by
    rw [Real.rpow_def_of_pos ht₀]
    apply Real.exp_le_exp.mpr
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hsL : Real.sqrt (t n : ℝ) ≤ L n := by
    rw [Real.sqrt_le_left hL₀.le]
    exact hLt2.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hL2) hL₀.le])
  have hsLower : L n ^ (1 / 3 : ℝ) ≤ Real.sqrt (t n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num)).trans
      (Real.rpow_le_rpow hL₀.le hLt (by norm_num))
  have hqLarge : 3 / Real.sqrt (t n : ℝ) ≤ Real.exp (-1) :=
    (div_le_div_of_nonneg_left (by norm_num) hJ₀ hJt).trans hJLarge
  have hp := hlarge (Real.sqrt (t n : ℝ)) (z n) hsLower hsL hzL hqLarge
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have hnL : L n ≤ (n : ℝ) ^ 2 := by
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact (Real.log_le_sub_one_of_pos hn₀).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hn₁) hn₀.le])
  have hShort := rate_short_errors_decay hL₁ hJ₀.le hJu' hLt hLt2 hlogu' hnL hzL
  have hLong : 20 * L n ^ (8 : ℕ) * p = 40 * L n ^ (-(2 : ℝ)) := by
    dsimp only [p]
    rw [← Real.rpow_natCast, show (20 : ℝ) * L n ^ (↑(8 : ℕ) : ℝ) * (2 * L n ^ (-(10 : ℝ))) =
      40 * (L n ^ (↑(8 : ℕ) : ℝ) * L n ^ (-(10 : ℝ))) by ring, ← Real.rpow_add hL₀]
    norm_num
  have hBudget :
      let q := (t n : ℝ) ^ (-(1 / 2 : ℝ))
      (J n : ℝ) * ((q * (1 - Real.log q) ^ 2 + (4 / Real.exp 1) * ((J n : ℝ) / (n : ℝ) ^ 2)) / z n ^ 2) +
        2 / ((J n : ℝ) - 1) + 20 * L n ^ (8 : ℕ) * p ≤ ε := by
    dsimp only
    rw [hLong]
    exact (add_le_add (add_le_add hShort (le_refl _)) (le_refl _)).trans herr
  have hAll := thm5_at_cutoffs hBLM hES (by omega : 2 ≤ n) ht1Nat htn htlog hJnat hJlog hJt hJLarge
    hJratio hJquarter hLt hL₁ hJu huL hlog hsmall hz hz1 hzL hzJ hq hp₀ hp hBudget
  have hZn : 3 * z n ≤ 108 * (Real.log B) ^ (3 / 2 : ℝ) / B ^ (1 / 4 : ℝ) := by
    have h := rateTolerance_cutoff_upper hL₀ hB64
    calc
      _ ≤ 3 * (36 * (Real.log B) ^ (3 / 2 : ℝ) / B ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by ring
  let oldEvent (ω : TournamentBits n) := ∀ k : ℕ, 1 ≤ k →
    |spernerLogRate (tournamentOfBits n ω) k -
      randomTournamentExpect n (fun η => spernerLogRate (tournamentOfBits n η) k)| ≤ 3 * z n
  let newEvent (ω : TournamentBits n) := ∀ k : ℕ, 1 ≤ k →
    |spernerLogRate (tournamentOfBits n ω) k -
      randomTournamentExpect n (fun η => spernerLogRate (tournamentOfBits n η) k)| ≤
      108 * (Real.log B) ^ (3 / 2 : ℝ) / B ^ (1 / 4 : ℝ)
  have hmono : randomTournamentProb n oldEvent ≤ randomTournamentProb n newEvent := by
    simpa only [Finset.sum_singleton] using probability_le_sum_of_cover ({()} : Finset Unit) oldEvent
      (fun _ => newEvent) (fun ω hω => ⟨(), Finset.mem_singleton_self _, fun k hk => (hω k hk).trans hZn⟩)
  exact hAll.trans hmono

/-- Theorem 5 in the printed supremum formulation. -/
theorem thm5_simultaneous_all_length_sup (hBLM : BoucheronLugosiMassartInput)
    (hES : InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap.EfronStein)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      randomTournamentProb n (fun ω =>
        sSup {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x =
          |spernerLogRate (tournamentOfBits n ω) k -
            randomTournamentExpect n (fun η => spernerLogRate (tournamentOfBits n η) k)|} ≤
            108 * (Real.log (Real.log (Real.log (n : ℝ)))) ^ (3 / 2 : ℝ) /
              (Real.log (Real.log (n : ℝ))) ^ (1 / 4 : ℝ)) ≥ 1 - ε := by
  filter_upwards [thm5_simultaneous_all_length_concentration hBLM hES hε] with n hn
  let err (ω : TournamentBits n) (k : ℕ) := |spernerLogRate (tournamentOfBits n ω) k -
    randomTournamentExpect n (fun η => spernerLogRate (tournamentOfBits n η) k)|
  let b := 108 * (Real.log (Real.log (Real.log (n : ℝ)))) ^ (3 / 2 : ℝ) /
    (Real.log (Real.log (n : ℝ))) ^ (1 / 4 : ℝ)
  let P (ω : TournamentBits n) := ∀ k : ℕ, 1 ≤ k → err ω k ≤ b
  let Q (ω : TournamentBits n) := sSup {x : ℝ | ∃ k : ℕ, 1 ≤ k ∧ x = err ω k} ≤ b
  have hImp (ω : TournamentBits n) (h : P ω) : Q ω := by
    apply csSup_le
    · exact ⟨err ω 1, 1, le_rfl, rfl⟩
    · rintro _ ⟨k, hk, rfl⟩
      exact h k hk
  have hmono : randomTournamentProb n P ≤ randomTournamentProb n Q := by
    simpa only [Finset.sum_singleton] using probability_le_sum_of_cover ({()} : Finset Unit) P
      (fun _ => Q) (fun ω hω => ⟨(), Finset.mem_singleton_self _, hImp ω hω⟩)
  exact hn.trans hmono

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
