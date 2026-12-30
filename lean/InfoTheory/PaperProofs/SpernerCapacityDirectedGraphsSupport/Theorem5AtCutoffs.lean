import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateIntermediateLengths
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateSmallLengthRatio
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateSmallLengthVariance
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateShortGoodEvent
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.RateUnionArithmetic
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem5Union

/-! The finite-size form of Theorem 5 before the logarithmic scales are substituted. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private theorem zero_oneLength_rate {n : ℕ} (hn : 2 ≤ n) (z : ℝ) (hz : 0 < z) :
    randomTournamentProb n (fun ω => |spernerLogRate (tournamentOfBits n ω) 1 -
      randomTournamentExpect n (fun η => spernerLogRate (tournamentOfBits n η) 1)| > z) = 0 := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hzero (ω : TournamentBits n) : spernerLogRate (tournamentOfBits n ω) 1 = 0 := by
    unfold spernerLogRate
    rw [spernerMaxCode_one_tournament (isTournament_tournamentOfBits n ω)]
    norm_num
  simp [hzero, randomTournamentExpect, randomTournamentProb, not_lt.mpr hz.le]

set_option maxHeartbeats 800000 in
/-- The three length ranges combine into a bound using only the displayed numerical
conditions on the two cutoffs and the tolerance. -/
theorem thm5_at_cutoffs (hBLM : BoucheronLugosiMassartInput)
    (hES : InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap.EfronStein)
    {n J t : ℕ} (hn : 2 ≤ n) (ht : 1 < t) (htn : 2 ^ (t - 1) ≤ n - 1)
    (htLarge : 6 * (1 + Real.log 2) ≤ Real.log (t : ℝ))
    (hJ : 2 ≤ J) (hJlog : 3 ≤ Real.log (J : ℝ)) (hJt : (J : ℝ) ≤ Real.sqrt t)
    (hJLarge : 3 / (J : ℝ) ≤ Real.exp (-1))
    (hJratio : (J : ℝ) ^ 2 ≤ Real.log (t : ℝ) / 16)
    (hJpow : (J : ℝ) ≤ (t : ℝ) ^ (1 / 4 : ℝ))
    (hLt : Real.log (n : ℝ) ≤ t) (hL : 1 ≤ Real.log (n : ℝ))
    {u z p ε : ℝ} (hJu : (J : ℝ) ≤ u) (huL : u ≤ Real.log (n : ℝ))
    (hlog : Real.log (Real.log (n : ℝ)) ≤ u) (hsmall : 16 * u ^ 2 ≤ Real.log (n : ℝ))
    (hz : 0 < z) (hz1 : z ≤ 1) (hzL : (Real.log (n : ℝ)) ^ (-(1 / 16 : ℝ)) ≤ z)
    (hzJ : 108 * Real.log (J : ℝ) ^ 3 ≤ z ^ 2 * (J : ℝ))
    (hq : (t : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.exp (-1))
    (hp0 : 0 ≤ p)
    (hp : let q := 3 / Real.sqrt (t : ℝ)
      2 * Real.exp (-(z ^ 2 / (3 * (q * (1 - Real.log q) ^ 2)))) ≤ p)
    (hε : let q := (t : ℝ) ^ (-(1 / 2 : ℝ))
      (J : ℝ) * ((q * (1 - Real.log q) ^ 2 + (4 / Real.exp 1) * ((J : ℝ) / (n : ℝ) ^ 2)) / z ^ 2) +
        2 / ((J : ℝ) - 1) + 20 * Real.log (n : ℝ) ^ (8 : ℕ) * p ≤ ε) :
    randomTournamentProb n (fun ω => ∀ k : ℕ, 1 ≤ k →
      |spernerLogRate (tournamentOfBits n ω) k -
        randomTournamentExpect n (fun η => spernerLogRate (tournamentOfBits n η) k)| ≤ 3 * z) ≥ 1 - ε := by
  let K : ℕ := ⌈Real.sqrt (t : ℝ)⌉₊
  let L := Real.log (n : ℝ)
  let q := (t : ℝ) ^ (-(1 / 2 : ℝ))
  let e := (q * (1 - Real.log q) ^ 2 + (4 / Real.exp 1) * ((J : ℝ) / (n : ℝ) ^ 2)) / z ^ 2
  let err (k : ℕ) : ℝ := if k < 2 then 0 else if k < J then e else 2 / (k : ℝ) ^ 3
  have hJK : J ≤ K := by exact_mod_cast hJt.trans (Nat.le_ceil (Real.sqrt (t : ℝ)))
  have hK : 2 ≤ K := hJ.trans hJK
  have htR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hs := Real.sqrt_pos.mpr htR
  have hsLarge : 3 / Real.sqrt (t : ℝ) ≤ Real.exp (-1) :=
    (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0 < J by omega) : (0 : ℝ) < J) hJt).trans hJLarge
  have hq0 : 0 < q := by dsimp [q]; positivity
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have htn' : 2 ^ (t - 1) ≤ n := htn.trans (Nat.sub_le _ _)
  let bad (ω : TournamentBits n) : Prop := ∃ j ∈ Finset.Icc 2 J,
    (2 : ℝ) ^ (j + 1) * (j : ℝ) * L < (injectiveSpernerMax (tournamentOfBits n ω) j : ℝ)
  have hBad : randomTournamentProb n bad ≤ (J : ℝ) / (n : ℝ) ^ 2 :=
    short_injective_bad_union hn hJu huL hlog hsmall
  apply thm5_all_lengths_of_cutoff hn hK hz err (p := p)
  · intro k hk hkK
    by_cases hk2 : k < 2
    · have : k = 1 := by omega
      subst k
      simpa [err] using (zero_oneLength_rate hn z hz).le
    · by_cases hkJ : k < J
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        have hGoodRatio (ω : TournamentBits n) (hω : ¬ bad ω) :
            (spernerMaxCode (tournamentOfBits n ω) r : ℝ) /
              (spernerMaxCode (tournamentOfBits n ω) (r + 1) : ℝ) ≤ q := by
          let D := tournamentOfBits n ω
          have hD := isTournament_tournamentOfBits n ω
          obtain ⟨S, hScard, hS⟩ := tournament_transitive_subtournament D hD t (by omega) (by simpa using htn')
          have hSlice : (t : ℝ) ^ (r + 1 - 1) / ((r + 1 : ℕ) : ℝ) ≤ spernerMaxCode D (r + 1) := by
            have h := deterministic_slice_lower_bound D hD (by omega) S hScard hS (r + 1)
            have hcoef : (r + 1) * (t - 1) + 1 ≤ (r + 1) * t := by
              have heq : (r + 1) * t = (r + 1) * (t - 1) + (r + 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ t by omega), Nat.mul_add, Nat.mul_one]
              omega
            have h' := h.trans (Nat.mul_le_mul_right (spernerMaxCode D (r + 1)) hcoef)
            rw [div_le_iff₀ (by positivity)]
            have hR : (t : ℝ) ^ (r + 1) ≤ ((r + 1 : ℕ) : ℝ) * (t : ℝ) * (spernerMaxCode D (r + 1) : ℝ) := by
              exact_mod_cast h'
            rw [pow_succ] at hR
            apply le_of_mul_le_mul_right _ htR
            simpa only [Nat.add_sub_cancel, mul_assoc, mul_left_comm, mul_comm] using hR
          have hrJ : ((r + 1 : ℕ) : ℝ) ≤ J := by exact_mod_cast hkJ.le
          refine rate_ratio_from_short_injective_bound hD (by omega) hL hLt
            ((pow_le_pow_left₀ (Nat.cast_nonneg _) hrJ 2).trans hJratio) (hrJ.trans hJpow) hSlice ?_
          intro j hj hjr
          have hjJ : j ≤ J := by omega
          have h := not_lt.mp (fun hlt => hω ⟨j, Finset.mem_Icc.mpr ⟨hj, hjJ⟩, hlt⟩)
          calc
            _ ≤ (j : ℝ) * ((2 : ℝ) ^ (j + 1) * (j : ℝ) * L) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
            _ = _ := by ring
        refine (smallLength_tournamentRate_tail hES hn r hq0 hq hz bad hGoodRatio).trans ?_
        simp only [err, hk2, hkJ, ite_false, ite_true]
        exact div_le_div_of_nonneg_right (add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left hBad (by positivity))) (sq_nonneg _)
      · have hkS := (Nat.lt_ceil.mp hkK).le
        simpa only [err, hk2, hkJ, ite_false] using
          intermediate_logRate_tail hBLM hn htn ht htLarge (by omega) hJlog (by omega) hkS hJLarge hz hz1 hzJ
  · intro k hkK
    exact (fixedLength_logRate_tail hBLM hn htn (by omega) ht htLarge hs
      ((Nat.le_ceil _).trans (by exact_mod_cast hkK)) le_rfl hsLarge hz hz1).trans hp
  · intro l hl
    exact (logEnvelope_tournament_tail hBLM hn (by omega) htn' (some l)
      (fun j hj => by cases hj; omega) hs le_rfl hsLarge hz hz1).trans hp
  · exact (logEnvelope_tournament_tail hBLM hn (by omega) htn' none
      (fun _ hj => by cases hj) hs le_rfl hsLarge hz hz1).trans hp
  · simp [err]
  · exact (add_le_add (rate_errors_sum_le hJ hJK he0)
      (mul_le_mul_of_nonneg_right (rate_grid_size_le hL hzL) hp0)).trans hε

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
