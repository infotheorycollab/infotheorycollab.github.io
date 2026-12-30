import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LengthTwoAndFullAlphabet
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Overlapping
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Full-alphabet lower bound at the printed threshold of Theorem 3(2). -/

noncomputable section

open scoped Classical
open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- At the threshold, the overlapping-array bound already gives an exponentially
small probability of a full-alphabet code without normalizing the first column. -/
private theorem fullAlphabet_prob_bound {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hkL : (k : ℝ) ≤ log2 (n : ℝ))
    (hchoose : (n : ℝ) / 2 ≤ (n : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ))
    (hlambda : 32 * log2 (n : ℝ) ^ 3 / (n : ℝ) ≤ lambdaK k) :
    randomTournamentProb n (fun ori => n ≤ injectiveSpernerMax (tournamentOfBits n ori) k) ≤
      Real.exp (-(n : ℝ)) := by
  let L := log2 (n : ℝ)
  have hl2 := Real.log_pos one_lt_two
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hLog : Real.log (n : ℝ) = L * Real.log 2 := by
    dsimp [L, log2]
    rw [div_mul_cancel₀ _ hl2.ne']
  have hL1 : 1 ≤ L := (le_div_iff₀ hl2).mpr (by simpa using Real.log_le_log (by norm_num) hnR)
  have hLsq : L ≤ L ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ L by linarith) (sub_nonneg.mpr hL1)]
  have hLog2le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hLogL : Real.log (n : ℝ) ≤ L := by
    rw [hLog]
    exact mul_le_of_le_one_right (by linarith) hLog2le
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hkLog : Real.log ((k * n : ℕ) : ℝ) ≤ 2 * L := by
    rw [Nat.cast_mul, Real.log_mul hk0.ne' hn0.ne']
    have h := Real.log_le_log hk0 hknR
    linarith
  have hpos : Real.log (n : ℝ) + (k : ℝ) * Real.log ((k * n : ℕ) : ℝ) ≤ 3 * L ^ 2 := by
    have h := (mul_le_mul_of_nonneg_left hkLog hk0.le).trans
      (mul_le_mul_of_nonneg_right hkL (by linarith : 0 ≤ 2 * L))
    linarith
  have hneg : 8 * L ^ 2 ≤
      lambdaK k / (2 * (k : ℝ)) * ((n : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ)) := by
    have hLambda : 0 ≤ lambdaK k := (zpow_nonneg (by norm_num) _).trans (lambdaK_bounds hk).1
    have hA := mul_le_mul_of_nonneg_left hchoose
      (div_nonneg hLambda (show 0 ≤ 2 * (k : ℝ) by positivity))
    have hC := mul_le_mul_of_nonneg_right hkL (show 0 ≤ 8 * L ^ 2 by positivity)
    have hK : 8 * L ^ 2 ≤ lambdaK k * (n : ℝ) / (4 * (k : ℝ)) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * (k : ℝ))).mpr
      have hLambdaN : 32 * L ^ 3 ≤ lambdaK k * (n : ℝ) := (div_le_iff₀ hn0).mp hlambda
      nlinarith only [hC, hLambdaN]
    refine hK.trans ?_
    calc
      lambdaK k * (n : ℝ) / (4 * (k : ℝ)) = lambdaK k / (2 * (k : ℝ)) * ((n : ℝ) / 2) := by ring
      _ ≤ _ := hA
  have hI : Finset.Icc n (min n (k * n)) = {n} := by
    rw [min_eq_left (by nlinarith : n ≤ k * n), Finset.Icc_self]
  have hsum := injectiveSpernerMax_upper_prob_le (n := n) (m := n)
    (by omega) hk (by omega)
  rw [hI, Finset.sum_singleton] at hsum
  refine hsum.trans (Real.exp_le_exp.mpr ?_)
  have hinner : Real.log (n : ℝ) + (k : ℝ) * Real.log ((k * n : ℕ) : ℝ) -
      lambdaK k / (2 * (k : ℝ)) * ((n : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ)) ≤ -1 := by
    have hsq : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    linarith
  simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left hinner hn0.le

/-- A shorter full-alphabet code can be extended to length `k`
by adding permutation columns. -/
private theorem fullAlphabetLength_gt_of_max_lt {n k : ℕ} (T : DiGraph (Fin n)) (hn : 1 ≤ n)
    (hk : injectiveSpernerMax T k < n) :
    (k : ℕ∞) < fullAlphabetLength T := by
  have h := show ((k + 1 : ℕ) : ℕ∞) ≤ fullAlphabetLength T by
    apply le_sInf
    rintro _ ⟨m, hm, rfl, hmax⟩
    by_contra hbad
    have hmk : m ≤ k := by
      have : ¬ k + 1 ≤ m := by exact_mod_cast hbad
      omega
    obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset (Finset (Fin m → Fin n))) Finset.univ_nonempty
      (fun C => if IsInjectiveSpernerCode T m C then C.card else 0)
    have hC' : (if IsInjectiveSpernerCode T m C then C.card else 0) = n := hC.symm.trans
      (by simpa only [injectiveSpernerMax, Fintype.card_fin] using hmax)
    have hi : IsInjectiveSpernerCode T m C := by
      by_contra h
      simp only [h, ite_false] at hC'
      omega
    have hc : C.card = n := by simpa only [hi, ite_true] using hC'
    obtain ⟨π, hπ⟩ := (fullAlphabet_iff_permCover T).mp ⟨C, hi, hc⟩
    let πk : Fin k → Equiv.Perm (Fin n) :=
      fun i => if hi : i.val < m then π ⟨i.val, hi⟩ else Equiv.refl _
    have hkπ : PermCoversDemand T (completeBidirected n) k πk := by
      intro u v huv
      obtain ⟨i, hi⟩ := hπ u v huv
      refine ⟨⟨i.val, i.isLt.trans_le hmk⟩, ?_⟩
      simpa only [πk, i.isLt, dite_true, Fin.eta] using hi
    obtain ⟨Ck, hCk, hCard⟩ := (fullAlphabet_iff_permCover T).mpr ⟨πk, hkπ⟩
    have hle := Finset.le_sup (f := fun C : Finset (Fin k → Fin n) =>
      if IsInjectiveSpernerCode T k C then C.card else 0) (Finset.mem_univ Ck)
    have hnle : n ≤ injectiveSpernerMax T k := by
      simpa only [injectiveSpernerMax, hCk, ite_true, hCard] using hle
    exact (not_lt_of_ge hnle) hk
  exact (show (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) by exact_mod_cast Nat.lt_succ_self k).trans_le h

/-- The lower threshold of Theorem 3(2). For this eventually nonnegative
threshold, being strictly above its floor is the same as being strictly above it
for an extended natural-valued length. -/
theorem thm3_part2_random_lower :
    ∀ᶠ n : ℕ in atTop,
      let L := log2 (n : ℝ)
      let k := ⌊L - 3 * log2 L - 4⌋₊
      1 - Real.exp (-(n : ℝ)) ≤ randomTournamentProb n
        (fun ori => (k : ℕ∞) < fullAlphabetLength (tournamentOfBits n ori)) := by
  let L := fun n : ℕ => log2 (n : ℝ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : Tendsto L atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hlog2
  have hlogdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (1 : ℝ) zero_lt_one).tendsto_div_nhds_zero
  have hsmall1 : Tendsto (fun n : ℕ => log2 (L n) / L n) atTop (nhds 0) := by
    have h := ((hlogdiv.comp hL).div_const (Real.log 2))
    simpa only [zero_div, log2, div_right_comm, Function.comp_def] using h
  have hsmall3 : Tendsto (fun n : ℕ => L n ^ 3 / (n : ℝ)) atTop (nhds 0) := by
    have h : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 3 / (n : ℝ)) atTop (nhds 0) := by
      have ht := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) zero_lt_one).tendsto_div_nhds_zero
      simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one, Function.comp_def]
        using ht.comp tendsto_natCast_atTop_atTop
    simpa only [L, log2, div_pow, zero_div, div_right_comm] using h.div_const (Real.log 2 ^ 3)
  filter_upwards [hL.eventually_ge_atTop 12,
    hsmall1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 6),
    hsmall3.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_ge_atTop 4] with n hL12 hratio hratio3 hn
  let y := L n - 3 * log2 (L n) - 4
  let k := ⌊y⌋₊
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hL0 : 0 < L n := by linarith
  have hlogL0 : 0 ≤ log2 (L n) :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  have hy2 : 2 ≤ y := by
    dsimp [y]
    have h := (div_lt_iff₀ hL0).mp hratio
    linarith
  have hk : 2 ≤ k := Nat.le_floor (by simpa using hy2)
  have hky : (k : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hkL : (k : ℝ) ≤ L n := hky.trans (by dsimp [y]; linarith)
  have hL3 : L n ^ 3 ≤ (n : ℝ) / 4 := by
    have hs := (div_lt_iff₀ hn0).mp hratio3
    linarith
  have hL_le_cube : L n ≤ L n ^ 3 := by
    have hsq : 1 ≤ L n ^ 2 := one_le_pow₀ (by linarith)
    calc
      L n = 1 * L n := (one_mul _).symm
      _ ≤ L n ^ 2 * L n := mul_le_mul_of_nonneg_right hsq hL0.le
      _ = L n ^ 3 := by ring
  have hkn : k ≤ n := by
    have h : (k : ℝ) ≤ n := hkL.trans (hL_le_cube.trans (by linarith only [hL3, hnR]))
    exact_mod_cast h
  have hchoose : (n : ℝ) / 2 ≤ (n : ℝ) - 1 - (k : ℝ) * (k.choose 2 : ℝ) := by
    have hc : ((k.choose 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow k 2
    have hkc : (k : ℝ) * (k.choose 2 : ℝ) ≤ L n ^ 3 := by
      calc
        _ ≤ (k : ℝ) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
        _ = (k : ℝ) ^ 3 := by ring
        _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hkL _
    linarith
  have hlambda : 32 * L n ^ 3 / (n : ℝ) ≤ lambdaK k := by
    have hp := (lambdaK_bounds hk).1
    rw [← Real.rpow_intCast] at hp
    push_cast at hp
    have he : (2 : ℝ) ^ (5 + 3 * log2 (L n) - L n) =
        32 * L n ^ 3 / (n : ℝ) := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_add (by norm_num), mul_comm (3 : ℝ),
        Real.rpow_mul (by norm_num), show log2 (L n) = Real.logb 2 (L n) by rfl,
        Real.rpow_logb (by norm_num) (by norm_num) hL0,
        show L n = Real.logb 2 (n : ℝ) by rfl,
        Real.rpow_logb (by norm_num) (by norm_num) hn0]
      have h5 : (2 : ℝ) ^ (5 : ℝ) = 32 := by
        calc
          _ = (2 : ℝ) ^ ((5 : ℕ) : ℝ) := by norm_num
          _ = _ := by rw [Real.rpow_natCast]; norm_num
      rw [h5, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← he]
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by dsimp [y] at hky; linarith)).trans hp
  have hbad := fullAlphabet_prob_bound (by omega) hk hkn hkL hchoose hlambda
  let Good := fun ori : TournamentBits n => (k : ℕ∞) < fullAlphabetLength (tournamentOfBits n ori)
  have hsub : randomTournamentProb n (fun ori => ¬ Good ori) ≤ Real.exp (-(n : ℝ)) := by
    refine le_trans ?_ hbad
    have hContain (ω : TournamentBits n) (hω : ¬ Good ω) :
        n ≤ injectiveSpernerMax (tournamentOfBits n ω) k := by
      by_contra h
      exact hω (fullAlphabetLength_gt_of_max_lt _ (by omega) (lt_of_not_ge h))
    simpa only [Finset.sum_singleton] using probability_le_sum_of_cover ({()} : Finset Unit)
      (fun ω => ¬ Good ω) (fun _ ω => n ≤ injectiveSpernerMax (tournamentOfBits n ω) k)
      (fun ω h => ⟨(), Finset.mem_singleton_self _, hContain ω h⟩)
  have hcards := @Finset.card_filter_add_card_filter_not (TournamentBits n) Finset.univ Good
    (fun ω => Classical.propDecidable (Good ω)) (fun ω => Classical.propDecidable (¬ Good ω))
  have hsum : randomTournamentProb n Good + randomTournamentProb n (fun ori => ¬ Good ori) = 1 := by
    unfold randomTournamentProb
    rw [← add_div, ← Nat.cast_add, hcards, Finset.card_univ, div_self]
    positivity
  change 1 - Real.exp (-(n : ℝ)) ≤ randomTournamentProb n Good
  linarith

/-- The same lower bound at the printed real threshold, with the extended
length read as infinity when there is no full-alphabet code. -/
theorem thm3_part2_random_lower_real :
    ∀ᶠ n : ℕ in atTop,
      let L := log2 (n : ℝ)
      1 - Real.exp (-(n : ℝ)) ≤ randomTournamentProb n
        (fun ori => ∀ length : ℕ,
          fullAlphabetLength (tournamentOfBits n ori) = (length : ℕ∞) →
          L - 3 * log2 L - 4 < (length : ℝ)) := by
  filter_upwards [thm3_part2_random_lower] with n hn
  let L := log2 (n : ℝ)
  let x := L - 3 * log2 L - 4
  let P (ori : TournamentBits n) :=
    ((⌊x⌋₊ : ℕ) : ℕ∞) < fullAlphabetLength (tournamentOfBits n ori)
  let Q (ori : TournamentBits n) := ∀ length : ℕ,
    fullAlphabetLength (tournamentOfBits n ori) = (length : ℕ∞) → x < (length : ℝ)
  have hPQ (ori : TournamentBits n) (h : P ori) : Q ori := by
    intro length he
    have hlt : ((⌊x⌋₊ : ℕ) : ℕ∞) < (length : ℕ∞) := he ▸ h
    have hle : ⌊x⌋₊ + 1 ≤ length := Nat.succ_le_of_lt (by exact_mod_cast hlt)
    exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hle)
  exact hn.trans (by
    simpa only [Finset.sum_singleton] using probability_le_sum_of_cover ({()} : Finset Unit)
      P (fun _ => Q) (fun ori h => ⟨(), Finset.mem_singleton_self _, hPQ ori h⟩))

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
