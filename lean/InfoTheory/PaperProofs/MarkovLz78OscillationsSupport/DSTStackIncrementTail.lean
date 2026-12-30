import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackIncrements
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTMatchTail
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTLogCutoff
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTDePoissonEnvelope

/-! Geometric insertion-depth tails yield the logarithmic increment bound
for the actual finite Markov stack means. -/

noncomputable section

open Finset
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem dstStackFold_sup_le {s : ℕ} (D : Finset (List (Fin s))) (xs : List (ℕ → Fin s)) :
    (dstStackFold D xs).sup List.length ≤ D.sup List.length + xs.length := by
  induction xs generalizing D with
  | nil => simp [dstStackFold]
  | cons x xs ih =>
    change (dstStackFold (dstInsert D x) xs).sup List.length ≤ D.sup List.length + (xs.length + 1)
    have h := ih (dstInsert D x)
    have hStep := dstInsert_sup_le_succ D x
    omega

theorem dstLastDepth_le {s : ℕ} (xs : List (ℕ → Fin s)) (y : ℕ → Fin s) :
    dstInsertDepth (dstStackFold ∅ xs) y ≤ xs.length + 1 := by
  have h := dstInsertDepth_le_dictionary_sup (dstStackFold ∅ xs) y
  have hSup := dstStackFold_sup_le (∅ : Finset (List (Fin s))) xs
  simp only [Finset.sup_empty, bot_eq_zero, zero_add] at hSup
  omega

private theorem weightedListMean_mul {α : Type*} [Fintype α] (P : α → ℝ)
    (m : ℕ) (F : List α → ℝ) (c : ℝ) :
    weightedListMean P m (fun xs => c * F xs) = c * weightedListMean P m F := by
  induction m generalizing F with
  | zero => rfl
  | succ n ih => simp only [weightedListMean, ih, Finset.mul_sum, mul_left_comm c]

private theorem weightedListMean_sum_indicators {α : Type*} [Fintype α] (P : α → ℝ)
    (hMass : ∑ a, P a = 1) (A : α → Prop) [DecidablePred A] (n : ℕ) :
    weightedListMean P n (fun xs => (xs.map fun x => if A x then (1 : ℝ) else 0).sum) =
      (n : ℝ) * ∑ a, if A a then P a else 0 := by
  induction n with
  | zero => simp [weightedListMean]
  | succ n ih =>
    simp only [weightedListMean, List.map_cons, List.sum_cons]
    simp_rw [weightedListMean_add, weightedListMean_const P hMass, ih, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, hMass, one_mul]
    simp only [mul_ite, mul_one, mul_zero, Nat.cast_add, Nat.cast_one]
    ring

private theorem one_le_sum_indicators {α : Type*} (A : α → Prop) [DecidablePred A]
    (xs : List α) (hExists : ∃ x ∈ xs, A x) :
    (1 : ℝ) ≤ (xs.map fun x => if A x then (1 : ℝ) else 0).sum := by
  induction xs with
  | nil => simp at hExists
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases h : A x
    · rw [if_pos h, le_add_iff_nonneg_right]
      exact List.sum_nonneg fun r hr => by
        rcases List.mem_map.mp hr with ⟨y, _, rfl⟩
        split_ifs <;> norm_num
    · rcases hExists with ⟨y, hy, hAy⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (h hAy).elim
      · simpa only [if_neg h, zero_add] using ih ⟨y, hy, hAy⟩

private theorem padStackWord_suffix_match_mass {s n r : ℕ} (M : PosMarkov s) (i : Fin s)
    (h : r ≤ n) (y : ℕ → Fin s) :
    (∑ w, if (fun k : Fin r => padStackWord i w (k.val + 1)) = (fun k => y (k.val + 1))
      then (markovWordPMF M n i w).toReal else 0) ≤ M.pMax ^ r := by
  classical
  let proj (w : Fin (n + 1) → Fin s) (k : Fin r) := w ((Fin.castLE h k).succ)
  have hProj (w : Fin (n + 1) → Fin s) :
      (fun k : Fin r => padStackWord i w (k.val + 1)) = proj w := by
    funext k
    have hk : k.val + 1 < n + 1 := Nat.succ_lt_succ (k.isLt.trans_le h)
    rw [padStackWord, dif_pos hk]
    exact congrArg w (Fin.ext rfl)
  have hMap : (markovWordPMF M n i).map proj = markovSuffixPMF M r i := by
    rw [markovWordPMF, PMF.map_comp]
    change (markovSuffixPMF M n i).map (fun w k => w (Fin.castLE h k)) = _
    exact markovSuffixPMF_prefix M i h
  simp_rw [hProj]
  rw [← Finset.sum_filter]
  rw [← pmf_map_apply_real_eq_fiber (markovWordPMF M n i) proj
    (fun k : Fin r => y (k.val + 1)), hMap]
  exact markovSuffixPMF_real_le_pMax_pow M i _

/-- The probability of a depth greater than the given cutoff is bounded
uniformly in the final word, by a sum over the earlier independent words. -/
theorem dstLastDepth_tail {s n r : ℕ} (M : PosMarkov s) (i : Fin s) (hr : 1 ≤ r)
    (hrn : r ≤ n + 1) (m : ℕ) (y : ℕ → Fin s) :
    weightedListMean (fun w => (markovWordPMF M n i w).toReal) m (fun xs =>
      if r < dstInsertDepth (dstStackFold ∅ (xs.map (padStackWord i))) y then (1 : ℝ) else 0) ≤
      (m : ℝ) * M.pMax ^ (r - 1) := by
  classical
  let P (w : Fin (n + 1) → Fin s) := (markovWordPMF M n i w).toReal
  let A (w : Fin (n + 1) → Fin s) : Prop :=
    (fun k : Fin (r - 1) => padStackWord i w (k.val + 1)) = (fun k => y (k.val + 1))
  have hMass : ∑ w, P w = 1 := by
    have hEnn : (∑ w, markovWordPMF M n i w) = 1 := by
      simpa only [tsum_fintype] using (markovWordPMF M n i).tsum_coe
    dsimp only [P]
    rw [← ENNReal.toReal_sum (fun w _ => (markovWordPMF M n i).apply_ne_top w),
      hEnn, ENNReal.toReal_one]
  calc
    _ ≤ weightedListMean P m (fun xs => (xs.map fun w => if A w then (1 : ℝ) else 0).sum) := by
      apply weightedListMean_mono P (fun _ => ENNReal.toReal_nonneg)
      intro xs
      split_ifs with hx
      · obtain ⟨z, hz, hMatch⟩ := dstInsertion_long_matches_earlier _ _ hr hx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        refine one_le_sum_indicators A xs ⟨w, hw, ?_⟩
        funext k
        have hk : k.val + 1 < r := by have := k.isLt; omega
        exact congrFun (List.ofFn_injective hMatch).symm ⟨k.val + 1, hk⟩
      · exact List.sum_nonneg fun a ha => by
          obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
          split_ifs <;> norm_num
    _ = _ := weightedListMean_sum_indicators P hMass A m
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (padStackWord_suffix_match_mass M i (show r - 1 ≤ n by omega) y) (by positivity)

/-- The true depth-score increment is bounded by the cutoff plus the
maximum possible depth times the geometric tail. -/
theorem stackWindowMean_depth_increment_le {s : ℕ} (M : PosMarkov s) (i : Fin s) (n R : ℕ)
    (hR : 1 ≤ R) :
    stackWindowMean M i i (n + 1) (n + 1) (fun d _ => (d : ℝ)) -
      stackWindowMean M i i n n (fun d _ => (d : ℝ)) ≤
      (R : ℝ) + (n + 1 : ℝ) * ((n : ℝ) * M.pMax ^ (R - 1)) := by
  classical
  let P (w : Fin (n + 2) → Fin s) := (markovWordPMF M (n + 1) i w).toReal
  let D (y : Fin (n + 2) → Fin s) (xs : List (Fin (n + 2) → Fin s)) :=
    dstInsertDepth (dstStackFold ∅ (xs.map (padStackWord i))) (padStackWord i y)
  let T (y : Fin (n + 2) → Fin s) (xs : List (Fin (n + 2) → Fin s)) : ℝ :=
    if R < D y xs then 1 else 0
  have hMass : ∑ w, P w = 1 := by
    have hEnn : (∑ w, markovWordPMF M (n + 1) i w) = 1 := by
      simpa only [tsum_fintype] using (markovWordPMF M (n + 1) i).tsum_coe
    dsimp only [P]
    rw [← ENNReal.toReal_sum (fun w _ => (markovWordPMF M (n + 1) i).apply_ne_top w),
      hEnn, ENNReal.toReal_one]
  have hTail (y : Fin (n + 2) → Fin s) :
      weightedListMean P n (T y) ≤ (n : ℝ) * M.pMax ^ (R - 1) := by
    by_cases h : R ≤ n + 2
    · exact dstLastDepth_tail M i hR h n (padStackWord i y)
    · have hZero : weightedListMean P n (T y) = weightedListMean P n (fun _ => 0) := by
        apply weightedListMean_congr_length
        intro xs hLen
        have hd : D y xs ≤ n + 1 := by
          simpa only [D, List.length_map, hLen] using
            dstLastDepth_le (xs.map (padStackWord i)) (padStackWord i y)
        exact if_neg (by omega)
      rw [hZero, weightedListMean_const P hMass]
      exact mul_nonneg (Nat.cast_nonneg n) (pow_nonneg M.pMax_pos.le _)
  rw [stackWindowMean_increment]
  change weightedListMean P n (fun xs => ∑ y, P y * (D y xs : ℝ)) ≤ _
  rw [weightedListMean_sum]
  simp_rw [weightedListMean_mul]
  have hTotal : (∑ y, P y * ((R : ℝ) + (n + 1 : ℝ) * ((n : ℝ) * M.pMax ^ (R - 1)))) =
      (R : ℝ) + (n + 1 : ℝ) * ((n : ℝ) * M.pMax ^ (R - 1)) := by
    rw [← Finset.sum_mul, hMass, one_mul]
  rw [← hTotal]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hCompare : weightedListMean P n (fun xs => (D y xs : ℝ)) ≤
      weightedListMean P n (fun xs => (R : ℝ) + (n + 1 : ℝ) * T y xs) := by
    let G (xs : List (Fin (n + 2) → Fin s)) : ℝ :=
      if xs.length = n then (D y xs : ℝ) else 0
    have hEq : weightedListMean P n (fun xs => (D y xs : ℝ)) = weightedListMean P n G := by
      exact weightedListMean_congr_length _ _ fun xs hLen => by simp [G, hLen]
    rw [hEq]
    apply weightedListMean_mono P (fun _ => ENNReal.toReal_nonneg)
    intro xs
    by_cases hLen : xs.length = n
    · simp only [G, if_pos hLen, T]
      split_ifs with h
      · have hd : D y xs ≤ n + 1 := by
          simpa only [D, List.length_map, hLen] using
            dstLastDepth_le (xs.map (padStackWord i)) (padStackWord i y)
        have hd' : (D y xs : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hd
        nlinarith [Nat.cast_nonneg (α := ℝ) R]
      · have hD : (D y xs : ℝ) ≤ (R : ℝ) := by exact_mod_cast (Nat.le_of_not_gt h)
        simpa using hD
    · simp only [G, if_neg hLen, T]
      split_ifs <;> positivity
  refine hCompare.trans ?_
  rw [weightedListMean_add, weightedListMean_const P hMass, weightedListMean_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hTail y)
    (add_nonneg (Nat.cast_nonneg n) (zero_le_one : (0 : ℝ) ≤ 1))) _

private theorem stackIncrement_nonneg {s : ℕ} (M : PosMarkov s) (i : Fin s) (n : ℕ)
    (score : ℕ → Fin s → ℝ) (hScore : ∀ d j, 0 ≤ score d j) :
    0 ≤ stackWindowMean M i i (n + 1) (n + 1) score - stackWindowMean M i i n n score := by
  rw [stackWindowMean_increment]
  dsimp only [lastStackScore]
  have hEnn : (∑ w, markovWordPMF M (n + 1) i w) = 1 := by
    simpa only [tsum_fintype] using (markovWordPMF M (n + 1) i).tsum_coe
  have h := weightedListMean_const (fun w => (markovWordPMF M (n + 1) i w).toReal)
    (by
      rw [← ENNReal.toReal_sum (fun w _ => (markovWordPMF M (n + 1) i).apply_ne_top w),
        hEnn, ENNReal.toReal_one]) n 0
  rw [← h]
  exact weightedListMean_mono _ (fun _ => ENNReal.toReal_nonneg) n fun xs =>
    Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (hScore _ _)

/-- By revealing an additional node, terminal-mark counts change by a
nonnegative amount at most one in expectation. -/
theorem stackWindowMean_mark_increment {s : ℕ} (M : PosMarkov s) (i j : Fin s) (n : ℕ) :
    |stackWindowMean M i i (n + 1) (n + 1) (fun _ l => if l = j then 1 else 0) -
      stackWindowMean M i i n n (fun _ l => if l = j then 1 else 0)| ≤ 1 := by
  classical
  let score (_ : ℕ) (l : Fin s) : ℝ := if l = j then 1 else 0
  have hPos : ∀ d l, 0 ≤ score d l := by intro d l; unfold score; split_ifs <;> norm_num
  change |stackWindowMean M i i (n + 1) (n + 1) score - stackWindowMean M i i n n score| ≤ 1
  rw [abs_of_nonneg (stackIncrement_nonneg M i n score hPos), stackWindowMean_increment]
  let P (w : Fin (n + 2) → Fin s) := (markovWordPMF M (n + 1) i w).toReal
  have hMass : ∑ w, P w = 1 := by
    have hEnn : (∑ w, markovWordPMF M (n + 1) i w) = 1 := by
      simpa only [tsum_fintype] using (markovWordPMF M (n + 1) i).tsum_coe
    dsimp only [P]
    rw [← ENNReal.toReal_sum (fun w _ => (markovWordPMF M (n + 1) i).apply_ne_top w),
      hEnn, ENNReal.toReal_one]
  change weightedListMean P n _ ≤ 1
  trans weightedListMean P n (fun _ => 1)
  · apply weightedListMean_mono P (fun _ => ENNReal.toReal_nonneg)
    intro xs
    calc
      _ ≤ ∑ y, P y := Finset.sum_le_sum fun y _ => by
        have hLast : lastStackScore score (xs.map (padStackWord i)) (padStackWord i y) ≤ 1 := by
          dsimp only [lastStackScore, score]
          split_ifs <;> norm_num
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg hLast
      _ = 1 := hMass
  · exact (weightedListMean_const P hMass n 1).le

/-- The actual expected insertion depth has logarithmic increments. -/
theorem stackWindowMean_depth_log_increments {s : ℕ} (M : PosMarkov s) (i : Fin s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ n : ℕ,
      |stackWindowMean M i i (n + 1) (n + 1) (fun d _ => (d : ℝ)) -
        stackWindowMean M i i n n (fun d _ => (d : ℝ))| ≤ L * Real.log ((n : ℝ) + 2) := by
  have hLogP : Real.log M.pMax < 0 := Real.log_neg M.pMax_pos M.pMax_lt_one
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a : ℝ := 2 / (-Real.log M.pMax)
  have ha : 0 ≤ a := div_nonneg (by norm_num) (neg_nonneg.mpr hLogP.le)
  refine ⟨a + 3 / Real.log 2, by positivity, fun n => ?_⟩
  let R := dstLogCutoff M.pMax 2 n
  let z : ℝ := (n : ℝ) + 2
  have hz : 0 < z := by dsimp [z]; positivity
  have hBase : Real.log 2 ≤ Real.log z :=
    Real.log_le_log (by norm_num) (by dsimp [z]; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hPos : 0 ≤ Real.log z := hLogTwo.le.trans hBase
  have hR : (R : ℝ) ≤ 2 + a * Real.log z := by
    simp only [R, dstLogCutoff, Nat.cast_add, Nat.cast_one, a, z]
    have h := Nat.ceil_lt_add_one (mul_nonneg ha hPos)
    dsimp only [a, z] at h
    linarith only [h]
  have hTail : ((n : ℝ) + 1) * ((n : ℝ) * M.pMax ^ (R - 1)) ≤ 1 := by
    have hCut := dstLogCutoff_match_bound M.pMax_pos M.pMax_lt_one 2 n
    change M.pMax ^ (R - 1) ≤ z ^ (-2 : ℝ) at hCut
    rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg hz.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hCut
    calc
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) * (z ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCut (by positivity)) (by positivity)
      _ ≤ 1 := by
        rw [← mul_assoc, ← div_eq_mul_inv, div_le_one (by positivity)]
        dsimp [z]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [abs_of_nonneg (stackIncrement_nonneg M i n (fun d _ => (d : ℝ)) (by intros; positivity))]
  have hBound := stackWindowMean_depth_increment_le M i n R (dstLogCutoff_pos _ _ _)
  have hConst : (3 : ℝ) ≤ (3 / Real.log 2) * Real.log z := by
    calc
      _ = (3 / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hBase (by positivity)
  calc
    _ ≤ (R : ℝ) + 1 := hBound.trans (add_le_add_right hTail _)
    _ ≤ (a + 3 / Real.log 2) * Real.log z := by linarith

/-- Comparing arbitrary fixed counts incurs a logarithmic modulus for
total expected insertion depths. -/
theorem stackWindowMean_depth_count_modulus {s : ℕ} (M : PosMarkov s) (i : Fin s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ m n : ℕ,
      |stackWindowMean M i i n n (fun d _ => (d : ℝ)) -
        stackWindowMean M i i m m (fun d _ => (d : ℝ))| ≤
          L * |(n : ℝ) - (m : ℝ)| * Real.log ((m : ℝ) + (n : ℝ) + 2) := by
  obtain ⟨L, hL, hStep⟩ := stackWindowMean_depth_log_increments M i
  exact ⟨L, hL, abs_difference_of_log_increments _ hL hStep⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
