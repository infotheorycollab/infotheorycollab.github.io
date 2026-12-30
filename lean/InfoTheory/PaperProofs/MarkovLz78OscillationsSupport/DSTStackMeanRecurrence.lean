import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackRootRecurrence
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackWindowMeans

/-! The independent finite stacks satisfy the digital search-tree count
recurrence at the actual observations, for every additive node score. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem padStackWord_tail {s n : ℕ} (pad : Fin s) (w : Fin (n + 2) → Fin s) :
    padStackWord pad (Fin.tail w) = fun r => padStackWord pad w (r + 1) := by
  funext r
  by_cases hr : r < n + 1
  · have hr' : r + 1 < n + 2 := by omega
    unfold padStackWord
    rw [dite_eq_left hr, dite_eq_left hr']
    rfl
  · have hr' : ¬ r + 1 < n + 2 := by omega
    simp [padStackWord, hr, hr']

private theorem padStackWord_second {s n : ℕ} (pad : Fin s) (w : Fin (n + 2) → Fin s) :
    padStackWord pad w 1 = w 1 := dite_eq_left (by omega)

private theorem child_map_pad {s n : ℕ} (pad j : Fin s) (xs : List (Fin (n + 2) → Fin s)) :
    dstFullWordsInChild j (xs.map (padStackWord pad)) =
      (xs.filterMap (branchStackWord j)).map (padStackWord pad) := by
  induction xs with
  | nil => rfl
  | cons w xs ih =>
    by_cases h : w 1 = j
    · simp only [dstFullWordsInChild, branchStackWord, List.map_cons, List.filterMap_cons,
        padStackWord_second, h, ite_true]
      rw [padStackWord_tail]
      exact congrArg (List.cons _) ih
    · simpa only [dstFullWordsInChild, branchStackWord, List.map_cons, List.filterMap_cons,
        padStackWord_second, h, ite_false] using ih

private theorem branch_score_mean {s n : ℕ} (M : PosMarkov s) (i j pad : Fin s)
    (score : ℕ → Fin s → ℝ) :
    weightedListMean (fun w => (markovWordPMF M (n + 1) i w).toReal) n
      (fun xs => stackScore score (dstFullWordsInChild j (xs.map (padStackWord pad)))) =
      binomialSampleMean (M.P i j) (fun k => stackWindowMean M j pad n k score) n := by
  simp_rw [child_map_pad]
  refine weightedListMean_filterMap
    (fun w : Fin (n + 2) → Fin s => (markovWordPMF M (n + 1) i w).toReal)
    (fun v : Fin (n + 1) → Fin s => (markovWordPMF M n j v).toReal)
    (branchStackWord j) (M.P i j) ?_ ?_ n (fun ys => stackScore score (ys.map (padStackWord pad)))
  · exact (pmf_map_apply_real_eq_fiber (markovWordPMF M (n + 1) i)
      (branchStackWord j) (none : Option (Fin (n + 1) → Fin s))).symm.trans
        (branchStackWord_none_real M i j)
  · intro v
    rw [← pmf_map_apply_real_eq_fiber, branchStackWord_some, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (M.pos i j).le]

theorem binomialSampleMean_congr_upTo (p : ℝ) (n : ℕ) {F G : ℕ → ℝ}
    (h : ∀ k ≤ n, F k = G k) : binomialSampleMean p F n = binomialSampleMean p G n := by
  induction n generalizing F G with
  | zero => simpa only [binomialSampleMean] using h 0 le_rfl
  | succ n ih =>
    simp only [binomialSampleMean]
    congr 1
    · rw [ih (fun k hk => h k (by omega))]
    · rw [ih (fun k hk => h (k + 1) (by omega))]

private theorem markovWord_score_head {s n : ℕ} (M : PosMarkov s) (i : Fin s)
    (score : Fin s → ℝ) :
    (∑ w, (markovWordPMF M (n + 1) i w).toReal * score (w 1)) =
      ∑ j, M.P i j * score j := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) => Fin s)).sum_comp,
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin s)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, markovWordPMF_cons, markovSuffixPMF_cons,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.pos _ _).le]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ v : Fin n → Fin s, (M.P i j * (markovSuffixPMF M n j v).toReal) * score j) = _
    have hEnn : (∑ v, markovSuffixPMF M n j v) = 1 := by
      simpa only [tsum_fintype] using (markovSuffixPMF M n j).tsum_coe
    have hMass : (∑ v, (markovSuffixPMF M n j v).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun v _ => PMF.apply_ne_top _ v), hEnn, ENNReal.toReal_one]
    calc
      _ = (M.P i j * score j) * ∑ v : Fin n → Fin s, (markovSuffixPMF M n j v).toReal := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      _ = _ := by rw [hMass, mul_one]
  · intro j _ hj
    refine Finset.sum_eq_zero fun w _ => ?_
    have hNe : (Fin.cons j w : Fin (n + 2) → Fin s) 0 ≠ i := by simpa only [Fin.cons_zero] using hj
    simp only [Fin.consEquiv_apply, markovWordPMF_eq_zero_of_head_ne M i hNe, ENNReal.toReal_zero, zero_mul]
  · simp

/-- A nonempty stack contributes its root score and child stack scores,
where each child count is binomial and child depths are shifted by one. -/
theorem stackWindowMean_succ {s : ℕ} (M : PosMarkov s) (i : Fin s) (n : ℕ)
    (score : ℕ → Fin s → ℝ) :
    stackWindowMean M i i (n + 1) (n + 1) score =
      (∑ j, M.P i j * score 1 j) + ∑ j, binomialSampleMean (M.P i j)
        (fun k => stackWindowMean M j j k k (fun d => score (1 + d))) n := by
  let shifted := fun d : ℕ => score (1 + d)
  let P := fun w => (markovWordPMF M (n + 1) i w).toReal
  let p := markovWordPMF M (n + 1) i
  have hMass : ∑ w, P w = 1 := by
    change (∑ w, (p w).toReal) = 1
    have hEnn : (∑ w, p w) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    rw [← ENNReal.toReal_sum (fun w _ => p.apply_ne_top w), hEnn, ENNReal.toReal_one]
  have hBranch (j : Fin s) := branch_score_mean M i j i shifted (n := n)
  have hBranch' (j : Fin s) : binomialSampleMean (M.P i j)
      (fun k => stackWindowMean M j i n k shifted) n = binomialSampleMean (M.P i j)
      (fun k => stackWindowMean M j j k k shifted) n := by
    exact binomialSampleMean_congr_upTo _ n fun k hk => stackWindowMean_reduce M j i hk shifted
  rw [stackWindowMean, weightedListMean]
  change (∑ w, P w * weightedListMean P n (fun xs =>
    stackScore score ((w :: xs).map (padStackWord i)))) = _
  have hStep (w : Fin (n + 2) → Fin s) (hw : P w ≠ 0) :
      weightedListMean P n (fun xs => stackScore score ((w :: xs).map (padStackWord i))) =
        score 1 (w 1) + ∑ j, binomialSampleMean (M.P i j)
          (fun k => stackWindowMean M j j k k shifted) n := by
    have hHead (v : Fin (n + 2) → Fin s) (hv : P v ≠ 0) : padStackWord i v 0 = i := by
      by_contra hbad
      have hvBad : v 0 ≠ i := by simpa [padStackWord] using hbad
      apply hv
      simp [P, markovWordPMF_eq_zero_of_head_ne M i hvBad]
    calc
      _ = weightedListMean P n (fun xs => score 1 (w 1) + ∑ j, stackScore shifted
          (dstFullWordsInChild j (xs.map (padStackWord i)))) := by
        apply weightedListMean_congr_support
        intro xs hSupport
        have hStart : ∀ x ∈ xs.map (padStackWord i), x 0 = padStackWord i w 0 := by
          intro x hx
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
          exact (hHead v (hSupport v hv)).trans (hHead w hw).symm
        have hRec := dst_nonempty_score_recurrence (padStackWord i w) _ hStart score
        simpa only [List.map_cons, stackScore, shifted, padStackWord_second] using hRec
      _ = _ := by
        rw [weightedListMean_add, weightedListMean_const P hMass, weightedListMean_sum]
        exact congrArg (score 1 (w 1) + ·) (Finset.sum_congr rfl fun j _ => (hBranch j).trans (hBranch' j))
  rw [show (∑ w, P w * weightedListMean P n (fun xs =>
      stackScore score ((w :: xs).map (padStackWord i)))) =
      ∑ w, P w * (score 1 (w 1) + ∑ j, binomialSampleMean (M.P i j)
        (fun k => stackWindowMean M j j k k shifted) n) from Finset.sum_congr rfl fun w _ => by
    by_cases hw : P w = 0
    · simp [hw]
    · rw [hStep w hw]]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hMass, one_mul]
  exact congrArg (· + _) (markovWord_score_head M i (score 1) (n := n))

end InfoTheory.PaperProofs.MarkovLz78Oscillations
