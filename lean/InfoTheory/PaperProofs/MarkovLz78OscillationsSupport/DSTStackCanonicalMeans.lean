import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackMeanRecurrence
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPoissonMeans
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CanonicalPoissonDSTData

/-! The canonical Poisson series are the transforms of the actual finite
Markov digital search-tree depth and mark expectations. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

theorem stackWindowMean_depth_eq {s : ℕ} (M : PosMarkov s) (i : Fin s) (m : ℕ) :
    stackWindowMean M i i m m (fun d _ => d) = markovStackMeanDepth M i m := by
  rw [stackWindowMean, weightedListMean_eq_product_sum]
  unfold markovStackMeanDepth markovStackWeight
  refine Finset.sum_congr rfl fun w _ => congrArg (_ * ·) ?_
  simp only [stackScore, observeMarkovTape, List.map_ofFn, Function.comp_def]
  push_cast
  rw [List.map_map]
  rfl

private theorem score_mark_eq_count {s : ℕ} (j : Fin s) (obs : List (ℕ × Fin s)) :
    (obs.map (fun p => if p.2 = j then (1 : ℝ) else 0)).sum =
      ((obs.map Prod.snd).count j : ℝ) := by
  induction obs with
  | nil => simp
  | cons p ps ih =>
    by_cases hp : p.2 = j
    · simp [hp, ih, add_comm]
    · simp [hp, ih]

theorem stackWindowMean_mark_eq {s : ℕ} (M : PosMarkov s) (i j : Fin s) (m : ℕ) :
    stackWindowMean M i i m m (fun _ l => if l = j then 1 else 0) =
      markovStackMeanMark M i j m := by
  rw [stackWindowMean, weightedListMean_eq_product_sum]
  unfold markovStackMeanMark markovStackWeight
  refine Finset.sum_congr rfl fun w _ => congrArg (_ * ·) ?_
  simp only [stackScore, observeMarkovTape, List.map_ofFn, Function.comp_def, score_mark_eq_count]
  rfl

private theorem shifted_depth_score {s : ℕ} (stack : List (ℕ → Fin s)) :
    stackScore (fun d _ => 1 + (d : ℝ)) stack =
      (stack.length : ℝ) + stackScore (fun d _ => (d : ℝ)) stack := by
  unfold stackScore
  let obs := dstStackObservations ∅ stack
  rw [← dstStackObservations_length (∅ : Finset (List (Fin s))) stack]
  change (obs.map (fun p => 1 + (p.1 : ℝ))).sum =
    (obs.length : ℝ) + (obs.map (fun p => (p.1 : ℝ))).sum
  induction obs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private theorem stackWindowMean_shifted_depth {s : ℕ} (M : PosMarkov s) (i : Fin s) (m : ℕ) :
    stackWindowMean M i i m m (fun d _ => ((1 + d : ℕ) : ℝ)) =
      (m : ℝ) + markovStackMeanDepth M i m := by
  rw [← stackWindowMean_depth_eq, stackWindowMean, stackWindowMean]
  let P := fun w => (markovWordPMF M m i w).toReal
  have hMass : (∑ w, P w) = 1 := by
    have hEnn : (∑ w, markovWordPMF M m i w) = 1 := by
      simpa only [tsum_fintype] using (markovWordPMF M m i).tsum_coe
    dsimp only [P]
    rw [← ENNReal.toReal_sum (fun w _ => PMF.apply_ne_top _ w), hEnn, ENNReal.toReal_one]
  rw [← weightedListMean_const P hMass m (m : ℝ), ← weightedListMean_add]
  refine weightedListMean_congr_length _ _ fun xs hLen => ?_
  simp only [Nat.cast_add, Nat.cast_one, shifted_depth_score, List.length_map, hLen]

private theorem binomialSampleMean_const (p c : ℝ) (n : ℕ) :
    binomialSampleMean p (fun _ => c) n = c := by
  induction n with
  | zero => rw [binomialSampleMean]
  | succ n ih => simp only [binomialSampleMean, ih]; ring

private theorem binomialSampleMean_add (p : ℝ) (F G : ℕ → ℝ) (n : ℕ) :
    binomialSampleMean p (fun k => F k + G k) n =
      binomialSampleMean p F n + binomialSampleMean p G n := by
  induction n generalizing F G with
  | zero => simp only [binomialSampleMean]
  | succ n ih => simp only [binomialSampleMean, ih]; ring

private theorem binomialSampleMean_count (p : ℝ) (n : ℕ) :
    binomialSampleMean p (fun k => (k : ℝ)) n = p * (n : ℝ) := by
  induction n with
  | zero => simp [binomialSampleMean]
  | succ n ih =>
    simp only [binomialSampleMean, Nat.cast_add, Nat.cast_one, binomialSampleMean_add,
      binomialSampleMean_const, ih]
    ring

/-- The actual finite total depth obeys the affine binomial recurrence. -/
theorem markovStackMeanDepth_succ {s : ℕ} (M : PosMarkov s) (i : Fin s) (n : ℕ) :
    markovStackMeanDepth M i (n + 1) = 1 + (n : ℝ) +
      ∑ j, binomialSampleMean (M.P i j) (markovStackMeanDepth M j) n := by
  rw [← stackWindowMean_depth_eq, stackWindowMean_succ]
  simp only [Nat.cast_one, mul_one, M.row_sum]
  simp_rw [stackWindowMean_shifted_depth, binomialSampleMean_add, binomialSampleMean_count]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, M.row_sum, one_mul]
  ring

/-- The actual finite mark counts obey the homogeneous child recurrence
with the root edge probability as source. -/
theorem markovStackMeanMark_succ {s : ℕ} (M : PosMarkov s) (i j : Fin s) (n : ℕ) :
    markovStackMeanMark M i j (n + 1) = M.P i j +
      ∑ l, binomialSampleMean (M.P i l) (fun k => markovStackMeanMark M l j k) n := by
  rw [← stackWindowMean_mark_eq, stackWindowMean_succ]
  simp only [stackWindowMean_mark_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- Poissonization of the true finite insertion depths is the canonical
analytic depth function from the manuscript. -/
theorem markovStackMeanDepth_poisson {s : ℕ} (M : PosMarkov s) (i : Fin s) (z : ℝ) :
    Real.exp (-z) * (∑' n : ℕ, markovStackMeanDepth M i n * z ^ n / (n.factorial : ℝ)) =
      canonicalPoissonDepth M i z := by
  unfold canonicalPoissonDepth
  apply poissonMean_eq_canonical_of_countRecurrence M (fun _ => 1) (fun _ => 1) (C := 1) (by positivity)
  · simp
  · simp
  · exact markovStackMeanDepth_zero M
  · intro j n
    simpa only [one_mul] using markovStackMeanDepth_succ M j n

/-- Poissonization of the true terminal mark counts is the canonical
analytic mark function from the manuscript. -/
theorem markovStackMeanMark_poisson {s : ℕ} (M : PosMarkov s) (i j : Fin s) (z : ℝ) :
    Real.exp (-z) * (∑' n : ℕ, markovStackMeanMark M i j n * z ^ n / (n.factorial : ℝ)) =
      canonicalPoissonMark M i j z := by
  unfold canonicalPoissonMark
  refine poissonMean_eq_canonical_of_countRecurrence M (fun k => M.P k j) (fun _ => 0) (C := 1)
    (by positivity) ?_ ?_ (fun k n => markovStackMeanMark M k j n) ?_ ?_ i z
  · intro k
    rw [abs_of_nonneg (M.pos k j).le]
    exact (M.le_pMax k j).trans M.pMax_lt_one.le
  · simp
  · exact fun k => markovStackMeanMark_zero M k j
  · intro k n
    simpa only [zero_mul, add_zero] using markovStackMeanMark_succ M k j n

end InfoTheory.PaperProofs.MarkovLz78Oscillations
