import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.AdaptiveTapeDepthCap
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackMarkErrorConcentration
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackCanonicalMeans

/-! Exact expectations and bounded-differences tails for capped depth
and terminal-mark statistics on fixed prefixes of the parser tape. -/

noncomputable section

open Finset MeasureTheory
open InfoTheory.PaperProofs.PartiallyAsynchronousMac
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- Total depth observed in a fixed tape stack prefix. -/
def markovTapeDepth {s : ℕ} (i : Fin s) (k : ℕ) (v : MarkovTape s) : ℝ :=
  ((observeMarkovTape i (markovTapeStackWindow i k k v)).map Prod.fst).sum

/-- Total insertion depth after clipping each depth at the cutoff. -/
def markovTapeCappedDepth {s : ℕ} (i : Fin s) (k R : ℕ) (v : MarkovTape s) : ℝ :=
  ((observeMarkovTape i (markovTapeStackWindow i k k v)).map (fun p => min R p.1)).sum

/-- The observed number of marks in the fixed tape stack prefix. -/
def markovTapeMarkCount {s : ℕ} (i j : Fin s) (k : ℕ) (v : MarkovTape s) : ℝ :=
  stackScore (fun _ l => if l = j then 1 else 0) (markovTapeStrings i (markovTapeStackWindow i k k v))

/-- Sum of transition probabilities at the last letters of the stored
nodes. Unlike observed marks this is a bounded dictionary node score. -/
def markovTapePredictedMark {s : ℕ} (M : PosMarkov s) (i j : Fin s) (k : ℕ) (v : MarkovTape s) : ℝ :=
  markovStackNodeStat i (fun w => (w.getLast?).elim 0 (fun r => M.P r j)) (markovTapeStackWindow i k k v)

theorem markovTapeDepth_expectation {s : ℕ} (M : PosMarkov s) (i : Fin s) (k : ℕ) :
    (∫ v, markovTapeDepth i k v ∂independentMarkovTapeLaw M) = markovStackMeanDepth M i k := by
  let depth (w : DSTMarkovTape s k) : ℝ := ((observeMarkovTape i w).map Prod.fst).sum
  change (∫ v, depth (markovTapeStackWindow i k k v) ∂independentMarkovTapeLaw M) = _
  exact markovTapeStackWindow_integral M i k k depth

theorem markovTapeMarkCount_expectation {s : ℕ} (M : PosMarkov s) (i j : Fin s) (k : ℕ) :
    (∫ v, markovTapeMarkCount i j k v ∂independentMarkovTapeLaw M) = markovStackMeanMark M i j k := by
  let count (w : DSTMarkovTape s k) : ℝ :=
    stackScore (fun _ l => if l = j then 1 else 0) (markovTapeStrings i w)
  change (∫ v, count (markovTapeStackWindow i k k v) ∂independentMarkovTapeLaw M) = _
  rw [markovTapeStackWindow_integral M i k k count, ← stackWindowMean_mark_eq,
    stackWindowMean, weightedListMean_eq_product_sum, distExpect]
  refine Finset.sum_congr rfl fun w _ => congrArg (_ * ·) ?_
  simp only [count, markovTapeStrings, List.map_ofFn, Function.comp_def]
  rfl

/-- The centered mark error has zero mean, so the predicted mark node
score and the observed mark count have the same expectation. -/
theorem markovTapePredictedMark_expectation {s : ℕ} (M : PosMarkov s) (i j : Fin s) (k : ℕ) :
    (∫ v, markovTapePredictedMark M i j k v ∂independentMarkovTapeLaw M) = markovStackMeanMark M i j k := by
  let μ := independentMarkovTapeLaw M
  let A := markovTapeMarkCount i j k
  let B := markovTapePredictedMark M i j k
  have hEq (v : MarkovTape s) : markovTapeStackMarkError M i j k v = A v - B v :=
    dstStackMarkError_eq_observed_sub_nodeStat M j (markovTapeStrings i (markovTapeStackWindow i k k v))
  have hA : Integrable A μ := integrable_markovTapeStackWindow M i k k fun w =>
    stackScore (fun _ l => if l = j then 1 else 0) (markovTapeStrings i w)
  have hB : Integrable B μ := integrable_markovTapeStackWindow M i k k
    (markovStackNodeStat i (fun w => (w.getLast?).elim 0 (fun r => M.P r j)))
  have hAMean : (∫ v, A v ∂μ) = markovStackMeanMark M i j k := markovTapeMarkCount_expectation M i j k
  have h := markovTapeStackMarkError_mean_zero M i j k
  simp_rw [hEq] at h
  rw [integral_sub hA hB, hAMean] at h
  exact sub_eq_zero.mp h |>.symm

private theorem stackObs_depth_sum_le {s : ℕ} (D : Finset (List (Fin s))) (xs : List (ℕ → Fin s)) :
    ((dstStackObservations D xs).map Prod.fst).sum ≤ xs.length * (D.sup List.length + xs.length) := by
  induction xs generalizing D with
  | nil => simp [dstStackObservations]
  | cons w xs ih =>
    simp only [dstStackObservations, List.map_cons, List.sum_cons, List.length_cons]
    have hDepth := dstInsertDepth_le_dictionary_sup D w
    have hSup := dstInsert_sup_le_succ D w
    calc
      _ ≤ (D.sup List.length + (xs.length + 1)) + xs.length * (D.sup List.length + (xs.length + 1)) :=
        Nat.add_le_add (by omega) ((ih (dstInsert D w)).trans (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by ring

private theorem markovTapeDepth_le_square {s : ℕ} (i : Fin s) (k : ℕ) (v : MarkovTape s) :
    markovTapeDepth i k v ≤ (k : ℝ) ^ 2 := by
  have h := stackObs_depth_sum_le (∅ : Finset (List (Fin s)))
    (markovTapeStrings i (markovTapeStackWindow i k k v))
  simp only [markovTapeStrings, List.length_ofFn, Finset.sup_empty, bot_eq_zero, zero_add, ← pow_two] at h
  unfold markovTapeDepth observeMarkovTape
  exact_mod_cast h

private theorem markovTapeCappedDepth_le_depth {s : ℕ} (i : Fin s) (k R : ℕ) (v : MarkovTape s) :
    markovTapeCappedDepth i k R v ≤ markovTapeDepth i k v := by
  let xs := observeMarkovTape i (markovTapeStackWindow i k k v)
  have h : (xs.map (fun p => min R p.1)).sum ≤ (xs.map Prod.fst).sum := by
    induction xs with
    | nil => simp
    | cons p xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (min_le_right _ _) ih
  change ((xs.map (fun p => min R p.1)).sum : ℝ) ≤ ((xs.map Prod.fst).sum : ℝ)
  exact_mod_cast h

set_option maxHeartbeats 600000 in
/-- For every stack prefix, its capped mean differs from the true
depth mean by at most the square depth bound times the exceptional
probability for the maximum stack size. -/
theorem markovTapeCappedDepth_expectation_error {s : ℕ} (M : PosMarkov s) (i : Fin s)
    {k m R : ℕ} (hkm : k ≤ m) :
    |(∫ v, markovTapeCappedDepth i k R v ∂independentMarkovTapeLaw M) - markovStackMeanDepth M i k| ≤
      (k : ℝ) ^ 2 * (independentMarkovTapeLaw M).real (markovTapeBadDepth m R) := by
  let μ := independentMarkovTapeLaw M
  let D := markovTapeDepth i k
  let D' := markovTapeCappedDepth i k R
  let G := markovTapeBadDepth (s := s) m R
  have hD : Integrable D μ := integrable_markovTapeStackWindow M i k k fun w =>
    ((observeMarkovTape i w).map Prod.fst).sum
  let capped (w : DSTMarkovTape s k) : ℝ :=
    ((observeMarkovTape i w).map (fun p : ℕ × Fin s => min R p.1)).sum
  have hD' : Integrable D' μ := integrable_markovTapeStackWindow M i k k capped
  have hMean : (∫ v, D v ∂μ) = markovStackMeanDepth M i k := markovTapeDepth_expectation M i k
  change |(∫ v, D' v ∂μ) - markovStackMeanDepth M i k| ≤ (k : ℝ) ^ 2 * μ.real G
  rw [← hMean, abs_sub_comm, ← integral_sub hD hD']
  have hPoint (v : MarkovTape s) : D v - D' v ≤ G.indicator (fun _ => (k : ℝ) ^ 2) v := by
    by_cases hv : v ∈ G
    · rw [Set.indicator_of_mem hv]
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans (markovTapeDepth_le_square i k v)
    · have hEq : D' v = D v :=
        congrArg (fun n : ℕ => (n : ℝ)) (markovTapeStack_observe_capped_eq v i hkm hv)
      rw [Set.indicator_of_notMem hv, hEq, sub_self]
  have hNonneg : 0 ≤ (∫ v, D v - D' v ∂μ) :=
    integral_nonneg fun v => sub_nonneg.mpr (markovTapeCappedDepth_le_depth i k R v)
  have hG : MeasurableSet G := measurableSet_markovTapeBadDepth m R
  calc
    _ = (∫ v, D v - D' v ∂μ) := abs_of_nonneg hNonneg
    _ ≤ ∫ v, G.indicator (fun _ => (k : ℝ) ^ 2) v ∂μ :=
      integral_mono (hD.sub hD') ((integrable_const _).indicator hG) hPoint
    _ = _ := by rw [integral_indicator_const _ hG, smul_eq_mul, mul_comm]

/-- The two-sided bounded differences inequality from McDiarmid (1989),
Lemma (1.2), specialized to finite independent coordinate distributions. -/
def McDiarmidFiniteTwoSidedInput : Prop :=
  ∀ {m : ℕ} {α : Fin m → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (P : ∀ i : Fin m, InfoTheory.ProbDist (α i)) (F : (∀ i, α i) → ℝ)
    (c : Fin m → ℝ), (∀ i, 0 ≤ c i) →
    (∀ (i : Fin m) (x y : ∀ j, α j), (∀ j ≠ i, x j = y j) → |F x - F y| ≤ c i) →
    ∀ t : ℝ, 0 < t → 0 < ∑ i, (c i) ^ 2 →
    let μ := distExpect (piProdDist P) F
    @distProb _ _ (piProdDist P) (fun x => t ≤ |F x - μ|) (Classical.decPred _) ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i, (c i) ^ 2)

/-- The actual tape-space event for any bounded dictionary node
statistic satisfies the cited finite independent-word tail bound. -/
theorem markovTapeNodeStat_abs_tail {s k : ℕ} (hMc : McDiarmidFiniteTwoSidedInput) (M : PosMarkov s)
    (i : Fin s) (hk : 0 < k) (score : List (Fin s) → ℝ) {R t : ℝ}
    (hR : 0 < R) (hScore : ∀ w, 0 ≤ score w ∧ score w ≤ R) (ht : 0 ≤ t) :
    let F (v : MarkovTape s) := markovStackNodeStat i score (markovTapeStackWindow i k k v)
    let E := ∫ v, F v ∂independentMarkovTapeLaw M
    (independentMarkovTapeLaw M).real {v | t ≤ |F v - E|} ≤
      2 * Real.exp (-2 * t ^ 2 / ((k : ℝ) * (2 * R) ^ 2)) := by
  classical
  let μ := independentMarkovTapeLaw M
  let W := markovTapeStackWindow i k k
  let f := markovStackNodeStat (m := k) i score
  let E := distExpect (piProdDist fun _ : Fin k => markovWordDist M k i) f
  have hRew : (∫ v, f (W v) ∂μ) = E := markovTapeStackWindow_integral M i k k f
  change μ.real {v | t ≤ |f (W v) - ∫ u, f (W u) ∂μ|} ≤ _
  by_cases htp : 0 < t
  · rw [hRew, markovTapeStackWindow_event M i k k (fun w => t ≤ |f w - E|)]
    have hSq : (∑ _ : Fin k, (2 * R) ^ 2) = (k : ℝ) * (2 * R) ^ 2 := by simp
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    have hScale : 0 < ∑ _ : Fin k, (2 * R) ^ 2 := by rw [hSq]; positivity
    simpa only [hSq, f, E] using
      hMc (fun _ : Fin k => markovWordDist M k i) f (fun _ => 2 * R)
        (fun _ => by positivity)
        (markovStackNodeStat_boundedDiff i score hR.le hScore) t htp hScale
  · have hZero : t = 0 := le_antisymm (le_of_not_gt htp) ht
    simp only [hZero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_div, Real.exp_zero, mul_one]
    exact measureReal_le_one.trans (by norm_num)

/-- Capped insertion depth has the bounded-differences tail in every
nonempty fixed-size prefix. -/
theorem markovTapeCappedDepth_abs_tail {s k R : ℕ} (hMc : McDiarmidFiniteTwoSidedInput) (M : PosMarkov s)
    (i : Fin s) (hk : 0 < k) (hR : 0 < R) {t : ℝ} (ht : 0 ≤ t) :
    (independentMarkovTapeLaw M).real {v | t ≤ |markovTapeCappedDepth i k R v -
      ∫ u, markovTapeCappedDepth i k R u ∂independentMarkovTapeLaw M|} ≤
      2 * Real.exp (-2 * t ^ 2 / ((k : ℝ) * (2 * (R : ℝ)) ^ 2)) := by
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have h := markovTapeNodeStat_abs_tail hMc M i hk (fun w => (min R w.length : ℝ)) hR'
    (fun w => ⟨by positivity, by exact_mod_cast min_le_left R w.length⟩) ht
  simpa only [markovTapeCappedDepth, dstStack_cappedDepth_eq_nodeStat] using h

/-- The predicted transition-row sum concentrates about the actual
finite mark mean. -/
theorem markovTapePredictedMark_abs_tail {s k : ℕ} (hMc : McDiarmidFiniteTwoSidedInput) (M : PosMarkov s)
    (i j : Fin s) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) :
    (independentMarkovTapeLaw M).real {v | t ≤
      |markovTapePredictedMark M i j k v - markovStackMeanMark M i j k|} ≤
      2 * Real.exp (-(t ^ 2) / (2 * (k : ℝ))) := by
  have h :=
    markovTapeNodeStat_abs_tail hMc M i hk (fun w => (w.getLast?).elim 0 (fun r => M.P r j))
      (R := 1) zero_lt_one (fun w => by
        cases w.getLast? with
        | none => simp
        | some r => exact ⟨(M.pos r j).le, (M.P_lt_one r j).le⟩) ht
  change (independentMarkovTapeLaw M).real {v | t ≤ |markovTapePredictedMark M i j k v -
    ∫ u, markovTapePredictedMark M i j k u ∂independentMarkovTapeLaw M|} ≤ _ at h
  rw [markovTapePredictedMark_expectation] at h
  have hEq : -2 * t ^ 2 / ((k : ℝ) * (2 * 1) ^ 2) = -(t ^ 2) / (2 * (k : ℝ)) := by ring
  simpa only [hEq] using h

end InfoTheory.PaperProofs.MarkovLz78Oscillations
