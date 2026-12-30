import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackSensitivity
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackMeans
import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.CitedInputs

/-! A finite independent-word stack satisfies the bounded-differences
tail for nonnegative node sums. -/

noncomputable section

open Finset InfoTheory
open InfoTheory.PaperProofs.PartiallyAsynchronousMac
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem ofFn_single_coordinate_change {α : Type*} {n : ℕ} (k : Fin n)
    (x y : Fin n → α) (h : ∀ j ≠ k, x j = y j) :
    ∃ before after : List α, List.ofFn x = before ++ x k :: after ∧
      List.ofFn y = before ++ y k :: after := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    refine Fin.cases (motive := fun k => (∀ j ≠ k, x j = y j) →
      ∃ before after : List α, List.ofFn x = before ++ x k :: after ∧
        List.ofFn y = before ++ y k :: after) ?_ ?_ k h
    · intro hEq
      have hTail : Fin.tail x = Fin.tail y := by
        funext j
        exact hEq j.succ (Fin.succ_ne_zero _)
      refine ⟨[], List.ofFn (Fin.tail x), ?_, ?_⟩
      · rw [List.ofFn_succ]
        rfl
      · rw [List.ofFn_succ]
        change y 0 :: List.ofFn (Fin.tail y) = y 0 :: List.ofFn (Fin.tail x)
        rw [hTail]
    · intro j hEq
      have hTail (l : Fin n) (hl : l ≠ j) : Fin.tail x l = Fin.tail y l :=
        hEq l.succ (fun he => hl (Fin.succ_injective n he))
      obtain ⟨before, after, hx, hy⟩ := ih j (Fin.tail x) (Fin.tail y) hTail
      have hHead : x 0 = y 0 := hEq 0 (Fin.succ_ne_zero j).symm
      refine ⟨x 0 :: before, after, ?_, ?_⟩
      · rw [List.ofFn_succ, List.cons_append]
        exact congrArg (List.cons (x 0)) hx
      · rw [List.ofFn_succ, List.cons_append, hHead]
        exact congrArg (List.cons (y 0)) hy

/-- Markov word probabilities as a real-valued finite distribution. -/
def markovWordDist {s : ℕ} (M : PosMarkov s) (m : ℕ) (i : Fin s) :
    ProbDist (Fin (m + 1) → Fin s) where
  pmf w := (markovWordPMF M m i w).toReal
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by
    have hMass : (∑ w : Fin (m + 1) → Fin s, markovWordPMF M m i w) = 1 := by
      simpa only [tsum_fintype] using (markovWordPMF M m i).tsum_coe
    rw [← ENNReal.toReal_sum (fun w _ => (markovWordPMF M m i).apply_ne_top w), hMass,
      ENNReal.toReal_one]

/-- Extend each finite observation window arbitrarily outside the
coordinates read by the finite parser. -/
def markovTapeStrings {s m : ℕ} (i : Fin s) (w : DSTMarkovTape s m) :
    List (ℕ → Fin s) :=
  List.ofFn (fun k : Fin m => fun r : ℕ =>
    if hr : r < m + 1 then w k ⟨r, hr⟩ else i)

/-- Total of a node score on the dictionary built from the finite tape. -/
def markovStackNodeStat {s m : ℕ} (i : Fin s) (f : List (Fin s) → ℝ)
    (w : DSTMarkovTape s m) : ℝ :=
  ∑ u ∈ dstStackFold ∅ (markovTapeStrings i w), f u

/-- Exact McDiarmid coordinate bound for the actual finite-tape statistic. -/
theorem markovStackNodeStat_boundedDiff {s m : ℕ} (i : Fin s) (f : List (Fin s) → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ R)
    (k : Fin m) (x y : DSTMarkovTape s m) (hSame : ∀ j ≠ k, x j = y j) :
    |markovStackNodeStat i f x - markovStackNodeStat i f y| ≤ 2 * R := by
  unfold markovStackNodeStat markovTapeStrings
  let gx : Fin m → ℕ → Fin s := fun k r => if hr : r < m + 1 then x k ⟨r, hr⟩ else i
  let gy : Fin m → ℕ → Fin s := fun k r => if hr : r < m + 1 then y k ⟨r, hr⟩ else i
  change |(∑ u ∈ dstStackFold ∅ (List.ofFn gx), f u) -
    ∑ u ∈ dstStackFold ∅ (List.ofFn gy), f u| ≤ 2 * R
  have hAgree (j : Fin m) (hj : j ≠ k) : gx j = gy j := by
    simp [gx, gy, hSame j hj]
  obtain ⟨before, after, hx, hy⟩ := ofFn_single_coordinate_change k gx gy hAgree
  rw [hx, hy]
  exact dstStack_stat_replace before after (gx k) (gy k) f hR hf

/-- The two finite-stack tails under the classical bounded-differences
inequality. Taking the node score to be capped depth or a transition
probability gives the two deterministic-score tails used by the paper. -/
theorem markovStackNodeStat_tails {s m : ℕ} (hMc : McDiarmid1989Input)
    (M : PosMarkov s) (i : Fin s) (hm : 0 < m) (f : List (Fin s) → ℝ)
    {R : ℝ} (hR : 0 < R) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ R) {t : ℝ} (ht : 0 ≤ t) :
    let P := fun _ : Fin m => markovWordDist M m i
    let F := markovStackNodeStat (m := m) i f
    let μ := distExpect (piProdDist P) F
    @distProb _ _ (piProdDist P) (fun w => μ + t ≤ F w) (Classical.decPred _) ≤
      Real.exp (-2 * t ^ 2 / ((m : ℝ) * (2 * R) ^ 2)) ∧
    @distProb _ _ (piProdDist P) (fun w => F w ≤ μ - t) (Classical.decPred _) ≤
      Real.exp (-2 * t ^ 2 / ((m : ℝ) * (2 * R) ^ 2)) := by
  classical
  intro P F μ
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hSq : (∑ _ : Fin m, (2 * R) ^ 2) = (m : ℝ) * (2 * R) ^ 2 := by simp
  have hScale : 0 < ∑ _ : Fin m, (2 * R) ^ 2 := by rw [hSq]; positivity
  have hDiff (k : Fin m) (x y : DSTMarkovTape s m) (h : ∀ j ≠ k, x j = y j) :
      |F x - F y| ≤ 2 * R := markovStackNodeStat_boundedDiff i f hR.le hf k x y h
  constructor
  · simpa only [hSq] using (hMc.upper_tail P F (fun _ => 2 * R)
      (fun _ => by positivity) hDiff t ht hScale)
  · simpa only [hSq] using (hMc.lower_tail P F (fun _ => 2 * R)
      (fun _ => by positivity) hDiff t ht hScale)

end InfoTheory.PaperProofs.MarkovLz78Oscillations
