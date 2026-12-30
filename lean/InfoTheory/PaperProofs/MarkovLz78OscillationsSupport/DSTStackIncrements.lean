import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackWindowMeans
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackSensitivity

/-! Adding one independent word increments the finite stack mean by
exactly the expected observation of the last insertion. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem dstStackObservations_append_one {s : ℕ} (D : Finset (List (Fin s)))
    (xs : List (ℕ → Fin s)) (y : ℕ → Fin s) :
    let d := dstInsertDepth (dstStackFold D xs) y
    dstStackObservations D (xs ++ [y]) = dstStackObservations D xs ++ [(d, y d)] := by
  induction xs generalizing D with
  | nil => simp [dstStackObservations, dstStackFold]
  | cons x xs ih => simp [dstStackObservations, dstStackFold, ih, List.foldl_cons]

/-- The increment of an additive stack score is the score of the new node. -/
theorem stackScore_append_one {s : ℕ} (score : ℕ → Fin s → ℝ)
    (xs : List (ℕ → Fin s)) (y : ℕ → Fin s) :
    let d := dstInsertDepth (dstStackFold ∅ xs) y
    stackScore score (xs ++ [y]) = stackScore score xs + score d (y d) := by
  simp [stackScore, dstStackObservations_append_one, List.sum_append]

/-- Finite independent-word means can reveal the last word after the others. -/
theorem weightedListMean_succ_append {α : Type*} [Fintype α] (P : α → ℝ) (n : ℕ)
    (F : List α → ℝ) : weightedListMean P (n + 1) F =
      weightedListMean P n (fun xs => ∑ y, P y * F (xs ++ [y])) := by
  induction n generalizing F with
  | zero => simp [weightedListMean]
  | succ n ih =>
    change (∑ a, P a * weightedListMean P (n + 1) (fun xs => F (a :: xs))) =
      ∑ a, P a * weightedListMean P n (fun xs => ∑ y, P y * F ((a :: xs) ++ [y]))
    refine Finset.sum_congr rfl fun a _ => congrArg (P a * ·) ?_
    exact ih (fun xs => F (a :: xs))

/-- Means with nonnegative word weights preserve pointwise comparison. -/
theorem weightedListMean_mono {α : Type*} [Fintype α] (P : α → ℝ) (hP : ∀ a, 0 ≤ P a)
    (n : ℕ) {F G : List α → ℝ} (h : ∀ xs, F xs ≤ G xs) :
    weightedListMean P n F ≤ weightedListMean P n G := by
  induction n generalizing F G with
  | zero => exact h []
  | succ n ih =>
    simp only [weightedListMean]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih (fun xs => h (a :: xs))) (hP a)

/-- The observable contributed by the last word to the current dictionary. -/
def lastStackScore {s : ℕ} (score : ℕ → Fin s → ℝ) (xs : List (ℕ → Fin s))
    (y : ℕ → Fin s) : ℝ :=
  let d := dstInsertDepth (dstStackFold ∅ xs) y
  score d (y d)

/-- At a new finite stack size, the true mean increases by the mean
score of the exact new insertion. -/
theorem stackWindowMean_increment {s : ℕ} (M : PosMarkov s) (i : Fin s) (n : ℕ)
    (score : ℕ → Fin s → ℝ) :
    stackWindowMean M i i (n + 1) (n + 1) score - stackWindowMean M i i n n score =
      let P (w : Fin (n + 2) → Fin s) := (markovWordPMF M (n + 1) i w).toReal
      weightedListMean P n (fun xs => ∑ y, P y *
        lastStackScore score (xs.map (padStackWord i)) (padStackWord i y)) := by
  let p := markovWordPMF M (n + 1) i
  let P (w : Fin (n + 2) → Fin s) := (p w).toReal
  have hMass : (∑ w, P w) = 1 := by
    have hp : (∑ w, p w) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    dsimp only [P]
    rw [← ENNReal.toReal_sum (fun w _ => p.apply_ne_top w), hp, ENNReal.toReal_one]
  have hReduce := stackWindowMean_reduce M i i (Nat.le_succ n) score
  rw [← hReduce]
  simp only [stackWindowMean]
  rw [weightedListMean_succ_append]
  let E (xs : List (Fin (n + 2) → Fin s)) := ∑ y, P y *
    lastStackScore score (xs.map (padStackWord i)) (padStackWord i y)
  have hStep (xs : List (Fin (n + 2) → Fin s)) :
      (∑ y, P y * stackScore score ((xs ++ [y]).map (padStackWord i))) =
        stackScore score (xs.map (padStackWord i)) + E xs := by
    simp only [List.map_append, List.map_singleton, stackScore_append_one, E, lastStackScore,
      mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hMass, one_mul]
  change weightedListMean P n (fun xs => ∑ y, P y *
      stackScore score ((xs ++ [y]).map (padStackWord i))) -
    weightedListMean P n (fun xs => stackScore score (xs.map (padStackWord i))) = weightedListMean P n E
  simp_rw [hStep, weightedListMean_add, add_sub_cancel_left]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
