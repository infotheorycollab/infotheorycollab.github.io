import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathCutoffs

/-! Each full path has a positive ordinary probability. A common
shift of all level exponents multiplies its weight by a power of that
probability and preserves its endpoint. -/

noncomputable section

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

private theorem dstProduct_pos_le_one {s : ℕ} (M : PosMarkov s) (i : Fin s) (w : List (Fin s)) :
    0 < transitionPathProduct M i w ∧ transitionPathProduct M i w ≤ 1 := by
  induction w generalizing i with
  | nil => simp [transitionPathProduct]
  | cons j w ih =>
    obtain ⟨hpos, hle⟩ := ih j
    refine ⟨mul_pos (M.pos i j) hpos, ?_⟩
    simpa only [transitionPathProduct, one_mul] using
      mul_le_mul (M.P_lt_one i j).le hle hpos.le (zero_le_one : (0 : ℝ) ≤ 1)

private theorem dstPathEndpoint_append {α : Type*} (i : α) (u v : List α) :
    (u ++ v).getLastD i = v.getLastD (u.getLastD i) := by
  induction u generalizing i with
  | nil => rfl
  | cons j u ih => simpa only [List.cons_append, List.getLastD_cons] using ih j

private theorem gradedPathWeight_append {s : ℕ} (M : PosMarkov s) (i : Fin s)
    (u v : List (ℝ × Fin s)) :
    gradedPathWeight M i (u ++ v) = gradedPathWeight M i u *
      gradedPathWeight M ((u.map Prod.snd).getLastD i) v := by
  induction u generalizing i with
  | nil => simp [gradedPathWeight]
  | cons head u ih =>
    obtain ⟨a, j⟩ := head
    simp only [List.cons_append, gradedPathWeight, List.map_cons, List.getLastD_cons]
    rw [ih, mul_assoc]

private theorem gradedPathWeight_constant {s : ℕ} (M : PosMarkov s) (a : ℝ)
    (i : Fin s) (w : List (Fin s)) :
    gradedPathWeight M i (w.map (fun j => (a, j))) = transitionPathProduct M i w ^ a := by
  induction w generalizing i with
  | nil => simp [gradedPathWeight, transitionPathProduct]
  | cons j w ih =>
    simp only [List.map_cons, gradedPathWeight, transitionPathProduct, ih]
    exact (Real.mul_rpow (M.pos i j).le (dstProduct_pos_le_one M j w).1.le).symm

/-- Concatenate all the edge words, carrying the exponent of each level. -/
def dstLabelledFeedPath {s : ℕ} (feed : ℕ → List (Fin s)) : List ℝ → ℕ → List (ℝ × Fin s)
  | [], _ => []
  | a :: levels, k => (feed k).map (fun j => (a, j)) ++ dstLabelledFeedPath feed levels (k + 1)

/-- Forgetting the labels preserves the endpoint of the graded word path. -/
theorem dstLabelledFeedPath_end {s : ℕ} (feed : ℕ → List (Fin s)) (levels : List ℝ) :
    ∀ k (i : Fin s), ((dstLabelledFeedPath feed levels k).map Prod.snd).getLastD i =
      dstLevelWordsEnd i (dstLevelWordsOfFeed feed levels k) := by
  induction levels with
  | nil => intro k i; rfl
  | cons a levels ih =>
    intro k i
    change (((feed k).map (fun j => (a, j)) ++ dstLabelledFeedPath feed levels (k + 1)).map
      Prod.snd).getLastD i = dstLevelWordsEnd ((feed k).getLastD i) (dstLevelWordsOfFeed feed levels (k + 1))
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_id_fun', id_eq,
      dstPathEndpoint_append, ih]

private theorem dstLabelledFeedPath_weight {s : ℕ} (M : PosMarkov s)
    (feed : ℕ → List (Fin s)) (levels : List ℝ) :
    ∀ k (i : Fin s), gradedPathWeight M i (dstLabelledFeedPath feed levels k) =
      dstLevelWordsWeight M i (dstLevelWordsOfFeed feed levels k) := by
  induction levels with
  | nil => intro k i; rfl
  | cons a levels ih =>
    intro k i
    change gradedPathWeight M i ((feed k).map (fun j => (a, j)) ++
        dstLabelledFeedPath feed levels (k + 1)) = transitionPathProduct M i (feed k) ^ a *
      dstLevelWordsWeight M ((feed k).getLastD i) (dstLevelWordsOfFeed feed levels (k + 1))
    rw [gradedPathWeight_append, gradedPathWeight_constant]
    simp only [List.map_map, Function.comp_def, List.map_id_fun', id_eq, ih]

private theorem dstLabelledFeedPath_shift {s : ℕ} (feed : ℕ → List (Fin s))
    (levels : List ℝ) (shift : ℝ) :
    ∀ k, dstLabelledFeedPath feed (levels.map (· + shift)) k =
      (dstLabelledFeedPath feed levels k).map (fun p => (p.1 + shift, p.2)) := by
  induction levels with
  | nil => intro k; rfl
  | cons a levels ih =>
    intro k
    simp only [List.map_cons, dstLabelledFeedPath, List.map_append, List.map_map, Function.comp_def, ih]

private theorem dstConsecutiveLevels_shift (shift : ℝ) (n : ℕ) :
    ∀ start, dstConsecutiveLevels shift start n = (dstConsecutiveLevels 0 start n).map (· + shift) := by
  induction n with
  | zero => intro start; rfl
  | succ n ih =>
    intro start
    simp only [dstConsecutiveLevels, List.map_cons, add_zero, ih]

/-- The ordinary probability of following the full path, with the level
labels removed. -/
def dstPathRate {s : ℕ} (M : PosMarkov s) (i : Fin s) (w : DSTFiniteWordLevels s) : ℝ :=
  transitionPathProduct M i
    ((dstLabelledFeedPath w (dstConsecutiveLevels 0 0 (dstWordLevelCutoff w)) 0).map Prod.snd)

theorem dstPathRate_pos_le_one {s : ℕ} (M : PosMarkov s) (i : Fin s) (w : DSTFiniteWordLevels s) :
    0 < dstPathRate M i w ∧ dstPathRate M i w ≤ 1 := dstProduct_pos_le_one M i _

/-- Each common shift multiplies the original path weight by the same
power of the path's ordinary probability. -/
theorem dstPathWeight_shift {s : ℕ} (M : PosMarkov s) (shift : ℝ) (i j : Fin s)
    (w : DSTFiniteWordLevels s) :
    dstPathWeight M shift i j w = dstPathWeight M 0 i j w * dstPathRate M i w ^ shift := by
  let levels := dstConsecutiveLevels 0 0 (dstWordLevelCutoff w)
  let shifted := dstConsecutiveLevels shift 0 (dstWordLevelCutoff w)
  let path := dstLabelledFeedPath w levels 0
  have hShift : dstLabelledFeedPath w shifted 0 = path.map (fun p => (p.1 + shift, p.2)) := by
    dsimp only [shifted, path, levels]
    rw [dstConsecutiveLevels_shift, dstLabelledFeedPath_shift]
  have hEnd : dstLevelWordsEnd i (dstLevelWordsOfFeed w shifted 0) =
      dstLevelWordsEnd i (dstLevelWordsOfFeed w levels 0) := by
    rw [← dstLabelledFeedPath_end, ← dstLabelledFeedPath_end, hShift]
    simp only [List.map_map, Function.comp_def, path]
  have hWeight : dstLevelWordsWeight M i (dstLevelWordsOfFeed w shifted 0) =
      dstLevelWordsWeight M i (dstLevelWordsOfFeed w levels 0) * dstPathRate M i w ^ shift := by
    rw [← dstLabelledFeedPath_weight, ← dstLabelledFeedPath_weight, hShift]
    exact gradedPathWeight_shift M shift i path
  change (if dstLevelWordsEnd i (dstLevelWordsOfFeed w shifted 0) = j then
      dstLevelWordsWeight M i (dstLevelWordsOfFeed w shifted 0) else 0) =
    (if dstLevelWordsEnd i (dstLevelWordsOfFeed w levels 0) = j then
      dstLevelWordsWeight M i (dstLevelWordsOfFeed w levels 0) else 0) * dstPathRate M i w ^ shift
  rw [hEnd, hWeight, ite_mul, zero_mul]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
