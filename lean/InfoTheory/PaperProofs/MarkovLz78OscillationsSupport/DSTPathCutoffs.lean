import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTPathIndex

/-! Restricting the graded path sum to words below a finite cutoff
recovers the corresponding ordered product. -/

noncomputable section

open Finset

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

open scoped InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The exponents for consecutive levels, with a common real shift. -/
def dstConsecutiveLevels (shift : ℝ) (start : ℕ) : ℕ → List ℝ
  | 0 => []
  | n + 1 => ((start : ℝ) + 2 + shift) :: dstConsecutiveLevels shift (start + 1) n

@[simp] theorem dstConsecutiveLevels_length (shift : ℝ) (start n : ℕ) :
    (dstConsecutiveLevels shift start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [dstConsecutiveLevels, ih]

theorem dstConsecutiveLevels_add (shift : ℝ) (start n m : ℕ) :
    dstConsecutiveLevels shift start (n + m) =
      dstConsecutiveLevels shift start n ++ dstConsecutiveLevels shift (start + n) m := by
  induction n generalizing start with
  | zero => simp [dstConsecutiveLevels]
  | succ n ih =>
    simp only [Nat.succ_add, dstConsecutiveLevels, List.cons_append]
    rw [ih (start + 1), show start + 1 + n = start + (n + 1) by omega]

theorem one_lt_mem_dstConsecutiveLevels {shift : ℝ} (hShift : -1 < shift) (start n : ℕ) :
    ∀ a ∈ dstConsecutiveLevels shift start n, 1 < a := by
  induction n generalizing start with
  | zero => simp [dstConsecutiveLevels]
  | succ n ih =>
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a
      linarith [Nat.cast_nonneg (α := ℝ) start]
    · exact ih (start + 1) a h

/-- Finite level words and supported full paths below the same cutoff
encode the same observations. -/
def dstCutoffWordsEquiv (s n : ℕ) (shift : ℝ) :
    DSTLevelWords s (dstConsecutiveLevels shift 0 n) ≃
      {w : DSTFiniteWordLevels s // w.support ⊆ Finset.range n} :=
  ((dstLevelWordsEquiv s (dstConsecutiveLevels shift 0 n)).trans
    ((finCongr (dstConsecutiveLevels_length shift 0 n)).arrowCongr (Equiv.refl _))).trans
      (dstLevelPrefixEquiv s n)

private theorem dstCutoffWordsEquiv_feed {s n : ℕ} (shift : ℝ)
    (w : {p : DSTFiniteWordLevels s // p.support ⊆ Finset.range n}) :
    dstCutoffWordsEquiv s n shift (dstLevelWordsOfFeed w.val (dstConsecutiveLevels shift 0 n) 0) = w := by
  let levels := dstConsecutiveLevels shift 0 n
  let e : Fin levels.length ≃ Fin n := finCongr (dstConsecutiveLevels_length shift 0 n)
  have hEval : e.arrowCongr (Equiv.refl (List (Fin s)))
      (dstLevelWordsEquiv s levels (dstLevelWordsOfFeed w.val levels 0)) =
      (fun l : Fin n => w.val l.val) := by
    funext l
    change dstLevelWordsEquiv s levels (dstLevelWordsOfFeed w.val levels 0) (e.symm l) = w.val l.val
    rw [dstLevelWordsEquiv_ofFeed, zero_add]
    rfl
  change dstLevelPrefixEquiv s n (e.arrowCongr (Equiv.refl (List (Fin s)))
    (dstLevelWordsEquiv s levels (dstLevelWordsOfFeed w.val levels 0))) = w
  rw [hEval]
  exact (dstLevelPrefixEquiv s n).apply_symm_apply w

/-- The entry weight obtained by reading a full path through a specified cutoff. -/
def dstPathWeightAt {s : ℕ} (M : PosMarkov s) (shift : ℝ) (i j : Fin s) (n : ℕ)
    (w : DSTFiniteWordLevels s) : ℝ :=
  let words := dstLevelWordsOfFeed w (dstConsecutiveLevels shift 0 n) 0
  if dstLevelWordsEnd i words = j then dstLevelWordsWeight M i words else 0

/-- The weight of a full path, evaluated through its last occupied level. -/
def dstPathWeight {s : ℕ} (M : PosMarkov s) (shift : ℝ) (i j : Fin s)
    (w : DSTFiniteWordLevels s) : ℝ :=
  dstPathWeightAt M shift i j (dstWordLevelCutoff w) w

theorem dstPathWeight_nonneg {s : ℕ} (M : PosMarkov s) (shift : ℝ) (i j : Fin s)
    (w : DSTFiniteWordLevels s) : 0 ≤ dstPathWeight M shift i j w := by
  dsimp only [dstPathWeight, dstPathWeightAt]
  split
  · exact dstLevelWordsWeight_nonneg M _ _ _
  · exact le_rfl

theorem dstWordLevelCutoff_le_iff {s : ℕ} (w : DSTFiniteWordLevels s) (n : ℕ) :
    dstWordLevelCutoff w ≤ n ↔ w.support ⊆ Finset.range n := by
  constructor
  · intro hn l hl
    exact Finset.mem_range.mpr ((Finset.mem_range.mp (dstWordLevel_support_subset_cutoff w hl)).trans_le hn)
  · intro h
    apply Finset.sup_le
    intro l hl
    exact Nat.succ_le_of_lt (Finset.mem_range.mp (h hl))

theorem dstPathWeightAt_eq {s : ℕ} (M : PosMarkov s) (shift : ℝ) (i j : Fin s)
    (w : DSTFiniteWordLevels s) {n : ℕ} (hn : dstWordLevelCutoff w ≤ n) :
    dstPathWeightAt M shift i j n w = dstPathWeight M shift i j w := by
  let k := dstWordLevelCutoff w
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hn
  have hk : n = k + r := hr
  let l₁ := dstConsecutiveLevels shift 0 k
  let l₂ := dstConsecutiveLevels shift k r
  let w₁ := dstLevelWordsOfFeed w l₁ 0
  let w₂ := dstLevelWordsOfFeed w l₂ k
  obtain ⟨hEnd, hWeight⟩ := dstLevelWordsOfFeed_empty M w l₂ (dstLevelWordsEnd i w₁) k
    (fun l hl => dstWordLevel_empty_after_cutoff w hl)
  change dstLevelWordsEnd (dstLevelWordsEnd i w₁) w₂ = dstLevelWordsEnd i w₁ at hEnd
  change dstLevelWordsWeight M (dstLevelWordsEnd i w₁) w₂ = 1 at hWeight
  have hLevels : dstConsecutiveLevels shift 0 (k + r) = l₁ ++ l₂ := by
    simpa only [l₁, l₂, zero_add] using dstConsecutiveLevels_add shift 0 k r
  have hLen : 0 + l₁.length = k := by simp only [l₁, zero_add, dstConsecutiveLevels_length]
  rw [hk, dstPathWeightAt, hLevels, dstLevelWordsOfFeed_append, hLen]
  change (if dstLevelWordsEnd i (dstLevelWordsAppend w₁ w₂) = j then
    dstLevelWordsWeight M i (dstLevelWordsAppend w₁ w₂) else 0) = _
  rw [dstLevelWordsEnd_append, dstLevelWordsWeight_append, hEnd, hWeight, mul_one] <;> rfl

/-- Summing the actual full-path weights on one cutoff yields the
corresponding finite inverse product. -/
theorem dstPathWeight_hasSum_cutoff {s : ℕ} (M : PosMarkov s) {shift : ℝ} (hShift : -1 < shift)
    (i j : Fin s) (n : ℕ) :
    HasSum (fun w : {p : DSTFiniteWordLevels s // p.support ⊆ Finset.range n} =>
      dstPathWeight M shift i j w.val) (dstLevelInverseProduct M (dstConsecutiveLevels shift 0 n) i j) := by
  let levels := dstConsecutiveLevels shift 0 n
  let e := dstCutoffWordsEquiv s n shift
  apply e.hasSum_iff.mp
  refine (dstLevelWords_hasSum M levels (one_lt_mem_dstConsecutiveLevels hShift 0 n) i j).congr_fun ?_
  intro p
  change dstPathWeight M shift i j (e p).val = _
  have hCutoff : dstWordLevelCutoff (e p).val ≤ n :=
    (dstWordLevelCutoff_le_iff (e p).val n).2 (e p).property
  have hWord : dstLevelWordsOfFeed (e p).val levels 0 = p :=
    e.injective (dstCutoffWordsEquiv_feed shift (e p))
  rw [← dstPathWeightAt_eq M shift i j (e p).val hCutoff]
  dsimp only [dstPathWeightAt]
  rw [hWord]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
