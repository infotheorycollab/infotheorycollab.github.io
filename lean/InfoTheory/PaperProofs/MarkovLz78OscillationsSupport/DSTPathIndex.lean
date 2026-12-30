import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTOrderedPathWeights
import Mathlib.Data.Finsupp.Defs

/-! Indexing finite level-word tuples by finitely supported assignments.
A level beyond a path's support contributes the empty word. -/

noncomputable section

open Finset

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

scoped instance dstEmptyWordZero (s : ℕ) : Zero (List (Fin s)) := ⟨[]⟩

/-- An assignment of words to the levels, all but finitely many of them empty. -/
abbrev DSTFiniteWordLevels (s : ℕ) := ℕ →₀ List (Fin s)

/-- The first cutoff after all the occupied levels. -/
def dstWordLevelCutoff {s : ℕ} (w : DSTFiniteWordLevels s) : ℕ := w.support.sup Nat.succ

theorem dstWordLevel_support_subset_cutoff {s : ℕ} (w : DSTFiniteWordLevels s) :
    w.support ⊆ Finset.range (dstWordLevelCutoff w) := by
  intro l hl
  exact Finset.mem_range.mpr (Nat.lt_of_succ_le (Finset.le_sup (f := Nat.succ) hl))

theorem dstWordLevel_empty_after_cutoff {s : ℕ} (w : DSTFiniteWordLevels s) {l : ℕ}
    (hl : dstWordLevelCutoff w ≤ l) : w l = ([] : List (Fin s)) := by
  apply Finsupp.notMem_support_iff.mp
  intro hw
  exact (Nat.not_lt_of_ge hl) (Finset.mem_range.mp (dstWordLevel_support_subset_cutoff w hw))

/-- Index a fixed sequence of graded words by its finite set of levels. -/
def dstLevelWordsEquiv (s : ℕ) (levels : List ℝ) :
    DSTLevelWords s levels ≃ (Fin levels.length → List (Fin s)) := by
  induction levels with
  | nil =>
    change Unit ≃ (Fin 0 → List (Fin s))
    exact ⟨fun _ => Fin.elim0, fun _ => (), by intro u; cases u; rfl,
      by intro w; funext i; exact i.elim0⟩
  | cons a levels ih =>
    change (List (Fin s) × DSTLevelWords s levels) ≃ (Fin (levels.length + 1) → List (Fin s))
    exact (Equiv.prodCongr (Equiv.refl _) ih).trans (Fin.consEquiv (fun _ => List (Fin s)))

private def dstPadLevelWords {s n : ℕ} (w : Fin n → List (Fin s)) : DSTFiniteWordLevels s :=
  Finsupp.onFinset (Finset.range n) (fun l => if hl : l < n then w ⟨l, hl⟩ else 0) (by
    intro l hl
    by_cases h : l < n
    · exact Finset.mem_range.mpr h
    · exact (hl (dite_eq_right h)).elim)

/-- Extending a finite tuple by empty words identifies it with the
finitely supported level assignments below the cutoff. -/
def dstLevelPrefixEquiv (s n : ℕ) :
    (Fin n → List (Fin s)) ≃ {w : DSTFiniteWordLevels s // w.support ⊆ Finset.range n} where
  toFun w := ⟨dstPadLevelWords w, Finsupp.support_onFinset_subset⟩
  invFun w l := w.val l.val
  left_inv w := by
    funext l
    simp only [dstPadLevelWords, Finsupp.onFinset_apply, dite_eq_left l.isLt]
  right_inv w := by
    apply Subtype.ext
    ext l
    by_cases hl : l < n
    · simp only [dstPadLevelWords, Finsupp.onFinset_apply, dite_eq_left hl]
    · have hOutside : l ∉ w.val.support := fun hm => hl (Finset.mem_range.mp (w.property hm))
      have hEmpty := Finsupp.notMem_support_iff.mp hOutside
      simp only [dstPadLevelWords, Finsupp.onFinset_apply, dite_eq_right hl, hEmpty]

/-- Read the prescribed words at consecutive levels of a finite grade list. -/
def dstLevelWordsOfFeed {s : ℕ} (feed : ℕ → List (Fin s)) :
    (levels : List ℝ) → ℕ → DSTLevelWords s levels
  | [], _ => ()
  | _ :: levels, k => (feed k, dstLevelWordsOfFeed feed levels (k + 1))

theorem dstLevelWordsEquiv_ofFeed {s : ℕ} (feed : ℕ → List (Fin s)) (levels : List ℝ) :
    ∀ k (l : Fin levels.length), dstLevelWordsEquiv s levels (dstLevelWordsOfFeed feed levels k) l =
      feed (k + l.val) := by
  induction levels with
  | nil => intro k l; exact l.elim0
  | cons a levels ih =>
    intro k l
    change Fin.cons (α := fun _ : Fin (levels.length + 1) => List (Fin s)) (feed k)
      (dstLevelWordsEquiv s levels (dstLevelWordsOfFeed feed levels (k + 1))) l = feed (k + l.val)
    refine Fin.cases ?_ (fun i => ?_) l
    · rw [Fin.cons_zero, Fin.val_zero, Nat.add_zero]
    · rw [Fin.cons_succ, ih, Fin.val_succ]
      congr 1
      omega

/-- Join level assignments along adjacent lists of grades. -/
def dstLevelWordsAppend {s : ℕ} : {left right : List ℝ} →
    DSTLevelWords s left → DSTLevelWords s right → DSTLevelWords s (left ++ right)
  | [], _, _, y => y
  | _ :: _, _, x, y => (x.1, dstLevelWordsAppend x.2 y)

theorem dstLevelWordsOfFeed_append {s : ℕ} (feed : ℕ → List (Fin s)) (left right : List ℝ) :
    ∀ k, dstLevelWordsOfFeed feed (left ++ right) k =
      dstLevelWordsAppend (dstLevelWordsOfFeed feed left k)
        (dstLevelWordsOfFeed feed right (k + left.length)) := by
  induction left with
  | nil => intro k; simp [dstLevelWordsAppend]
  | cons a left ih =>
    intro k
    simp only [List.cons_append, List.length_cons, dstLevelWordsOfFeed, dstLevelWordsAppend]
    rw [ih (k + 1)]
    rw [show k + 1 + left.length = k + (left.length + 1) by omega]

theorem dstLevelWordsEnd_append {s : ℕ} (left right : List ℝ) :
    ∀ (i : Fin s) (x : DSTLevelWords s left) (y : DSTLevelWords s right),
      dstLevelWordsEnd i (dstLevelWordsAppend x y) = dstLevelWordsEnd (dstLevelWordsEnd i x) y := by
  induction left with
  | nil => intro i x y; rfl
  | cons _ left ih => intro i x y; exact ih (x.1.getLastD i) x.2 y

theorem dstLevelWordsWeight_append {s : ℕ} (M : PosMarkov s) (left right : List ℝ) :
    ∀ (i : Fin s) (x : DSTLevelWords s left) (y : DSTLevelWords s right),
      dstLevelWordsWeight M i (dstLevelWordsAppend x y) =
        dstLevelWordsWeight M i x * dstLevelWordsWeight M (dstLevelWordsEnd i x) y := by
  induction left with
  | nil => intro i x y; simp [dstLevelWordsAppend, dstLevelWordsWeight, dstLevelWordsEnd]
  | cons a left ih =>
    intro i x y
    change transitionPathProduct M i x.1 ^ a *
        dstLevelWordsWeight M (x.1.getLastD i) (dstLevelWordsAppend x.2 y) =
      (transitionPathProduct M i x.1 ^ a * dstLevelWordsWeight M (x.1.getLastD i) x.2) *
        dstLevelWordsWeight M (dstLevelWordsEnd (x.1.getLastD i) x.2) y
    rw [ih, mul_assoc]

theorem dstLevelWordsOfFeed_empty {s : ℕ} (M : PosMarkov s) (feed : ℕ → List (Fin s))
    (levels : List ℝ) :
    ∀ (i : Fin s) (k : ℕ), (∀ l ≥ k, feed l = []) →
      dstLevelWordsEnd i (dstLevelWordsOfFeed feed levels k) = i ∧
      dstLevelWordsWeight M i (dstLevelWordsOfFeed feed levels k) = 1 := by
  induction levels with
  | nil => intro i k h; exact ⟨rfl, rfl⟩
  | cons a levels ih =>
    intro i k h
    obtain ⟨hEnd, hWeight⟩ := ih i (k + 1) (fun l hl => h l (Nat.le_succ k |>.trans hl))
    simp only [dstLevelWordsOfFeed, dstLevelWordsEnd, dstLevelWordsWeight, h k le_rfl,
      List.getLastD_nil, transitionPathProduct, Real.one_rpow, one_mul]
    exact ⟨hEnd, hWeight⟩

end InfoTheory.PaperProofs.MarkovLz78Oscillations
