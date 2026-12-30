import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStack

/-! Exact replacement sensitivity of the final dictionary of a finite
stack. Applies both to capped depths and to terminal transition rows. -/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The dictionary produced by inserting the stack strings in order. -/
def dstStackFold {s : ℕ} (D : Finset (List (Fin s))) (stack : List (ℕ → Fin s)) :
    Finset (List (Fin s)) := stack.foldl dstInsert D

private theorem dstStackFold_one_missing {s : ℕ} {D₁ D₂ : Finset (List (Fin s))}
    (hSub : D₁ ⊆ D₂) (hCard : (D₂ \ D₁).card ≤ 1) (stack : List (ℕ → Fin s)) :
    dstStackFold D₁ stack ⊆ dstStackFold D₂ stack ∧
      (dstStackFold D₂ stack \ dstStackFold D₁ stack).card ≤ 1 := by
  induction stack generalizing D₁ D₂ with
  | nil => exact ⟨hSub, hCard⟩
  | cons x rest ih =>
    have h := dstInsert_preserves_one_missing hSub hCard x
    exact ih h.1 h.2

private theorem dstStackFold_skip_sub {s : ℕ} (D : Finset (List (Fin s)))
    (x : ℕ → Fin s) (rest : List (ℕ → Fin s)) :
    dstStackFold D rest ⊆ dstStackFold (dstInsert D x) rest ∧
      (dstStackFold (dstInsert D x) rest \ dstStackFold D rest).card ≤ 1 := by
  refine dstStackFold_one_missing (Finset.subset_insert _ _) ?_ rest
  have hSub : dstInsert D x \ D ⊆ {stringPrefix x (dstInsertDepth D x)} := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hin, hout⟩
    exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp hin).resolve_right hout)
  exact (Finset.card_le_card hSub).trans (by simp)

private theorem dstStat_one_missing {s : ℕ} {D₁ D₂ : Finset (List (Fin s))}
    (hSub : D₁ ⊆ D₂) (hCard : (D₂ \ D₁).card ≤ 1)
    (f : List (Fin s) → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hf : ∀ w, 0 ≤ f w ∧ f w ≤ R) :
    |(∑ w ∈ D₂, f w) - ∑ w ∈ D₁, f w| ≤ R := by
  have hRew : (∑ w ∈ D₂, f w) - ∑ w ∈ D₁, f w = ∑ w ∈ D₂ \ D₁, f w := by
    have h := Finset.sum_sdiff hSub (f := f)
    linarith only [h]
  rw [hRew, abs_of_nonneg (Finset.sum_nonneg fun w _ => (hf w).1)]
  calc
    _ ≤ ∑ w ∈ D₂ \ D₁, R := Finset.sum_le_sum fun w _ => (hf w).2
    _ = ((D₂ \ D₁).card : ℝ) * R := by simp
    _ ≤ R := mul_le_of_le_one_left hR (by exact_mod_cast hCard)

/-- Replacing a single string changes any bounded nonnegative node
statistic by at most twice its single-node bound. -/
theorem dstStack_stat_replace {s : ℕ} (before after : List (ℕ → Fin s))
    (x y : ℕ → Fin s) (f : List (Fin s) → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ R) :
    |(∑ w ∈ dstStackFold ∅ (before ++ x :: after), f w) -
      ∑ w ∈ dstStackFold ∅ (before ++ y :: after), f w| ≤ 2 * R := by
  let D := dstStackFold ∅ before
  let E := dstStackFold D after
  let Dx := dstStackFold (dstInsert D x) after
  let Dy := dstStackFold (dstInsert D y) after
  have hx := dstStackFold_skip_sub D x after
  have hy := dstStackFold_skip_sub D y after
  have hxStat : |(∑ w ∈ Dx, f w) - ∑ w ∈ E, f w| ≤ R :=
    dstStat_one_missing hx.1 hx.2 f hR hf
  have hyStat : |(∑ w ∈ Dy, f w) - ∑ w ∈ E, f w| ≤ R :=
    dstStat_one_missing hy.1 hy.2 f hR hf
  have hTri := abs_sub_le (∑ w ∈ Dx, f w) (∑ w ∈ E, f w) (∑ w ∈ Dy, f w)
  rw [abs_sub_comm (∑ w ∈ E, f w)] at hTri
  have hBound := hTri.trans (add_le_add hxStat hyStat)
  simpa [Dx, Dy, D, dstStackFold, List.foldl_append, List.foldl_cons, two_mul] using hBound

/-- The capped total depth satisfies the `2R` replacement bound. -/
theorem dstStack_cappedDepth_replace {s : ℕ} (before after : List (ℕ → Fin s))
    (x y : ℕ → Fin s) (R : ℕ) :
    |(∑ w ∈ dstStackFold ∅ (before ++ x :: after), ((min R w.length : ℕ) : ℝ)) -
      ∑ w ∈ dstStackFold ∅ (before ++ y :: after), ((min R w.length : ℕ) : ℝ)| ≤ 2 * (R : ℝ) :=
  dstStack_stat_replace before after x y (fun w => (min R w.length : ℕ))
    (by positivity) (fun _ => ⟨by positivity, by exact_mod_cast min_le_left _ _⟩)

/-- Each coordinate of the sum of transition rows at terminal letters
satisfies the replacement bound two. -/
theorem dstStack_transitionStat_replace {s : ℕ} (M : PosMarkov s)
    (before after : List (ℕ → Fin s)) (x y : ℕ → Fin s) (j : Fin s) :
    |(∑ w ∈ dstStackFold ∅ (before ++ x :: after),
        (w.getLast?).elim 0 (fun i => M.P i j)) -
      ∑ w ∈ dstStackFold ∅ (before ++ y :: after),
        (w.getLast?).elim 0 (fun i => M.P i j)| ≤ 2 := by
  have hStat (w : List (Fin s)) : 0 ≤ (w.getLast?).elim 0 (fun i => M.P i j) ∧
      (w.getLast?).elim 0 (fun i => M.P i j) ≤ 1 := by
    cases w.getLast? with
    | none => simp
    | some i => exact ⟨(M.pos i j).le, (M.P_lt_one i j).le⟩
  simpa only [mul_one] using dstStack_stat_replace before after x y _ zero_le_one hStat

end InfoTheory.PaperProofs.MarkovLz78Oscillations
