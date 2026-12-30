import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Variation

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
variable {n m : ℕ}

def digit (l : List Bool) (i : ℕ) : Bool := l[i]?.getD false

theorem digit_ofFn (w : Word n) (i : ℕ) : digit (List.ofFn w) i = bit w i := by
  unfold digit bit
  by_cases hi : i < n
  · rw [dif_pos hi,List.getElem?_eq_getElem (by simpa using hi)]
    simp
  rw [dif_neg hi,List.getElem?_eq_none (by simpa using le_of_not_gt hi)]
  rfl

noncomputable def gap (x y : Bool) : ℝ := if x = y then 0 else 1

theorem gap_bound (x y : Bool) : gap x y ∈ Set.Icc (0:ℝ) 1 := by
  unfold gap
  split <;> constructor <;> norm_num

theorem gap_triangle (x y z : Bool) : gap x y ≤ gap x z + gap y z := by
  unfold gap
  cases x <;> cases y <;> cases z <;> norm_num

noncomputable def window (l : List Bool) (b : Bool) (D k : ℕ) :=
  ∑ j ∈ Finset.range D, gap b (digit l (k+j))

noncomputable def localError (l : List Bool) (D k : ℕ) := window l (digit l k) D k

theorem smooth (l : List Bool) (b : Bool) (D k : ℕ) :
    D * gap b (digit l k) ≤ window l b D k + localError l D k := by
  have h := Finset.sum_le_sum (s := Finset.range D) (fun j _ => gap_triangle b (digit l k) (digit l (k+j)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_add_distrib] at h
  exact h

theorem window_step (l : List Bool) (b : Bool) (D k : ℕ) :
    window l b D k - window l b D (k+1) = gap b (digit l k) - gap b (digit l (k+D)) := by
  unfold window
  rw [← Finset.sum_sub_distrib]
  simp only [Nat.add_right_comm k 1, Nat.add_assoc]
  simpa using Finset.sum_range_sub' (fun i => gap b (digit l (k+i))) D

theorem window_move (l : List Bool) (b : Bool) (D k r : ℕ) :
    window l b D k ≤ window l b D r + |(k:ℝ)-r| := by
  have h (i j : ℕ) (hi : i ≤ j) :
      |window l b D i - window l b D j| ≤ (j:ℝ)-i := by
    induction j, hi using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Nat.cast_succ]
      obtain ⟨ha,hb⟩ := abs_le.mp ih
      rw [abs_le]
      constructor <;> linarith [window_step l b D j,(gap_bound b (digit l j)).1,
        (gap_bound b (digit l j)).2,(gap_bound b (digit l (j+D))).1,(gap_bound b (digit l (j+D))).2]
  rcases le_total k r with he|he
  · linarith [(abs_le.mp (h _ _ he)).2,neg_le_abs ((k:ℝ)-r)]
  linarith [(abs_le.mp (h _ _ he)).1,le_abs_self ((k:ℝ)-r)]

run_cmd do
  for result in #[``digit_ofFn, ``gap_bound, ``gap_triangle, ``smooth, ``window_step, ``window_move] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
