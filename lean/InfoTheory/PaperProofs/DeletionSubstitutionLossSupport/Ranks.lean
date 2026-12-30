import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Smoothing
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Conditional

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real
variable {n m : ℕ}

def rank (u : Word n) (i : ℕ) := ∑ j ∈ Finset.range i, if bit u j then 1 else 0

theorem rank_end (u : Word n) : rank u n = count u := by
  rw [rank,Bridge.count_sum,← Fin.sum_univ_eq_sum_range]
  simp [bit]

theorem rank_left (u : Word n) (v : Word m) {i : ℕ} (hi : i ≤ n) :
    rank (Fin.append u v) i = rank u i := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [bit_left u v ((Finset.mem_range.mp hj).trans_le hi)]

theorem rank_sum (u : Word n) (g : ℕ → ℝ) :
    ∑ i, (if u i then g (rank u i.val) else 0) = ∑ j ∈ Finset.range (count u), g j := by
  induction n with
  | zero => simp [count,survivors]
  | succ n ih =>
    obtain ⟨⟨l,r⟩,rfl⟩ := (Fin.appendEquiv (α := Bool) n 1).surjective u
    rw [show Fin.appendEquiv n 1 (l,r) = Fin.append l r by rfl,Fin.sum_univ_add,count_append]
    have he (i : Fin n) : rank (Fin.append l r) i.val = rank l i.val :=
      rank_left _ _ i.isLt.le
    have hh : count r = if r 0 then 1 else 0 := by rw [Bridge.count_sum,Fin.sum_univ_one]
    simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,he,ih,
      Fin.sum_univ_one,Fin.val_natAdd,Fin.val_zero,Nat.add_zero,rank_left l r le_rfl,rank_end,hh]
    cases h : r 0 <;> simp [Finset.sum_range_succ]

theorem digit_append (l r : List Bool) (j : ℕ) :
    digit (l++r) (l.length+j) = digit r j := by
  simp [digit,List.getElem?_append_right]

theorem window_append (l r : List Bool) (b : Bool) (D : ℕ) :
    window (l++r) b D l.length = window r b D 0 := by
  simp [window,digit_append]

theorem local_insert (l r : List Bool) (b : Bool) (D : ℕ) :
    localError (l++(b::r)) D l.length = window (b::r) b D 0 := by
  unfold localError
  have h : digit (l++(b::r)) l.length = b := by
    simpa [digit] using digit_append l (b::r) 0
  rw [h,window_append]

theorem window_insert (l r : List Bool) (b : Bool) (D k : ℕ) :
    window (l++r) b D k ≤ localError (l++(b::r)) D l.length + 1 + |(k:ℝ)-l.length| := by
  apply le_trans (window_move _ _ _ _ l.length)
  rw [window_append,local_insert]
  apply add_le_add_left
  have he : window r b D 0 = window (b::r) b D 1 := by
    simp [window,digit, Nat.add_comm 1]
  rw [he]
  have h := window_move (b::r) b D 1 0
  simpa using h

run_cmd do
  for result in #[``rank_end, ``rank_left, ``rank_sum, ``digit_append, ``window_append, ``local_insert, ``window_insert] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
