import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.BlockInfo

/-! A nonstationary input is given by nonnegative right-consistent
cylinders. Advancing it by k symbols amounts to summing over that prefix. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block

structure Process (p : Law) : Prop where
  start : p [] = 1
  nn : ∀ w, 0 ≤ p w
  right : ∀ w, p (w ++ [false]) + p (w ++ [true]) = p w

def advance (p : Law) (k : ℕ) (v : List Bool) := ∑ x : Word k, p (List.ofFn x ++ v)

variable {p : Law}

theorem advance_zero (p : Law) : advance p 0 = p := by
  funext v
  simp [advance,Word]

theorem advance_add (p : Law) (k m : ℕ) :
    advance p (k+m) = advance (advance p k) m := by
  funext v
  unfold advance
  rw [sum_join (fun w => p (w ++ v)),sum_comm]
  simp

theorem Process.marginal (hp : Process p) (n : ℕ) (w : List Bool) :
    ∑ x : Word n, p (w ++ List.ofFn x) = p w := by
  induction n generalizing w with
  | zero => simp [Word]
  | succ n ih =>
    rw [sum_cons n (fun z => p (w ++ z)),sum_add_distrib]
    simpa using (congrArg₂ (· + ·) (ih (w ++ [false])) (ih (w ++ [true]))).trans (hp.right w)

theorem Process.good (hp : Process p) (n : ℕ) : Good p n :=
  ⟨fun _ => hp.nn _,by simpa using (hp.marginal n []).trans hp.start⟩

theorem Process.move (hp : Process p) (k : ℕ) : Process (advance p k) := by
  constructor
  · simpa [advance] using (hp.good k).2
  · exact fun _ => sum_nonneg fun _ _ => hp.nn _
  · intro w
    unfold advance
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simpa using hp.right (List.ofFn x ++ w)

theorem Process.le_one (hp : Process p) (w : List Bool) : p w ≤ 1 := by
  have hh := single_le_sum (fun x _ => (hp.good w.length).1 x) (mem_univ w.get)
  simpa using hh.trans_eq (hp.good w.length).2

theorem Process.split_pos (hp : Process p) {m n : ℕ} (x : Word m) (z : Word n)
    (h : 0 < p (List.ofFn x ++ List.ofFn z)) :
    0 < p (List.ofFn x) ∧ 0 < advance p m (List.ofFn z) := by
  constructor
  · rw [← hp.marginal n (List.ofFn x)]
    exact h.trans_le (single_le_sum (fun w _ => hp.nn _) (mem_univ z))
  · exact h.trans_le (single_le_sum (fun w _ => hp.nn _) (mem_univ x))

open Lean in
run_cmd do
  for nm in #[``advance_zero,``advance_add,``Process.marginal,``Process.good,``Process.move,
      ``Process.le_one,``Process.split_pos] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Block
end
