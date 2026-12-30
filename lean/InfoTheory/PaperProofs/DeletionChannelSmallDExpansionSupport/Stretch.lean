import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Masks

/-! A weighted sum over all alternative embeddings. Sites count down from the end of the word, so that dropping the next site reduces the remaining horizon by one. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

def factor (a b : ℕ) : ℝ := if a = b then 1 else 1/2

def paths : List ℕ → ℕ → ℝ
  | [], _ => 1
  | _ :: _, 0 => 0
  | a :: l, m+1 => factor a m * paths l m + paths (a::l) m

/-- The discount is (3/4) to the number of sites before the next true deletion. -/
def discount : List ℕ → ℕ → ℝ
  | [], _ => 1
  | a :: l, n => if a+1 = n then 3/4 * discount l a else 1

theorem discount_bounds (l : List ℕ) (n : ℕ) :
    0 < discount l n ∧ discount l n ≤ 1 := by
  induction l generalizing n with
  | nil => simp [discount]
  | cons a l ih =>
    rw [discount]
    split
    · constructor <;> linarith [(ih a).1,(ih a).2]
    norm_num

def barrier (n m : ℕ) (r : ℝ) := if m < n then r else if m = n then 2-r else 2

theorem barrier_bounds (n m : ℕ) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    0 < barrier n m r ∧ barrier n m r ≤ 2 := by
  unfold barrier
  split_ifs <;> constructor <;> linarith

theorem barrier_step (a b : ℕ) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    factor a b * barrier a b r + barrier (a+1) b (3/4*r) / 8 ≤
      barrier (a+1) (b+1) (3/4*r) := by
  have hh := (barrier_bounds (a+1) b (by linarith : 0 < 3/4*r) (by linarith)).2
  rcases lt_trichotomy a b with h | h | h
  · simp only [factor,barrier,ite_eq_right h.ne,ite_eq_right (not_lt.mpr h.le),ite_eq_right h.ne',
      Nat.succ_lt_succ_iff,Nat.succ_inj]
    unfold barrier at hh
    linarith
  · subst b
    simp [factor,barrier]
    linarith
  simp [factor,barrier,h,h.ne',show b < a+1 by omega]
  linarith

open Lean in
run_cmd do
  for nm in #[``discount_bounds,``barrier_bounds,``barrier_step] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
