import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.ExactChain

/-! A cut changes the local sum by precisely one pair term. Bound the
total discrepancy by isolating every unsafe block with two cuts. -/
noncomputable section
open Real Finset
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

def flags (x y : Blocks) (L a q : ℕ) : ℝ :=
  ∑ i ∈ range q, if Unsafe x y L (a+i) then (1:ℝ) else 0

def gap (x y : Blocks) (a m n : ℕ) :=
  F x y a (m+n) - F x y a m - F x y (a+m) n

def err (x y : Blocks) (a q : ℕ) := |F x y a q - chain x y a q|

variable {x y : Blocks} {L a q m n : ℕ} {C : ℝ}

theorem flags_join (x y : Blocks) (L a m n : ℕ) :
    flags x y L a (m+n) = flags x y L a m + flags x y L (a+m) n := by
  unfold flags
  rw [sum_range_add]
  simp only [Nat.add_assoc]

theorem Valid.chain_cut (h : Valid x y L a (m+n)) :
    0 ≤ chain x y a (m+n) - chain x y a m - chain x y (a+m) n ∧
    chain x y a (m+n) - chain x y a m - chain x y (a+m) n ≤ 2 * L * log 2 := by
  have hz := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  cases m with
  | zero => simp [chain]; positivity
  | succ m =>
    cases n with
    | zero => simp [chain]; positivity
    | succ n =>
      have hh := (h.slice (by omega : m+2 ≤ m+1+(n+1))).gain_bounds
      rw [chain_split]
      constructor <;> linarith

theorem Valid.cut (h : Valid x y L a (m+n)) (hc : 2 * L * log 2 ≤ C)
    (hg : gap x y a m n ≤ C) :
    err x y a (m+n) ≤ err x y a m + err x y (a+m) n + C := by
  have ht := h.super
  obtain ⟨ha,hb⟩ := h.chain_cut
  unfold gap at hg
  unfold err
  apply abs_le.mpr
  constructor
  · linarith [neg_le_abs (F x y a m - chain x y a m),
      neg_le_abs (F x y (a+m) n - chain x y (a+m) n)]
  · linarith [le_abs_self (F x y a m - chain x y a m),
      le_abs_self (F x y (a+m) n - chain x y (a+m) n)]

theorem Valid.err_le (h : Valid x y L a q) (hl : 1000 ≤ L)
    (hc : 2 * L * log 2 ≤ C)
    (hg : ∀ i m n, i+m+n ≤ q → gap x y (a+i) m n ≤ C) :
    err x y a q ≤ 2 * C * flags x y L a q := by
  induction q using Nat.strong_induction_on generalizing a with
  | ind q ih =>
    by_cases ht : ∀ i < q, ¬ Unsafe x y L (a+i)
    · have hz : 0 ≤ flags x y L a q := sum_nonneg fun _ _ => by split <;> norm_num
      have hp : 0 ≤ C := le_trans (by have := log_nonneg (by norm_num : (1:ℝ) ≤ 2); positivity) hc
      rw [err,h.exact_chain hl ht,sub_self,abs_zero]
      positivity
    push Not at ht
    obtain ⟨i,hi,hbad⟩ := ht
    let k := q-(i+1)
    have hk : i+(1+k) = q := by unfold k; omega
    have h₁ := h.prefix hi.le
    have h₂ := h.slice hk.le
    have h₃ := h.slice (m := i+1) (n := k) (by omega)
    have hb := ih i hi h₁ (fun j m n hj => hg _ _ _ (by omega))
    have hd := ih k (by omega) h₃ (by
      intro j m n hj
      rw [Nat.add_assoc]
      exact hg _ _ _ (by omega))
    have he := h₂.cut (m := 1) (n := k) hc (hg i 1 k (by omega))
    rw [show err x y (a+i) 1 = 0 by simp [err,chain],Nat.add_assoc a i 1] at he
    have hf := (h.prefix hk.le).cut hc (hg 0 i (1+k) (by omega))
    rw [← hk,flags_join,flags_join,show flags x y L (a+i) 1 = 1 by rw [flags,sum_range_one,Nat.add_zero,ite_eq_left hbad],
      Nat.add_assoc a i 1]
    linarith

open Lean in
run_cmd do
  for nm in #[``flags_join,``Valid.chain_cut,``Valid.cut,``Valid.err_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
end
