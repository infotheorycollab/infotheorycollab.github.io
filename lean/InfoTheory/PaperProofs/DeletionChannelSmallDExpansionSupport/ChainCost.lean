import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Segments

/-! The sum of all single-block log counts, plus the excess on each
adjacent pair. Cutting the chain loses at most one pair excess. -/
noncomputable section
open Finset Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

def F (x y : Blocks) (a q : ℕ) :=
  log (subseqCount (segment x a q) (segment y a q) : ℝ)

def gain (x y : Blocks) (a : ℕ) := F x y a 2 - F x y a 1 - F x y (a+1) 1

def chain (x y : Blocks) (a q : ℕ) :=
  (∑ i ∈ range q, F x y (a+i) 1) + ∑ i ∈ range (q-1), gain x y (a+i)

variable {x y : Blocks} {L a q m n : ℕ}

theorem F_zero (x y : Blocks) (a : ℕ) : F x y a 0 = 0 := by
  simp [F,segment,count_empty]

theorem Valid.bounds (h : Valid x y L a q) :
    0 ≤ F x y a q ∧ F x y a q ≤ q * (L:ℝ) * log 2 := by
  have hp : (1:ℝ) ≤ subseqCount (segment x a q) (segment y a q) := by
    exact_mod_cast h.count
  refine ⟨log_nonneg hp,?_⟩
  have hh := count_upper (segment x a q) (segment y a q)
  rw [h.length] at hh
  rw [← Nat.cast_mul,← log_pow]
  exact log_le_log (by linarith) (by exact_mod_cast hh)

theorem Valid.super (h : Valid x y L a (m+n)) :
    F x y a m + F x y (a+m) n ≤ F x y a (m+n) := by
  have hp := (h.prefix (by omega : m ≤ m+n)).count
  have hq := (h.slice (le_refl (m+n))).count
  unfold F
  rw [← log_mul (by positivity) (by positivity),segment_join,segment_join]
  apply log_le_log (by positivity)
  exact_mod_cast count_join _ _ _ _

theorem Valid.gain_bounds (h : Valid x y L a 2) :
    0 ≤ gain x y a ∧ gain x y a ≤ 2 * L * log 2 := by
  have hh := Valid.super (m := 1) (n := 1) h
  have hl := (h.prefix (by omega : 1 ≤ 2)).bounds.1
  have hr := (h.slice (by omega : 1+1 ≤ 2)).bounds.1
  have hu := h.bounds.2
  norm_num at hu hh
  unfold gain
  constructor <;> linarith

theorem chain_split (x y : Blocks) (a m n : ℕ) :
    chain x y a (m+1+(n+1)) =
      chain x y a (m+1) + chain x y (a+(m+1)) (n+1) + gain x y (a+m) := by
  unfold chain
  rw [show m+1+(n+1)-1 = m+1+n by omega,sum_range_add,sum_range_add _ (m+1) n]
  simp only [Nat.add_sub_cancel,Nat.add_assoc]
  rw [sum_range_succ (fun i => gain x y (a+i))]
  ring

open Lean in
run_cmd do
  for nm in #[``F_zero,``Valid.bounds,``Valid.super,``Valid.gain_bounds,``chain_split] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
end
