import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CutMoment

/-! Aggregate the hidden-boundary moment over all triples of endpoints.
An exponential tilt handles the resulting polynomial factor. -/
noncomputable section
open Real Finset
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align

def potentialCuts (x y : Blocks) (q : ℕ) :=
  ∑ i ∈ range (q+1), ∑ j ∈ range (q+1), ∑ k ∈ range (q+1), exp (gap x y i j k)

theorem pointwise_cost (x y : Blocks) (q L : ℕ) (hl : 1000 ≤ L)
    (h : Valid x y L 0 q) :
    err x y 0 q ≤ 16 * L * flags x y L 0 q +
      2 * q * exp (-8 * L) * potentialCuts x y q := by
  have ht : 0 ≤ potentialCuts x y q := by unfold potentialCuts; positivity
  have hf : flags x y L 0 q ≤ q := by
    calc
      _ ≤ ∑ _i ∈ range q, (1:ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
      _ = _ := by simp
  let C := 8 * (L:ℝ) + exp (-8 * L) * potentialCuts x y q
  have hc : 2 * L * log 2 ≤ C := by
    have hx := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    unfold C
    linarith [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg L),Nat.cast_nonneg (α := ℝ) L,
      mul_nonneg (exp_pos (-8 * L)).le ht]
  have hg (i m n : ℕ) (hi : i+m+n ≤ q) : gap x y (0+i) m n ≤ C := by
    have hh : exp (gap x y i m n) ≤ potentialCuts x y q := by
      unfold potentialCuts
      refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_range.mpr
        (by omega : i < q+1)))
      refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_range.mpr
        (by omega : m < q+1)))
      exact single_le_sum (f := fun k => exp (gap x y i m k)) (fun _ _ => by positivity)
        (mem_range.mpr (by omega : n < q+1))
    have hb := add_one_le_exp (-8*L + gap x y i m n)
    rw [exp_add] at hb
    rw [Nat.zero_add]
    unfold C
    linarith [mul_le_mul_of_nonneg_left hh (exp_pos (-8 * L)).le]
  refine (h.err_le hl hc hg).trans ?_
  unfold C
  linarith [mul_le_mul_of_nonneg_left hf (mul_nonneg (exp_pos (-8*L)).le ht)]

open Lean in
run_cmd do
  for ax in ← collectAxioms ``pointwise_cost do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Align
end
