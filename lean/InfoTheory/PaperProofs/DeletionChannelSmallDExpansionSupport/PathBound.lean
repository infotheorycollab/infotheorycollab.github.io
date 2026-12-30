import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Stretch

/-! Induct over the true and alternative site lists, discounting paths when the alternative has advanced farther than the true embedding. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

theorem paths_bound (l : List ℕ) (n m : ℕ) (hs : l.Pairwise (· > ·)) (hn : ∀ i ∈ l, i < n) :
    paths l m * 16^l.length ≤ 2^n * 8^m * barrier n m (discount l n) := by
  induction l generalizing n m with
  | nil =>
    simp only [paths,List.length_nil,pow_zero,mul_one,discount]
    have he : (1:ℝ) ≤ barrier n m 1 := by unfold barrier; split_ifs <;> norm_num
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))) he
  | cons a l ih =>
    obtain ⟨h,h'⟩ := List.pairwise_cons.mp hs
    have ha := hn a (by simp)
    obtain ⟨hr,hu⟩ := discount_bounds l a
    have hr' : 0 < 3/4 * discount l a := by positivity
    have hu' : 3/4 * discount l a ≤ 1 := by linarith
    have hh (b : ℕ) : paths (a::l) b * 16^(a::l).length ≤
        2^(a+1) * 8^b * barrier (a+1) b (3/4*discount l a) := by
      induction b with
      | zero =>
        rw [paths,zero_mul]
        exact mul_nonneg (by positivity) (barrier_bounds _ _ hr' hu').1.le
      | succ b hb =>
        have hf : 0 ≤ factor a b := by unfold factor; split <;> norm_num
        have ht := mul_le_mul_of_nonneg_left (ih a b h' h) hf
        have hi := mul_le_mul_of_nonneg_left (barrier_step a b hr hu)
          (by positivity : (0:ℝ) ≤ 2^a * 8^b)
        rw [paths,List.length_cons,pow_succ,pow_succ,pow_succ]
        rw [List.length_cons,pow_succ,pow_succ] at hb
        linarith only [ht,hi,hb]
    refine (hh m).trans ?_
    rw [discount]
    split
    · rename_i he; rw [he]
    rename_i he
    have hb := (barrier_bounds (a+1) m hr' hu').2
    have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show a+1+1 ≤ n by omega)
    rw [pow_succ] at ht
    have hf : (1:ℝ) ≤ barrier n m 1 := by unfold barrier; split_ifs <;> norm_num
    refine le_trans (mul_le_mul_of_nonneg_left hb (by positivity)) ?_
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hf)

open Lean in
run_cmd do
  for nm in #[``paths_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
