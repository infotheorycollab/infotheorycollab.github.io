import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Contraction

/-! Quantitative convergence of the normalized power iteration in every coordinate. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α] [Nonempty α]

def iter (K : α → α → ℂ) : ℕ → α → ℂ
  | 0 => fun _ => 1
  | n+1 => advance K (iter K n)

theorem coord_bound (f : α → ℂ) (i : α) : ‖f i‖ ≤ rms f * √(Fintype.card α) := by
  rw [rms,div_mul_cancel₀ _ (by positivity)]
  exact le_sqrt_of_sq_le (single_le_sum (f := fun j => ‖f j‖^2) (fun _ _ => sq_nonneg _)
    (mem_univ i))

variable {K : α → α → ℂ} (h : energy K ≤ (1/32:ℝ)^2)
include h

theorem iter_bound (n : ℕ) : rms (iter K n) ≤ 2 := by
  induction n with
  | zero => rw [iter,rms_one]; norm_num
  | succ n ih => exact advance_bound h ih

theorem iter_diff (n : ℕ) :
    rms (fun i => iter K (n+1) i - iter K n i) ≤ 4 * (1/2:ℝ)^n := by
  induction n with
  | zero =>
    refine (rms_sub _ _).trans ?_
    linarith [iter_bound h 1,iter_bound h 0]
  | succ n ih =>
    refine (contraction h (iter_bound h (n+1)) (iter_bound h n)).trans ?_
    rw [pow_succ]
    linarith

theorem coord_diff (i : α) (n : ℕ) :
    ‖iter K (n+1) i - iter K n i‖ ≤
      (4 * √(Fintype.card α)) * (1/2:ℝ)^n := by
  refine (coord_bound (fun j => iter K (n+1) j - iter K n j) i).trans ?_
  rw [mul_right_comm 4]
  exact mul_le_mul_of_nonneg_right (iter_diff h n) (by positivity)

open Lean in
run_cmd do
  for nm in #[``coord_bound,``iter_bound,``iter_diff,``coord_diff] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
