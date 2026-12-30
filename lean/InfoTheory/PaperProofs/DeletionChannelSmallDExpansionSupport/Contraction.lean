import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Normalization

/-! The normalized update contracts by at least a factor of two in the quadratic norm. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
theorem rms_sub (f g : α → ℂ) :
    rms (fun i => f i - g i) ≤ rms f + rms g := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (show rms (fun i => f i + (-1:ℂ) * g i) ≤ rms f + rms g by
      refine (rms_add f (fun i => (-1:ℂ) * g i)).trans ?_
      rw [rms_mul,norm_neg,norm_one,one_mul])

variable {K : α → α → ℂ} (h : energy K ≤ (1/32:ℝ)^2)
include h

theorem multiplier_diff (f g : α → ℂ) :
    ‖multiplier K f - multiplier K g‖ ≤ 1/32 * rms (fun i => f i - g i) := by
  rw [multiplier,multiplier,add_sub_add_left_eq_sub,← uniform_diff,← action_diff]
  exact (uniform_le _).trans (action_le h _)

theorem contraction {f g : α → ℂ} (hf : rms f ≤ 2) (hg : rms g ≤ 2) :
    rms (fun i => advance K f i - advance K g i) ≤ 1/2 * rms (fun i => f i - g i) := by
  have he (i : α) :
      multiplier K f * (advance K f i - advance K g i) =
      action K (fun j => f j - g j) i -
        (multiplier K f - multiplier K g) * advance K g i := by
    rw [action_diff,mul_sub,advance_eq h hf,sub_mul,advance_eq h hg]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < ‖multiplier K f‖ by linarith [multiplier_lower h hf])
  rw [← rms_mul]
  simp only [he]
  refine (rms_sub _ (fun i => (multiplier K f - multiplier K g) * advance K g i)).trans ?_
  rw [rms_mul]
  have hd := rms_nonneg (fun i => f i - g i)
  linarith only [action_le h (fun i => f i - g i),hd,
    mul_le_mul (multiplier_diff h f g) (advance_bound h hg)
      (rms_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_right (multiplier_lower h hf) hd]

open Lean in
run_cmd do
  for nm in #[``rms_sub,``multiplier_diff,``contraction] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
