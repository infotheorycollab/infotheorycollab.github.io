import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Action

/-! Normalize each iterate by its mean. The denominators stay uniformly separated from zero on the complex ball. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α] [Nonempty α]

def multiplier (K : α → α → ℂ) (f : α → ℂ) := 1 + uniform (action K f)
def advance (K : α → α → ℂ) (f : α → ℂ) (i : α) := (1 + action K f i) / multiplier K f

variable {K : α → α → ℂ} (h : energy K ≤ (1/32:ℝ)^2)
include h

theorem multiplier_close {f : α → ℂ} (hf : rms f ≤ 2) :
    ‖multiplier K f - 1‖ ≤ 1/16 := by
  rw [multiplier,add_sub_cancel_left]
  exact (uniform_le _).trans ((action_le h f).trans (by linarith))

theorem multiplier_lower {f : α → ℂ} (hf : rms f ≤ 2) :
    15/16 ≤ ‖multiplier K f‖ := by
  have hh := norm_sub_norm_le (1:ℂ) (multiplier K f)
  rw [norm_one,norm_sub_rev] at hh
  linarith [multiplier_close h hf]

theorem multiplier_ne {f : α → ℂ} (hf : rms f ≤ 2) : multiplier K f ≠ 0 :=
  norm_pos_iff.mp (by linarith [multiplier_lower h hf])

theorem advance_eq {f : α → ℂ} (hf : rms f ≤ 2) (i : α) :
    multiplier K f * advance K f i = 1 + action K f i := by
  rw [advance,mul_div_cancel₀ _ (multiplier_ne h hf)]

theorem advance_bound {f : α → ℂ} (hf : rms f ≤ 2) : rms (advance K f) ≤ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < ‖multiplier K f‖ by linarith [multiplier_lower h hf])
  rw [← rms_mul]
  simp only [advance_eq h hf]
  refine (rms_add (fun _ => 1) (action K f)).trans ?_
  rw [rms_one]
  linarith [action_le h f,multiplier_lower h hf]

open Lean in
run_cmd do
  for nm in #[``multiplier_close,``multiplier_lower,``multiplier_ne,``advance_eq,``advance_bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
