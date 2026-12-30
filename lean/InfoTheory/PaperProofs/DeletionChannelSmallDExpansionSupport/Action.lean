import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Rms

/-! Contraction bounds from the mean squared deviation of a kernel from the constant one. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α]

def action (K : α → α → ℂ) (f : α → ℂ) (i : α) := uniform (fun j => K i j * f j)
def energy (K : α → α → ℂ) := (∑ i, rms (K i)^2) / Fintype.card α

theorem uniform_diff (f g : α → ℂ) :
    uniform (fun i => f i - g i) = uniform f - uniform g := by
  simp only [uniform,sum_sub_distrib,sub_div]

theorem action_diff (K : α → α → ℂ) (f g : α → ℂ) :
    action K (fun i => f i - g i) = fun i => action K f i - action K g i := by
  funext i
  simp only [action,mul_sub,uniform_diff]

theorem pairing_le (f g : α → ℂ) :
    ‖uniform (fun i => f i * g i)‖ ≤ rms f * rms g := by
  rw [uniform,norm_div,Complex.norm_natCast,rms,rms,div_mul_div_comm,
    mul_self_sqrt (by positivity)]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ _ _

theorem action_le {K : α → α → ℂ} (h : energy K ≤ (1/32:ℝ)^2) (f : α → ℂ) :
    rms (action K f) ≤ 1/32 * rms f := by
  have he := rms_nonneg f
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [rms_sq,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  rw [energy,div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (pairing_le (K i) f) 2

open Lean in
run_cmd do
  for nm in #[``uniform_diff,``action_diff,``pairing_le,``action_le] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
