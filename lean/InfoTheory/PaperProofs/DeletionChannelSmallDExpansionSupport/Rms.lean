import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.NormP

/-! The normalized quadratic norm on a finite alphabet and the uniform complex average. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α]

def rms (f : α → ℂ) := √(∑ i, ‖f i‖^2) / √(Fintype.card α)
def uniform (f : α → ℂ) := (∑ i, f i) / (Fintype.card α : ℂ)

theorem rms_nonneg (f : α → ℂ) : 0 ≤ rms f := by unfold rms; positivity

theorem rms_sq (f : α → ℂ) :
    rms f ^ 2 = (∑ i, ‖f i‖^2) / Fintype.card α := by
  rw [rms,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]

theorem uniform_le [Nonempty α] (f : α → ℂ) : ‖uniform f‖ ≤ rms f := by
  rw [uniform,norm_div,Complex.norm_natCast,rms,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖f i‖) (fun _ => 1)
  simp only [mul_one,one_pow,sum_const,card_univ,nsmul_eq_mul] at hh
  refine (mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans hh) (by positivity)).trans ?_
  rw [mul_assoc,Real.mul_self_sqrt (by positivity)]

theorem rms_one [Nonempty α] : rms (fun _ : α => 1) = 1 := by
  simp [rms]

theorem rms_mul (c : ℂ) (f : α → ℂ) : rms (fun i => c*f i) = ‖c‖ * rms f := by
  simp only [rms,norm_mul,mul_pow,← mul_sum]
  rw [sqrt_mul (by positivity),sqrt_sq (norm_nonneg _),mul_div_assoc]

theorem rms_add (f g : α → ℂ) :
    rms (fun i => f i + g i) ≤ rms f + rms g := by
  unfold rms
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hh := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖f i‖) (fun i => ‖g i‖)
  refine le_trans (sum_le_sum (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f i) (g i)) 2)) ?_
  simp only [add_sq,sum_add_distrib,mul_assoc,← mul_sum]
  rw [sq_sqrt (by positivity),sq_sqrt (by positivity)]
  linarith

open Lean in
run_cmd do
  for nm in #[``rms_nonneg,``rms_sq,``uniform_le,``rms_one,``rms_mul,``rms_add] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
