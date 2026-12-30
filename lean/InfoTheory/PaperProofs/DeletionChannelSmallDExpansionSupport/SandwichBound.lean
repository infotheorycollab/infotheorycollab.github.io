import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Variation

/-! The spectral insertion is bounded by the quadratic probability norm of its kernel. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
theorem action_rms (K : α → α → ℂ) (f : α → ℂ) :
    rms (action K f) ≤ √(energy K) * rms f := by
  have he := rms_nonneg f
  have hk : 0 ≤ energy K := by unfold energy; positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [rms_sq,mul_pow,sq_sqrt hk,energy,div_mul_eq_mul_div,sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (pairing_le (K i) f) 2

theorem sandwich_bound {K : α → α → ℂ} (h : energy K ≤ (1/32:ℝ)^2) (D : α → α → ℂ) :
    ‖sandwich K D‖ ≤ 4 * √(energy D) := by
  have ht : energy (flip K) ≤ (1/32:ℝ)^2 := by rwa [flip_energy]
  refine (pairing_le _ _).trans ?_
  refine (mul_le_mul (limit_bound ht) (action_rms D (limitVector K))
    (rms_nonneg _) (by norm_num)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (limit_bound h) (sqrt_nonneg (energy D))]

omit [Nonempty α] in
theorem sandwich_sub (K D B : α → α → ℂ) :
    sandwich K (fun i j => D i j - B i j) = sandwich K D - sandwich K B := by
  simp only [sandwich,pairing,action,sub_mul,uniform_diff,mul_sub]

open Lean in
run_cmd do
  for nm in #[``action_rms,``sandwich_bound,``sandwich_sub] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
