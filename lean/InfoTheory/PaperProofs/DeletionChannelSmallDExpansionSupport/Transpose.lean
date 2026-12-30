import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.EigenPairing
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealIteration

/-! The transposed kernel has the same distinguished eigenvalue. This supplies the left eigenvector for variation of the pressure. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

variable {α : Type*} [Fintype α] [Nonempty α]

def flip (K : α → α → ℂ) := fun i j => K j i

omit [Nonempty α] in
theorem flip_energy (K : α → α → ℂ) : energy (flip K) = energy K := by
  simp only [energy,flip,rms_sq,← sum_div]
  rw [sum_comm]

omit [Nonempty α] in
theorem dual_pairing (K : α → α → ℂ) (f g : α → ℂ) :
    pairing f (action K g) = pairing (action (flip K) f) g := by
  simp only [pairing,uniform,action,flip,← mul_div_assoc,div_mul_eq_mul_div,mul_sum,sum_mul,
    ← sum_div]
  rw [sum_comm]
  congr 2
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [Nonempty α] in
theorem scale_right (c : ℂ) (f g : α → ℂ) :
    pairing f (fun i => c*g i) = c * pairing f g := by
  rw [pairing,pairing,← uniform_scale]
  exact congrArg uniform (funext (fun i => mul_left_comm _ _ _))

omit [Nonempty α] in
theorem scale_left (c : ℂ) (f g : α → ℂ) :
    pairing (fun i => c*f i) g = c * pairing f g := by
  rw [pairing,pairing,← uniform_scale]
  simp only [mul_assoc]

variable {K : α → α → ℂ} (h : energy K ≤ (1/32:ℝ)^2)
include h

theorem direct_action :
    action (fun i j => 1+K i j) (limitVector K) = fun i => root K * limitVector K i := by
  funext i
  rw [root_eq h,unit_action (root_normalized h)]
  rfl

theorem flip_root : root (flip K) = root K := by
  have ht : energy (flip K) ≤ (1/32:ℝ)^2 := by rwa [flip_energy]
  have hp := pairing_lower ht h
  have hh := dual_pairing (fun i j => 1+K i j) (limitVector (flip K)) (limitVector K)
  rw [direct_action h,show flip (fun i j => 1+K i j) = (fun i j => 1+flip K i j) by rfl,
    direct_action ht,scale_left,scale_right] at hh
  exact mul_right_cancel₀ (norm_pos_iff.mp (by linarith :
    0 < ‖pairing (limitVector (flip K)) (limitVector K)‖)) hh.symm

open Lean in
run_cmd do
  for nm in #[``flip_energy,``dual_pairing,``scale_right,``scale_left,``direct_action,``flip_root] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
