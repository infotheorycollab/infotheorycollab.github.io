import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Interpolation

/-! The full complex interpolation disk stays in the energy ball when both endpoint potentials have sufficiently small moments. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Stretch

def Small (v : Word n → ℂ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → n * normP p v ≤ p/4096

theorem small_mix {v w : Word n → ℂ} (hv : Small v) (hw : Small w) {u : ℂ} (hu : ‖u‖ < 2) :
    energy (defect (mix v w u)) ≤ (1/32:ℝ)^2 := by
  apply kernel_energy
  intro p hp
  have hh := normP_add hp (fun i => (1-u)*v i) (fun i => u*w i)
  rw [normP_mul hp (1-u) v,normP_mul hp u w] at hh
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
  have h0 (f : Word n → ℂ) : 0 ≤ n * normP p f := by unfold normP; positivity
  have ht := norm_sub_le (1:ℂ) u
  rw [norm_one] at ht
  linarith only [hp,hv p hp,hw p hp,
    mul_le_mul_of_nonneg_right (show ‖1-u‖ ≤ 3 by linarith) (h0 v),
    mul_le_mul_of_nonneg_right hu.le (h0 w)]

theorem small_deletion {L : ℕ} (hl : 6 ≤ L) {z : ℂ}
    (hz : ‖z‖ ≤ (1/100000000:ℝ)/L) :
    Small (fun x : Word (7*L) => potential L (padded x) z) := by
  intro p hp
  have ht := potential_norm hl hp (hz.trans (div_le_div_of_nonneg_right
    (by norm_num : (1/100000000:ℝ) ≤ 1/1000) (Nat.cast_nonneg _)))
  refine (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (7*L))).trans ?_
  have hu := (le_div_iff₀ (show (0:ℝ) < L by positivity)).mp hz
  push_cast
  linarith [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ p)]

open Lean in
run_cmd do
  for nm in #[``small_mix,``small_deletion] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
