import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.NormP
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.PrefixReward

/-! From the first moment of the count to every positive real moment of the log reward. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

open Mask

theorem reward_norm {m : ℕ} (h : m ≤ n) {p : ℝ} (hp : 1 ≤ p) (D : Finset (Fin n)) :
    normP p (fun x => (reward x (places n m) D : ℂ)) ≤ 32^D.card * D.card * p := by
  have hp' : 0 < p := by linarith
  by_cases hz : D.card = 0
  · have ht (x : Word n) : reward x (places n m) D = 0 := by
      have := reward_bound x (places n m) D
      simpa [hz] using this
    simp [normP,ht,hz,zero_rpow hp'.ne',zero_rpow (by positivity : p⁻¹ ≠ 0)]
  have ha := sum_le_sum (s := univ) (fun x _ => reward_pow x D h hp)
  rw [← mul_sum] at ha
  have hb := div_le_div_of_nonneg_right ha (by positivity : (0:ℝ) ≤ 2^n)
  rw [mul_div_assoc] at hb
  have hc := hb.trans (mul_le_mul_of_nonneg_left (embedding_moment D) (by positivity))
  unfold normP
  refine (rpow_le_rpow (by positivity) hc (by positivity : 0 ≤ 1/p)).trans ?_
  rw [mul_rpow (by positivity) (by positivity),one_div,rpow_rpow_inv hp'.le hp'.ne',
    mul_comm p]
  have ht : (1:ℝ) ≤ D.card := by exact_mod_cast (show 1 ≤ D.card by omega)
  apply mul_le_mul_of_nonneg_right _ hp'.le
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ht)
  exact rpow_le_self_of_one_le (one_le_pow₀ (by norm_num)) (inv_le_one_of_one_le₀ hp)

open Lean in
run_cmd do
  for nm in #[``reward_norm] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
