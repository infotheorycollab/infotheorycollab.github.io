import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RewardNorm

/-! Absorb the marked deletion exponential weight into the radius of the parameter disk. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch

variable {n : ℕ}

theorem raw_norm {m : ℕ} (h : m ≤ n) {p : ℝ} (hp : 1 ≤ p) (d : ℂ) :
    normP p (fun x => rawReward x (Mask.places n m) d) ≤
      n * (32*‖d‖) * (32*‖d‖+‖1-d‖)^(n-1) * p := by
  rw [← marked_mask_sum,sum_mul]
  refine (normP_sum hp (univ : Finset (Fin n)).powerset (fun D x =>
    d^D.card * (1-d)^(n-D.card) * (reward x (Mask.places n m) D : ℂ))).trans ?_
  apply sum_le_sum
  intro D _
  rw [normP_mul hp,norm_mul,norm_pow,norm_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_left (reward_norm h hp D) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem normP_div {p : ℝ} (hp : 1 ≤ p) (c : ℂ) (f : Word n → ℂ) :
    normP p (fun x => f x / c) = normP p f / ‖c‖ := by
  simp only [div_eq_inv_mul,normP_mul hp,norm_inv]

theorem local_norm {L : ℕ} (hl : 6 ≤ L) {p : ℝ} (hp : 1 ≤ p) {d : ℂ}
    (hd : ‖d‖ ≤ (1/1000 : ℝ)/L) :
    normP p (fun x => localReward L x d) ≤ 192 * p * ‖d‖ := by
  have hs : 0 < (L:ℝ) := by positivity
  have hu : ‖d‖ * L ≤ 1/1000 := (le_div_iff₀ hs).mp hd
  have hv := norm_sub_le (1:ℂ) d
  rw [norm_one] at hv
  have hh : (32*‖d‖ + ‖1-d‖)^(6*L-1) ≤ 3 := by
    apply disk_power (d := 3*d)
    · rw [norm_mul,Complex.norm_ofNat]; linarith
    · positivity
    rw [norm_mul,Complex.norm_ofNat]
    linarith [norm_nonneg d]
  unfold localReward
  rw [normP_div hp,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (raw_norm (show 3*L ≤ 6*L by omega) hp d).trans ?_
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ L * p * ‖d‖)]

open Lean in
run_cmd do
  for nm in #[``raw_norm,``normP_div,``local_norm] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Stretch
end
