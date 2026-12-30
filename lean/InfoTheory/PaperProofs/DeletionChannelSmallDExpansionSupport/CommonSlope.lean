import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.LiftTest
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapExtension

/-! Comparison of a potential at either scale with its interval slope on the common truncated gap space. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

variable {n : ℕ}

open Mask
variable {M r L : ℕ} {z : ℂ} {v : Word n → ℂ}

theorem local_test_bound (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    {a : ℝ} (ha : ∀ i, ‖v i‖ ≤ a)
    (hr : 6 ≤ r) (hz : ‖z‖ ≤ (1/100:ℝ)/r) (k : Fin (6*r-1) → ℕ) :
    ‖localTest v z r k‖ ≤ 4*exp (n*a)*n := by
  have hh (x : Word n) : ‖sampledReward r (padded x) z k‖ ≤ 1 := by
    refine (reward_disk hr hz _).trans ?_
    have ht := log_le_sub_one_of_pos (show (0:ℝ) < r by positivity)
    linarith [(disk_small hr hz).1,mul_le_mul_of_nonneg_left ht (norm_nonneg z),norm_nonneg z]
  have hu : rms (fun x : Word n => sampledReward r (padded x) z k) ≤ 1 := by
    simpa using sparse_bound univ _ (by norm_num : (0:ℝ) ≤ 1) hh (by simp) (b := 0)
      (by simp [Word])
  refine (tested_bound hv ha (fun x : Word n => sampledReward r (padded x) z k)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Nat.cast_nonneg _) hu) (by positivity)

theorem common_slope (hv : energy (defect v) ≤ (1/32:ℝ)^2)
    {a : ℝ} (ha : ∀ i, ‖v i‖ ≤ a) (hr : 6 ≤ r) (hz : ‖z‖ ≤ (1/100:ℝ)/r)
    (h : 7*r ≤ n) (hm : 6*r-1 ≤ M) (hh : L ≤ r)
    (hw : (‖1-tilt z‖ / (1-2*‖tilt z‖))^M ≤ 3) :
    ‖test v (lifted h z) - intervalSlope (curve v (tilt z) z M L) (3*r) / (1-z)‖ ≤
      12 * (4*exp (n*a)*n) / 2^L := by
  let F := localTest v z r
  let G := fun k : Fin M → ℕ => F (k ∘ Fin.castLE hm)
  let B := 4*exp (n*a)*n
  have hb : 0 ≤ B := by unfold B; positivity
  have hf (k) : ‖F k‖ ≤ B := local_test_bound hv ha hr hz k
  have hg (k) : ‖G k‖ ≤ B := hf _
  obtain ⟨ht,ht'⟩ := gap_factor hr hz
  have he : gapSum (tilt z) G = gapSum (tilt z) F :=
    gap_extend hm (by linarith [norm_nonneg (tilt z)]) F hf
  have h₁ : ‖gapSum (tilt z) F - truncateGaps (tilt z) F r‖ ≤ 3*B/2^L :=
    (truncation_bound hf ht r).2.trans (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right ht' hb) (by positivity) (pow_le_pow_right₀ (by norm_num) hh))
  have h₂ : ‖gapSum (tilt z) F - truncateGaps (tilt z) G L‖ ≤ 3*B/2^L := by
    rw [← he]
    exact (truncation_bound hg ht L).2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hb) (by positivity))
  rw [test_lifted hv,← truncated_reward hm,← sub_div,norm_div]
  have ht₀ := (disk_small hr hz).2.2.1
  rw [div_le_iff₀ (by linarith)]
  change ‖truncateGaps (tilt z) F r - truncateGaps (tilt z) G L‖ ≤ 12*B/2^L * ‖1-z‖
  rw [norm_sub_rev] at h₁
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gapSum (tilt z) F) _).trans ?_
  refine (add_le_add h₁ h₂).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht₀
    (show 0 ≤ 12*B/2^L by positivity))
  ring

open Lean in
run_cmd do
  for nm in #[``local_test_bound,``common_slope] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
