import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Scale
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Reward
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Series

/-! Lemma 2(1) with L₀ = 6, b = 1/100, and C₃ = 72. -/
noncomputable section
open Finset Real
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

/-- Starting at site zero, skip kⱼ bits between sample j and j+1. -/
def sampled (L : ℕ) (y : ℕ → Bool) (k : Fin (6*L-1) → ℕ) : Word (6*L) :=
  fun i => y (i.val + ∑ j : Fin (6*L-1), if j.val < i.val then k j else 0)

def sampledReward (L : ℕ) (y : ℕ → Bool) (d : ℂ) (k : Fin (6*L-1) → ℕ) :=
  localReward L (sampled L y k) d

def potential (L : ℕ) (y : ℕ → Bool) (d : ℂ) :=
  truncateGaps (tilt d) (sampledReward L y d) L / (1-d)

variable {L : ℕ} {d : ℂ}

theorem reward_disk (hl : 6 ≤ L) (hd : ‖d‖ ≤ (1/100 : ℝ)/L) (x : Word (6*L)) :
    ‖localReward L x d‖ ≤ 12 * ‖d‖ * log L := by
  have hv := norm_sub_le (1:ℂ) d
  rw [norm_one] at hv
  have ha := disk_power (disk_small hl hd).1
    (by positivity : 0 ≤ ‖d‖+‖1-d‖) (by linarith [norm_nonneg d])
  have hl' : (6:ℝ) ≤ L := by exact_mod_cast hl
  have hp : 0 ≤ log (6*L) := log_nonneg (by linarith)
  have hq : 0 ≤ log L := log_nonneg (by linarith)
  refine (local_bound L (by omega) x d).trans ?_
  calc
    _ ≤ 2 * ‖d‖ * 3 * (2 * log L) := mul_le_mul
      (mul_le_mul_of_nonneg_left ha (by positivity)) (log_scale hl) hp (by positivity)
    _ = _ := by ring

/-- Pointwise form of both sup-norm estimates. -/
theorem potential_bounds (hl : 6 ≤ L) (hd : ‖d‖ ≤ (1/100 : ℝ)/L) (y : ℕ → Bool) :
    ‖potential L y d‖ ≤ 72 * ‖d‖ * log L ∧
    ‖gapSum (tilt d) (sampledReward L y d) -
      truncateGaps (tilt d) (sampledReward L y d) L‖ ≤ 72 / 2^L := by
  obtain ⟨ht,hw⟩ := gap_factor hl hd
  obtain ⟨hx,_,hu,_⟩ := disk_small hl hd
  have hl' : (6:ℝ) ≤ L := by exact_mod_cast hl
  have hp : 0 ≤ log L := log_nonneg (by linarith)
  have hf (k) : ‖sampledReward L y d k‖ ≤ 12 * ‖d‖ * log L := reward_disk hl hd _
  obtain ⟨ha,hb⟩ := truncation_bound hf ht L
  have hh := mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ 12 * ‖d‖ * log L)
  constructor
  · rw [potential, norm_div, div_le_iff₀ (by linarith)]
    exact ha.trans (hh.trans (by
      linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 72 * ‖d‖ * log L)]))
  · refine hb.trans (div_le_div_of_nonneg_right (hh.trans ?_) (by positivity))
    have hlog := log_le_sub_one_of_pos (by positivity : (0:ℝ) < L)
    linarith [mul_le_mul_of_nonneg_left hlog (norm_nonneg d), norm_nonneg d]

open Lean in
run_cmd do
  for nm in #[``reward_disk, ``potential_bounds] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
