import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CapacityWitness
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.CapacityUpper

/-! Proposition 1. The supremum over stationary inputs is attained.
Stationary inputs are encoded by their consistent cylinder probabilities. -/
noncomputable section
open Real Filter
open scoped Topology
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
open Block

def excess (d : ℝ) := (binaryDeletionCapacity d - 1 + binaryEntropy d) * log 2

def stationaryExcess {d : ℝ} (hd : 0 ≤ d) (hu : d < 1) (X : StationaryLaw) :=
  (1-d) * (X.thinned hd hu).rate + X.A d - log 2

variable {d : ℝ}

theorem stationary_variational (hd : 0 ≤ d) (hu : d < 1) :
    (∀ X : StationaryLaw,
      ∃ I : ℝ, Tendsto (fun n => deletionChannelMI d n (X.dist n) / n) atTop (𝓝 I) ∧
        (I - 1 + binaryEntropy d) * log 2 = stationaryExcess hd hu X) ∧
    IsGreatest (Set.range (stationaryExcess hd hu)) (excess d) := by
  refine ⟨fun X => X.stationary_information hd hu,?_,?_⟩
  · obtain ⟨X,hX⟩ := capacity_witness hd hu
    obtain ⟨I,hi,he⟩ := X.stationary_information hd hu
    have hl : binaryDeletionCapacity d * log 2 ≤ I * log 2 := by
      apply ge_of_tendsto (X.info_limit hd hu hi)
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact hX n
    have hh := (mul_le_mul_iff_of_pos_right (log_pos (by norm_num : (1:ℝ) < 2))).mp hl
    have heq := le_antisymm (X.capacity_upper hd hu hi) hh
    subst I
    exact ⟨X,he.symm⟩
  · rintro _ ⟨X,rfl⟩
    obtain ⟨I,hi,he⟩ := X.stationary_information hd hu
    unfold stationaryExcess excess
    rw [← he]
    exact mul_le_mul_of_nonneg_right (by linarith [X.capacity_upper hd hu hi])
      (log_nonneg (by norm_num))

open Lean in
run_cmd do
  for ax in ← collectAxioms ``stationary_variational do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
