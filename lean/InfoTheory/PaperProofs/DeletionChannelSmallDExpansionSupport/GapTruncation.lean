import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.GapPick
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Windows

/-! Truncation commutes with finite stationary expectation. -/
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion

def gapBox (n L : ℕ) : Finset (Fin n → ℕ) :=
  univ.image (fun k : Fin n → Fin (L+1) => fun i => (k i).val)

theorem truncate_sum {n : ℕ} (t : ℂ) (F : (Fin n → ℕ) → ℂ) (L : ℕ) :
    truncateGaps t F L = ∑ k ∈ gapBox n L, if (∑ i, k i) ≤ L then gapTerm t F k else 0 := by
  apply tsum_eq_sum
  intro k hk
  refine ite_eq_right (fun h => hk ?_)
  have hh (i) : k i < L+1 := Nat.lt_succ_of_le
    ((single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h)
  exact mem_image.mpr ⟨fun i => ⟨k i,hh i⟩,mem_univ _,rfl⟩

namespace StationaryLaw
variable (X : StationaryLaw) {L : ℕ} {d : ℝ}

theorem truncated_mean (hl : 6 ≤ L) (hd : d < 1) :
    truncateGaps (tilt d) (X.selectedMean (fun x => localReward L x d)) L =
      ((1-d) * X.mean (V L d) : ℝ) := by
  have hd' : (1:ℂ) - d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd.ne')
  have hv (y : Word (7*L)) : ((V L d y : ℝ) : ℂ) =
      truncateGaps (tilt d) (sampledReward L (padded y) d) L / (1-d) := by
    rw [V,real_potential,potential]
  rw [truncate_sum,mean,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_sum,mul_sum]
  simp only [Complex.ofReal_mul,hv,truncate_sum]
  have he (a b : ℂ) : (1-d:ℂ) * (a * (b / (1-d))) = a * b := by
    field_simp
  simp only [he,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  by_cases hk : (∑ i, k i) ≤ L
  · simp only [ite_eq_left hk,gapTerm,X.pick_mean (by omega : 0 < 6*L) k (by omega : 6*L+∑ i, k i ≤ 7*L),mul_sum]
    apply sum_congr rfl
    intro y _
    unfold sampledReward sampled pick
    ring
  · simp [hk]

end StationaryLaw

open Lean in
run_cmd do
  for nm in #[``truncate_sum,``StationaryLaw.truncated_mean] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion
end
