import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureProbability
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.KernelErasureRank

/-! Exact conservation of the mean erasure probability for an invertible kernel. -/

open InfoTheory.PaperProofs.ReedMullerWeightPlateaus (erasureMass)
open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem erasureMass_at_coordinate {n : ℕ} (z : ℝ) (j : Fin n) :
    (∑ w : Fin n → Bool, if w j = true then erasureMass z w else 0) = z := by
  classical
  let weight (i : Fin n) (b : Bool) := if i = j then (if b then z else 0) else (if b then z else 1 - z)
  have hPoint (w : Fin n → Bool) : (if w j = true then erasureMass z w else 0) =
      ∏ i, weight i (w i) := by
    by_cases hj : w j = true
    · rw [ite_eq_left hj, erasureMass]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i
        simp [weight, hj]
      · simp [weight, hi]
    · rw [ite_eq_right hj]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [weight, hj])
  simp_rw [hPoint]
  rw [← Fintype.prod_sum weight, Finset.prod_eq_single j]
  · simp [weight]
  · intro i _ hi
    simp [weight, hi]
  · simp

private theorem erasureMass_weighted_card {n : ℕ} (z : ℝ) :
    (∑ w : Fin n → Bool, (((List.ofFn w).count true : ℕ) : ℝ) * erasureMass z w) = n * z := by
  classical
  simp_rw [erasureCount_eq_card, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  push_cast
  simp_rw [Finset.sum_mul, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_comm]
  simp [erasureMass_at_coordinate, nsmul_eq_mul]

/-- The sum of all synthetic erasure probabilities is exactly l z. -/
theorem kernelSyntheticErasure_sum {F : Type*} [Field F] {l : ℕ}
    (G : Matrix (Fin l) (Fin l) F) (hG : IsUnit G.det) (z : ℝ) :
    (∑ i : Fin l, kernelSyntheticErasure G z i) = (l : ℝ) * z := by
  classical
  have hInner (w : Fin l → Bool) :
      (∑ i : Fin l, if ¬kernelTailRecovers G i (kernelReceived w) then erasureMass z w else 0) =
        ((List.ofFn w).count true : ℝ) * erasureMass z w := by
    have hCast : (∑ i : Fin l, if ¬kernelTailRecovers G i (kernelReceived w) then (1 : ℝ) else 0) =
        ((List.ofFn w).count true : ℝ) := by
      have hCount := kernelTailErased_count G hG (kernelReceived w)
      have hReceived := kernelReceived_card_add_erasureCount w
      have hErase : l - (kernelReceived w).card = (List.ofFn w).count true := by omega
      rw [hErase] at hCount
      exact_mod_cast hCount
    rw [← hCast, Finset.sum_mul]
    simp only [ite_mul, zero_mul, one_mul]
  simp_rw [kernelSyntheticErasure]
  rw [Finset.sum_comm]
  simp_rw [hInner]
  exact erasureMass_weighted_card z

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
