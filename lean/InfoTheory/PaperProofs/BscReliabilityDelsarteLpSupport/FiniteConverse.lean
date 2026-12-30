import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.EqualWeightPair
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.SamplingExpectation
import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.TripleOverlap

/-!
# The finite-blocklength sampled pair-sum converse
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

/-- Theorem 3(1): the lower and upper bounds for constant-weight codebooks.
The upper bound for arbitrary indexed codebooks is `Pe_le_Sz`. -/
theorem finite_sampled_pair_sum_converse {Y : Type*} [Fintype Y] (W : BinaryDMC Y)
    {n M : ℕ} (C : Codebook n M) (hM : 2 ≤ M)
    (hz : 0 < W.zCoeff) (hz₁ : W.zCoeff < 1)
    (hκ₀ : (1 / 2 : ℝ) ≤ W.kappaW) (hκ₁ : W.kappaW ≤ 1)
    (hWeight : ∀ i j, hammingWeight (C i) = hammingWeight (C j)) :
    (1 / (2 * (1 + ((n / 2 : ℕ) : ℝ)) ^ (2 * (Fintype.card Y - 1)))) *
        min (Sz W.zCoeff C) ((Sz W.zCoeff C / (M : ℝ)) ^ W.kappaW) ≤ Pe W C ∧
      Pe W C ≤ Sz W.zCoeff C := by
  classical
  obtain ⟨anchor, _⟩ : (Finset.univ : Finset Y).Nonempty := by
    by_contra h
    have hsum := W.P0_sum
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  let c := 1 / (((n / 2 : ℕ) : ℝ) + 1) ^ (Fintype.card Y - 1)
  have hc₀ : 0 ≤ c := by unfold c; positivity
  have hc₁ : c ≤ 1 := by
    unfold c
    have hd : 1 ≤ (((n / 2 : ℕ) : ℝ) + 1) ^ (Fintype.card Y - 1) :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (n / 2)])
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hd
  have h := sampled_pair_sum_of_overlap_bounds W C (by omega) hz.le hc₀ hc₁ (by linarith) hκ₁
    (equal_weight_pair_sum_lower W anchor C hWeight hz) (triple_overlap_sum_upper W C hM hz hz₁ hκ₀ hκ₁)
  have hFactor : c ^ 2 / 2 = 1 / (2 * (1 + ((n / 2 : ℕ) : ℝ)) ^ (2 * (Fintype.card Y - 1))) := by
    unfold c
    rw [div_pow, one_pow, ← pow_mul, Nat.mul_comm (Fintype.card Y - 1) 2,
      add_comm (((n / 2 : ℕ) : ℝ)), div_div, mul_comm _ (2 : ℝ)]
  rw [hFactor] at h
  exact ⟨h, Pe_le_Sz W C⟩

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp
