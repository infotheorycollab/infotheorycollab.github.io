import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPSerialization
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPBitBudget
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding

/-! # Size bounds for the serialized Bernstein programs -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

theorem RationalBernsteinLP.toEncoded_maxBitLength_le {k l n N J B : ℕ}
    (P : RationalBernsteinLP k l n N J) (hB : 7 ≤ B)
    (hA : ∀ i j, bernsteinRatBitLength (P.coef i j) ≤ B)
    (hb : ∀ i, bernsteinRatBitLength (P.rhs i) ≤ B)
    (hc : ∀ j, bernsteinRatBitLength (P.objective j) ≤ B) :
    P.toEncoded.maxBitLength ≤ B := by
  have h0 : bernsteinRatBitLength (0 : ℚ) ≤ 7 := by decide
  apply EncodedRationalLP.maxBitLength_le
  · intro i j
    simp only [encodeRational_length, RationalBernsteinLP.toEncoded]
    change bernsteinRatBitLength _ ≤ B
    split
    · exact hA _ _
    · exact h0.trans hB
  · intro i
    simp only [encodeRational_length, RationalBernsteinLP.toEncoded]
    change bernsteinRatBitLength _ ≤ B
    split
    · exact hb _
    · exact h0.trans hB
  · intro j
    simp only [encodeRational_length, RationalBernsteinLP.toEncoded]
    exact hc _

theorem paddedBernsteinRowCount_le {k l n N J S : ℕ}
    (hn : n + 1 ≤ S) (hN : N + 1 ≤ S) (hJ : 2 * J + 1 ≤ S) :
    let d := (k - 1) + (l - 1)
    paddedBernsteinRowCount k l n N J ≤ 2 * S ^ d + S ^ d * (1 + 2 * S ^ d) := by
  let d := (k - 1) + (l - 1)
  have hS : 0 < S := by omega
  have h₁ : (2 * J + 1) ^ (k - 1) ≤ S ^ d :=
    (Nat.pow_le_pow_left hJ _).trans
      (Nat.pow_le_pow_right hS (Nat.le_add_right _ _))
  have h₂ : (2 * J + 1) ^ (l - 1) ≤ S ^ d :=
    (Nat.pow_le_pow_left hJ _).trans
      (Nat.pow_le_pow_right hS (Nat.le_add_left _ _))
  have hsum : (2 * J + 1) ^ (k - 1) + (2 * J + 1) ^ (l - 1) ≤ 2 * S ^ d := by omega
  change 2 * (n + 1) ^ d + (N + 1) ^ d *
    (1 + ((2 * J + 1) ^ (k - 1) + (2 * J + 1) ^ (l - 1))) ≤ 2 * S ^ d + S ^ d * (1 + 2 * S ^ d)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))
    (Nat.mul_le_mul (Nat.pow_le_pow_left hN _) (Nat.add_le_add_left hsum _))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
