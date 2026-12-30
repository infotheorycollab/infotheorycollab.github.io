import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalBinaryCost
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalRewardEvaluation

/-! # Binary arithmetic and digit-scan bounds for the terminal reward -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- The recorded reward arithmetic and comparisons have exact binary
implementations at the same width, with a uniform arithmetic scan bound. -/
theorem rationalRewardEvaluation_binary_trace {k l B : ℕ} (hk : 0 < k) (hl : 0 < l)
    (ε : ℚ) (hε : 0 < ε) (hεB : BernsteinRatHeight ε B)
    (w : Fin k → Fin l → ℚ) (d₁ : Fin k → Fin k → ℚ) (d₂ : Fin l → Fin l → ℚ)
    (lam : ℚ × ℚ) (hw : ∀ x y, BernsteinRatHeight (w x y) B)
    (hd₁ : ∀ x x', BernsteinRatHeight (d₁ x x') B)
    (hd₂ : ∀ y y', BernsteinRatHeight (d₂ y y') B)
    (hl₁ : BernsteinRatHeight lam.1 B) (hl₂ : BernsteinRatHeight lam.2 B) :
    let bits := binaryPrecision (ε / 64)
    let r := rationalRewardEvaluation hk hl bits w d₁ d₂ lam
    let H := rationalRewardTraceHeight k l (B + 6) B
    r.arithmetic.map (fun s => s.executeBinary H) = r.arithmetic.map (fun s => (s.value.num, s.value.den)) ∧
      (∀ p ∈ r.comparisons, rationalCompareBinary H p.1 p.2 = decide (p.1 ≤ p.2)) ∧
      rationalTraceBinaryScanBudget H r.arithmetic ≤
        (rationalEntropyArithmeticBudget k l bits + l * ((k + 1) * (2 * k) + 1) +
          k * ((l + 1) * (2 * l) + 1) + 4) * (100 * (2 * H + 3) ^ 3) := by
  letI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  letI : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  let bits := binaryPrecision (ε / 64)
  let r := rationalRewardEvaluation hk hl bits w d₁ d₂ lam
  let H := rationalRewardTraceHeight k l (B + 6) B
  obtain ⟨hops, hcmp⟩ := rationalRewardEvaluation_for_inputsFit hk hl ε hε hεB w d₁ d₂ lam hw hd₁ hd₂ hl₁ hl₂
  have hsize := (rationalRewardEvaluation_counts hk hl bits w d₁ d₂ lam).1
  exact ⟨List.map_congr_left (fun s hs => s.executeBinary_eq (hops s hs)),
    fun p hp => rationalCompareBinary_eq (hcmp p hp).1 (hcmp p hp).2,
    (rationalTraceBinaryScanBudget_le H r.arithmetic).trans (Nat.mul_le_mul_right _ hsize)⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
