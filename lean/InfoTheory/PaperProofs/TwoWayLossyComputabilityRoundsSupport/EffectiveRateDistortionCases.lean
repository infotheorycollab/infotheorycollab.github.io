import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateScale

/-! # The two distortion-ratio regimes of the grid scale -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
namespace RationalTwoWayInput

/-- In Case (a) the scale uses the original minimum budget and has no support-size term. -/
theorem interiorRatio_of_pos (I : RationalTwoWayInput) (h₁ : 0 < I.D.1) (h₂ : 0 < I.D.2) :
    I.Dmax / min I.interiorBudget.1 I.interiorBudget.2 = I.Dmax / min I.D.1 I.D.2 := by
  rw [I.interiorBudget_eq h₁ h₂]

/-- For exactly one zero target, the cap is the other original target.
With two zero targets it is the least positive active distortion. -/
theorem relaxationCap_zero_cases (I : RationalTwoWayInput) :
    (I.D.1 = 0 → I.D.2 = 0 → I.relaxationCap = I.dmin) ∧
      (I.D.1 = 0 → I.D.2 ≠ 0 → I.relaxationCap = I.D.2) ∧
      (I.D.1 ≠ 0 → I.D.2 = 0 → I.relaxationCap = I.D.1) := by
  exact ⟨fun h₁ h₂ => by simp [relaxationCap, h₁, h₂],
    fun h₁ h₂ => by simp [relaxationCap, h₁, h₂], fun h₁ _ => by simp [relaxationCap, h₁]⟩

/-- In Case (b) the inverse scale ratio is polynomial in the stated positive-support
and distortion ratios. The `D₊` term is used only if one original target is positive. -/
theorem interiorRatio_of_zero (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hJ : 0 < rationalHardZeroCount I.D) :
    let K : ℚ := (I.k * I.l : ℕ)
    let J := rationalHardZeroCount I.D
    let cap := if J = 1 then I.relaxationCap else I.dmin
    I.Dmax / min I.interiorBudget.1 I.interiorBudget.2 ≤
      I.Dmax / cap + (I.Dmax / I.dmin) * ((J : ℚ) * K ^ 2 * (1 / I.pmin)) *
        (4 * zeroFaceRepairFactor K * (1 / I.tolerance)) ^ 4 := by
  have hc : (if rationalHardZeroCount I.D = 1 then I.relaxationCap else I.dmin) = I.relaxationCap := by
    by_cases h1 : I.D.1 = 0 <;> by_cases h2 : I.D.2 = 0
    · simp [rationalHardZeroCount, h1, h2, relaxationCap]
    · simp [rationalHardZeroCount, h1, h2]
    · simp [rationalHardZeroCount, h1, h2]
    · simp [rationalHardZeroCount, h1, h2] at hJ
  dsimp only
  rw [hc]
  simpa only [div_eq_mul_inv, one_mul] using I.interiorBudget_ratio hk hl hD hγ hJ

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
