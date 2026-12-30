import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerThresholds
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalTerminalTolerance
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateReducerLP

/-! # Exact prepared scalar metadata and the normalized entropy-input range -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open scoped BigOperators

namespace RationalTwoWayInput

/-- The prepared constants required by the reducer before any penalty/reply
pair is consumed. The grid-dependent metadata follows separately. -/
def reducerScalarWords (I : RationalTwoWayInput) : List (List Bool) :=
  [encodeRational (I.k * I.l : ℕ), encodeRational (cutSetApproximation I.tolerance I.p),
    encodeRational (ReducerThresholds.targets I).1, encodeRational (ReducerThresholds.targets I).2]

theorem reducerScalarWords_exact (I : RationalTwoWayInput) :
    I.reducerScalarWords = [encodeRational (I.k * I.l : ℕ),
      encodeRational (cutSetApproximation I.tolerance I.p),
      encodeRational I.interiorBudget.1, encodeRational I.interiorBudget.2] := by
  simp only [reducerScalarWords, ReducerThresholds.targets_eq]

/-- Place each canonical scalar on a metadata frame with a separate delimiter. -/
def reducerScalarFrame (I : RationalTwoWayInput) : List (Option Bool) :=
  I.reducerScalarWords.flatMap fun bits => bits.map some ++ [none]

/-- Every joint and marginal word used by the cut-set enclosure lies in the
range where exact doubling gives its binary mantissa, with zero handled
separately. -/
theorem normalizedEntropyWords (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1) :
    let w := uniformRationalJoint I.p
    (∀ x y, 0 ≤ w x y ∧ w x y ≤ 1) ∧
      (∀ x, 0 ≤ rationalRow w x ∧ rationalRow w x ≤ 1) ∧
      (∀ y, 0 ≤ rationalCol w y ∧ rationalCol w y ≤ 1) := by
  let w := uniformRationalJoint I.p
  have hK : (1 : ℚ) ≤ (I.k : ℚ) * (I.l : ℚ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.mul_pos hk hl))
  have hNonnegative (x : Fin I.k) (y : Fin I.l) : 0 ≤ w x y := by
    simp only [w, uniformRationalJoint, Fintype.card_fin]
    exact div_nonneg (hP0 (x, y)) (zero_le_one.trans hK)
  have hMass : (∑ x, ∑ y, w x y) = 1 / ((I.k : ℚ) * (I.l : ℚ)) := by
    simp only [w, uniformRationalJoint, Fintype.card_fin, ← Finset.sum_div]
    rw [← Fintype.sum_prod_type, hP1]
  have hTotal : (∑ x, ∑ y, w x y) ≤ 1 := by
    rw [hMass, div_le_iff₀ (zero_lt_one.trans_le hK), one_mul]
    exact hK
  have hRow (x : Fin I.k) : 0 ≤ rationalRow w x ∧ rationalRow w x ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun y _ => hNonnegative x y), le_trans ?_ hTotal⟩
    exact Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun y _ => hNonnegative z y)
      (Finset.mem_univ x)
  have hCol (y : Fin I.l) : 0 ≤ rationalCol w y ∧ rationalCol w y ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun x _ => hNonnegative x y), ?_⟩
    have hColSum : (∑ t, ∑ x, w x t) ≤ 1 := by
      rw [Finset.sum_comm]
      exact hTotal
    exact (Finset.single_le_sum (fun z _ => Finset.sum_nonneg fun x _ => hNonnegative x z)
      (Finset.mem_univ y)).trans hColSum
  exact ⟨fun x y => ⟨hNonnegative x y,
    (Finset.single_le_sum (fun z _ => hNonnegative x z) (Finset.mem_univ y)).trans (hRow x).2⟩,
    hRow, hCol⟩

end RationalTwoWayInput
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
