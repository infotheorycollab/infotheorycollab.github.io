import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.ConstDeltaGreedyInner
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GreedyScoreHeight

/-! Exact operation counts and rational precision for the constant-distance inner search. -/

open Finset
open InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The weight-window search makes exactly one scan per column. Every scored
prefix has bit length bounded by a polynomial in the alphabet size, length,
and tilt precision. -/
theorem constDeltaGreedyColumnSearch_cost (k m minimumWeight : ℕ) {s : ℚ} {height : ℕ}
    (hs : BernsteinRatHeight s height) :
    let z := (1 - s) / (1 + s)
    let mass := (2 : ℚ) ^ k * ((1 + s) ^ m)⁻¹
    let base := (1 - mass) / 2
    let value := fun i => z ^ i / 2 + constantDistancePenalty m minimumWeight i
    let readColumn := lowRateColumnEquiv k
    let score := fun indices : List (Fin (2 ^ k)) => weightPrefixScore m base value (indices.map readColumn)
    let counted := rationalGreedyExtendCounted (by positivity) score m []
    let rowHeight := m + (m + 1) * (m + (m * (2 * (height + 1)) + 2) + 1)
    counted.1 = weightGreedyIndices k m base value ∧
    counted.2 = m * 2 ^ k ∧
    ∀ indices : List (Fin (2 ^ k)), indices.length ≤ m →
      bernsteinRatBitLength (score indices) ≤
        4 * (k + m * (height + 1) + 2 + 2 ^ k * (rowHeight + 1) + 1) + 7 := by
  intro z mass base value readColumn score counted rowHeight
  have hCount := rationalGreedyExtendCounted_eq (by positivity : 0 < 2 ^ k) score m []
  refine ⟨congrArg Prod.fst hCount, congrArg Prod.snd hCount, ?_⟩
  intro indices hLength
  have hTwo : BernsteinRatHeight (2 : ℚ) 1 := BernsteinRatHeight.natCast (by decide)
  have hPlus : BernsteinRatHeight (1 + s) (height + 1) := by
    simpa only [zero_add] using BernsteinRatHeight.one.add hs
  have hMinus : BernsteinRatHeight (1 - s) (height + 1) := by
    simpa only [zero_add] using BernsteinRatHeight.one.sub hs
  have hZ : BernsteinRatHeight z (2 * (height + 1)) := by
    simpa only [z, two_mul] using hMinus.div hPlus
  have hMass : BernsteinRatHeight mass (k + m * (height + 1)) := by
    simpa only [mass, Nat.mul_one] using (hTwo.pow k).mul (hPlus.pow m).inv
  have hBase : BernsteinRatHeight base (k + m * (height + 1) + 2) := by
    simpa only [base, zero_add, Nat.add_assoc] using (BernsteinRatHeight.one.sub hMass).div hTwo
  have hValue (i : ℕ) (hi : i ≤ m) : BernsteinRatHeight (value i) (m * (2 * (height + 1)) + 2) := by
    have hPenalty : BernsteinRatHeight (constantDistancePenalty m minimumWeight i) 0 := by
      unfold constantDistancePenalty
      split <;> first | exact BernsteinRatHeight.one | exact BernsteinRatHeight.zero
    exact (((hZ.pow i).mono (Nat.mul_le_mul_right _ hi)).div hTwo).add hPenalty
  let columns := indices.map readColumn
  let remaining := m - columns.length
  let rows := univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0)
  have hRows : rows.card ≤ 2 ^ k := by
    have hAll : (univ : Finset (Fin k → ZMod 2)).card = 2 ^ k := by simp [Fintype.card_fun, ZMod.card]
    exact (card_filter_le _ _).trans_eq hAll
  have hColumns : columns.length ≤ m := by simpa only [columns, List.length_map] using hLength
  have hRemain : remaining ≤ m := Nat.sub_le _ _
  have hSuffix (a : Fin k → ZMod 2) :
      BernsteinRatHeight (fairSuffixExpectation value remaining (prefixColumnWeight a columns)) rowHeight := by
    have hPrefix : prefixColumnWeight a columns ≤ columns.length := by
      unfold prefixColumnWeight
      exact List.countP_le_length
    have hInputs (i : ℕ) (hi : i < remaining + 1) :
        BernsteinRatHeight (value (prefixColumnWeight a columns + i)) (m * (2 * (height + 1)) + 2) := by
      have hSum := Nat.add_le_add hPrefix (Nat.le_of_lt_succ hi)
      have hTotal : columns.length + remaining = m := by dsimp only [remaining]; omega
      exact hValue _ (hSum.trans_eq hTotal)
    apply (fairSuffixExpectation_height value remaining (prefixColumnWeight a columns) hInputs).mono
    apply Nat.add_le_add hRemain
    exact Nat.mul_le_mul (Nat.succ_le_succ hRemain)
      (Nat.add_le_add_right (Nat.add_le_add_right hRemain _) 1)
  have hScores := BernsteinRatHeight.sum rows
    (fun a => fairSuffixExpectation value remaining (prefixColumnWeight a columns))
    (B := rowHeight) (fun a _ => hSuffix a)
  exact (hBase.add (hScores.mono (Nat.mul_le_mul_right _ hRows))).bitLength_le

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``constDeltaGreedyColumnSearch_cost
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for constDeltaGreedyColumnSearch_cost: {axioms}"
