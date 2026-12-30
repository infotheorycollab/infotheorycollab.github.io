import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBinaryInput
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateAlgorithm

/-! # Binary input and output for the rational rate estimator -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory
open scoped BigOperators

/-- Decode a complete binary instance and encode the rational result returned by the estimator. -/
def estimateRateBinary (solver : KhachiyanBinarySolver) (bits : List Bool) : Option (List Bool) :=
  match RationalTwoWayInput.decodeBinary bits with
  | some (I, []) => some (encodeRational (I.solve solver))
  | _ => none

theorem estimateRateBinary_encoding (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput) :
    estimateRateBinary solver I.binaryEncoding = some (encodeRational (I.solve solver)) := by
  have h := I.decodeBinary_encode []
  rw [List.append_nil] at h
  simp [estimateRateBinary, h]

/-- On every valid complete binary input, the output encodes a rational of the required accuracy. -/
theorem estimateRateBinary_error (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l)
    (hP0 : ∀ z, 0 ≤ I.p z) (hP1 : ∑ z, I.p z = 1)
    (hd₁ : ∀ x x', 0 ≤ I.d₁ x x') (hd₂ : ∀ y y', 0 ≤ I.d₂ y y')
    (hz₁ : ∀ x, I.d₁ x x = 0) (hz₂ : ∀ y, I.d₂ y y = 0)
    (hD : 0 ≤ I.D) (hγ : 0 < I.tolerance) (hγ1 : I.tolerance ≤ 1) :
    letI : Nonempty (Fin I.k) := ⟨⟨0, hk⟩⟩
    letI : Nonempty (Fin I.l) := ⟨⟨0, hl⟩⟩
    let P := probDistOfRationals I.p hP0 hP1
    let d₁ : Fin I.k → Fin I.k → ℝ := fun x x' => I.d₁ x x'
    let d₂ : Fin I.l → Fin I.l → ℝ := fun y y' => I.d₂ y y'
    ∃ q : ℚ, estimateRateBinary solver I.binaryEncoding = some (encodeRational q) ∧
      |(q : ℝ) - rSumStar P d₁ d₂ ((I.D.1 : ℝ), (I.D.2 : ℝ))| ≤ (I.tolerance : ℝ) :=
  ⟨I.solve solver, estimateRateBinary_encoding solver I,
    I.solve_error solver hk hl hP0 hP1 hd₁ hd₂ hz₁ hz₂ hD hγ hγ1⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
