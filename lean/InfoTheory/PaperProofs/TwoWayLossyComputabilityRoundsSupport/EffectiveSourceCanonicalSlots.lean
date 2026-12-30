import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceCanonicalLoad
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceSlopeLP

/-! # Address the probability, distortion, and input scalar registers -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalFields

open SourceRationalTemplate

/-- The source probabilities occupy the leading row-major block. -/
def probability {k l : ℕ} (i : Fin (k * l)) : RationalField k l :=
  ⟨i.val, by unfold payloadCount; have := i.isLt; omega⟩

/-- The last three source entries are the original thresholds and tolerance. -/
def scalar {k l : ℕ} (i : Fin 3) : RationalField k l :=
  ⟨k * l + k * k + l * l + i.val, by unfold payloadCount; have := i.isLt; omega⟩

private theorem fieldValue_option (I : RationalTwoWayInput) (i : RationalField I.k I.l) :
    (ArithmeticWork.sourcePayload I)[i.val]? = some (fieldValue I i) :=
  List.getElem?_eq_getElem (by rw [← payloadCount_eq]; exact i.isLt)

@[simp] theorem probability_value (I : RationalTwoWayInput) (i : Fin (I.k * I.l)) :
    fieldValue I (probability i) = I.p (finProdFinEquiv.symm i) := by
  apply Option.some.inj
  rw [← fieldValue_option]
  simp only [ArithmeticWork.sourcePayload, probability, List.append_assoc]
  rw [List.getElem?_append_left (by simpa only [List.length_ofFn] using i.isLt),
    List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

@[simp] theorem scalar_value (I : RationalTwoWayInput) (i : Fin 3) :
    fieldValue I (scalar i) = (![I.D.1, I.D.2, I.tolerance] : Fin 3 → ℚ) i := by
  apply Option.some.inj
  rw [← fieldValue_option]
  simp only [ArithmeticWork.sourcePayload, scalar, List.append_assoc]
  rw [List.getElem?_append_right (by simp; omega), List.length_ofFn]
  have h₁ : I.k * I.l + I.k * I.k + I.l * I.l + i.val - I.k * I.l =
      I.k * I.k + I.l * I.l + i.val := by omega
  rw [h₁, List.getElem?_append_right (by simp; omega), List.length_ofFn]
  have h₂ : I.k * I.k + I.l * I.l + i.val - I.k * I.k = I.l * I.l + i.val := by omega
  rw [h₂, List.getElem?_append_right (by simp), List.length_ofFn, Nat.add_sub_cancel_left]
  fin_cases i <;> rfl

@[simp] theorem word_probability (I : RationalTwoWayInput) (i : Fin (I.k * I.l)) :
    word I (probability i) = encodeRational (I.p (finProdFinEquiv.symm i)) := by
  simp [word]

@[simp] theorem word_firstDistortion (I : RationalTwoWayInput) (i : Fin (I.k * I.k)) :
    word I (SourceSlopeLP.firstDistortion i) =
      encodeRational (I.d₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) := by
  rw [word, SourceSlopeLP.firstDistortion_value]

@[simp] theorem word_secondDistortion (I : RationalTwoWayInput) (i : Fin (I.l * I.l)) :
    word I (SourceSlopeLP.secondDistortion i) =
      encodeRational (I.d₂ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) := by
  rw [word, SourceSlopeLP.secondDistortion_value]

@[simp] theorem word_firstThreshold (I : RationalTwoWayInput) :
    word I (scalar 0) = encodeRational I.D.1 := by
  simp [word]

@[simp] theorem word_secondThreshold (I : RationalTwoWayInput) :
    word I (scalar 1) = encodeRational I.D.2 := by
  simp [word]

@[simp] theorem word_tolerance (I : RationalTwoWayInput) :
    word I (scalar 2) = encodeRational I.tolerance := by
  simp [word]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.SourceCanonicalFields
