import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRowValidity
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPSerialization

/-! # Correspondence between validation and the actual padded LP row -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowValidity

open RationalRegisters

variable {R : Type} [DecidableEq R]

theorem box_accepts {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J))
    (h : paddedBernsteinRowDigitsAt i = .box) : (paddedBernsteinRow i).isSome := by
  rw [paddedBernsteinRow_isSome_iff_valid, h]
  trivial

/-- A plain state row applies the two simplex checks. -/
theorem plain_allowed_iff {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J))
    {left right unused : List ℕ} (h : paddedBernsteinRowDigitsAt i = .state left right none) :
    Allowed false N J left right unused ↔ (paddedBernsteinRow i).isSome := by
  rw [paddedBernsteinRow_isSome_iff_valid, h]
  simp [Allowed, PaddedBernsteinRowDigits.Valid]

/-- Both direction blocks apply the same endpoint test to their own raw direction digits. -/
theorem direction_allowed_iff {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J))
    {left right direction : List ℕ} (h : paddedBernsteinRowDigitsAt i = .state left right (some direction)) :
    Allowed true N J left right direction ↔ (paddedBernsteinRow i).isSome := by
  rw [paddedBernsteinRow_isSome_iff_valid, h]
  simp [Allowed, PaddedBernsteinRowDigits.Valid]

private theorem word_eq (solver : KhachiyanBinarySolver) (L : Layout R) (s : RegisterState R)
    (required : Bool) {N J : ℕ} {left right direction : List ℕ} (h : Loaded L s N J left right direction)
    (active : Bool) (ha : Allowed required N J left right direction ↔ active) :
    memory solver (result L required s) (slot (L.address .verdict)) = encodeRational (if active then 1 else 0) := by
  rw [memory_slot, result_value L s required h]
  by_cases hb : active
  · simp [hb, (prepared_allowed L s required h).mpr (ha.mpr hb)]
  · have hc : ¬ PhysicalAllowed L required (prepared L s) :=
      fun hc => hb (ha.mp ((prepared_allowed L s required h).mp hc))
    simp [hb, hc]

theorem plain_word (solver : KhachiyanBinarySolver) (L : Layout R) (s : RegisterState R)
    {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J)) {left right unused : List ℕ}
    (h : Loaded L s N J left right unused) (hd : paddedBernsteinRowDigitsAt i = .state left right none) :
    memory solver (result L false s) (slot (L.address .verdict)) =
      encodeRational (if (paddedBernsteinRow i).isSome then 1 else 0) :=
  word_eq solver L s false h _ (plain_allowed_iff i hd)

theorem direction_word (solver : KhachiyanBinarySolver) (L : Layout R) (s : RegisterState R)
    {k l n N J : ℕ} (i : Fin (paddedBernsteinRowCount k l n N J)) {left right direction : List ℕ}
    (h : Loaded L s N J left right direction)
    (hd : paddedBernsteinRowDigitsAt i = .state left right (some direction)) :
    memory solver (result L true s) (slot (L.address .verdict)) =
      encodeRational (if (paddedBernsteinRow i).isSome then 1 else 0) :=
  word_eq solver L s true h _ (direction_allowed_iff i hd)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.BernsteinRowValidity
