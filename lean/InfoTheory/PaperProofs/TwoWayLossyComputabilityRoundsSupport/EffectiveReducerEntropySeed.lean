import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropyLayout
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerRegisterBounds

/-! # Load the physically computed precision and height for a fixed-alphabet query -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyLayout

open RationalRegisters DyadicRounding
open ReducerEntropyQueries (Query)

variable {k l : ℕ}

def seedInstructions (q : Query k l) : List (Instruction (Register k l)) :=
  [⟨.add, constant 4, constant 0, localAt q (.inr (.inl precisionField))⟩,
    ⟨.add, constant 5, constant 0, localAt q (.inr (.inl heightField))⟩,
    ⟨.add, constant 0, constant 0, localAt q (.inr (.inl (.inl (.inl .zero))))⟩,
    ⟨.add, constant 1, constant 0, localAt q (.inr (.inl (.inl (.inl .one))))⟩,
    ⟨.add, constant 2, constant 0, localAt q (.inr (.inl (.inl (.inl .two))))⟩]

def seeded (q : Query k l) (s : RegisterState (Register k l)) : RegisterState (Register k l) :=
  sequenceResult (seedInstructions q) s

/-- The five copied settings are read from the shared canonical input
registers. The raw-log output word is supplied by the following visit. -/
theorem seeded_value (q : Query k l) (s : RegisterState (Register k l)) (hZero : s.bank (constant 0) = 0) :
    (seeded q s).bank (localAt q (.inr (.inl precisionField))) = s.bank (constant 4) ∧
    (seeded q s).bank (localAt q (.inr (.inl heightField))) = s.bank (constant 5) ∧
    (seeded q s).bank (localAt q (.inr (.inl (.inl (.inl .zero))))) = 0 ∧
    (seeded q s).bank (localAt q (.inr (.inl (.inl (.inl .one))))) = s.bank (constant 1) ∧
    (seeded q s).bank (localAt q (.inr (.inl (.inl (.inl .two))))) = s.bank (constant 2) := by
  simp [seeded, seedInstructions, sequenceResult, RegisterState.next, Instruction.execute, Function.update,
    AtanhOperation.eval, hZero]

theorem seeded_other (q : Query k l) (s : RegisterState (Register k l)) {r : Register k l}
    (hr : ∀ f, r ≠ localAt q (.inr (.inl f))) : (seeded q s).bank r = s.bank r := by
  apply sequenceResult_other
  intro x hx
  simp only [seedInstructions, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact hr _

@[simp] theorem seeded_constant (q : Query k l) (s : RegisterState (Register k l)) (i : Fin 6) :
    (seeded q s).bank (constant i) = s.bank (constant i) :=
  seeded_other q s (by intro f; rintro ⟨⟩)

theorem seeded_bank_width (q : Query k l) (s : RegisterState (Register k l)) {B : ℕ} (hBank : BankFits B s) :
    BankFits (32 * (B + 1)) (seeded q s) := by
  have hLen : (seedInstructions q).length = 5 := rfl
  simpa only [listHeight, seeded, hLen, show (2 : ℕ) ^ 5 = 32 by decide] using (fixedList_bounds (seedInstructions q) s hBank).2

private def settingFields : List InputField :=
  [precisionField, heightField, .inl (.inl .zero), .inl (.inl .one), .inl (.inl .two)]

private theorem seeded_other_round (q : Query k l) (s : RegisterState (Register k l)) {f : InputField}
    (hf : f ∉ settingFields) :
    (seeded q s).bank (localAt q (.inr (.inl f))) = s.bank (localAt q (.inr (.inl f))) := by
  apply sequenceResult_other
  intro x hx h
  apply hf
  simp only [seedInstructions, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> cases h <;> simp [settingFields]

/-- Source precision and raw-log width are the physically installed words.
All other rounding registers have fresh canonical zero values for this query. -/
theorem seeded_settings (q : Query k l) (i : Fin 3) (upper : Bool) (s : RegisterState (Register k l))
    (sources : List (Register k l)) (H bits : ℕ)
    (hZero : s.bank (constant 0) = 0) (hOne : s.bank (constant 1) = 1) (hTwo : s.bank (constant 2) = 2)
    (hTerms : s.bank (constant 4) = (bits + 2 : ℕ))
    (hHeight : s.bank (constant 5) = (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2) : ℕ))
    (hFresh : ∀ f : InputField, s.bank (localAt q (.inr (.inl f))) = 0) :
    ReducerEntropyMassVisit.Settings (layout q i upper sources) (seeded q s) H bits := by
  obtain ⟨hP, hH, hZ, hO, hT⟩ := seeded_value q s hZero
  have hField (f : InputField) (hf : f ≠ .inl input) :
      rounding q upper f = localAt q (.inr (.inl f)) := rounding_other q upper f hf
  have hP' : (seeded q s).bank (rounding q upper precisionField) = (bits + 2 : ℕ) := by
    rw [hField _ (by decide)]
    exact hP.trans hTerms
  have hH' : (seeded q s).bank (rounding q upper heightField) =
      (ReducerRawLog.rawHeight (2 * H + 1) (bits + 2) : ℕ) := by
    rw [hField _ (by decide)]
    exact hH.trans hHeight
  have hZ' : (seeded q s).bank (rounding q upper (.inl (.inl .zero))) = 0 := by
    rwa [hField _ (by decide)]
  have hO' : (seeded q s).bank (rounding q upper (.inl (.inl .one))) = 1 := by
    rw [hField _ (by decide)]
    exact hO.trans hOne
  have hT' : (seeded q s).bank (rounding q upper (.inl (.inl .two))) = 2 := by
    rw [hField _ (by decide)]
    exact hT.trans hTwo
  refine ⟨(seeded_constant q s _).trans hTerms, (seeded_constant q s _).trans hZero,
    (seeded_constant q s _).trans hOne, (seeded_constant q s _).trans hTwo,
    hP', hH', hZ', hO', hT', ?_⟩
  intro f hf
  change BernsteinRatHeight ((seeded q s).bank (rounding q upper f)) _
  let B := ReducerRawLog.rawHeight (2 * H + 1) (bits + 2)
  change BernsteinRatHeight ((seeded q s).bank (rounding q upper f)) (B + (bits + 2) + 1)
  by_cases hd : f ∈ settingFields
  · simp only [settingFields, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · rw [hP']
      exact (BernsteinRatHeight.natCast (Nat.lt_two_pow_self (n := bits + 2)).le).mono (by omega)
    · rw [hH']
      exact (BernsteinRatHeight.natCast (Nat.lt_two_pow_self (n := B)).le).mono (by omega)
    · rw [hZ']
      exact BernsteinRatHeight.zero.mono (Nat.zero_le _)
    · rw [hO']
      exact BernsteinRatHeight.one.mono (Nat.zero_le _)
    · rw [hT']
      exact (BernsteinRatHeight.natCast (n := 2) (B := 1) (by decide)).mono (by omega)
  · rw [hField f hf, seeded_other_round q s hd, hFresh f]
    exact BernsteinRatHeight.zero.mono (Nat.zero_le _)

/-- Five certified arithmetic calls perform the copies without host-level
access to the parameters' canonical rational words. -/
def seedInTime (solver : KhachiyanBinarySolver) (q : Query k l) (s : RegisterState (Register k l))
    {B : ℕ} (hBank : BankFits B s) :
    (routine solver (seedInstructions q)).Runs (memory solver s) (memory solver (seeded q s))
      (5 * stepBudget solver (32 * (B + 1)) + 1) := by
  have hTrace := ReducerThresholds.shortSequenceFits (seedInstructions q) s hBank.values hBank.held
    (B := 32 * (B + 1)) (by rfl)
  exact sequenceInPolynomialTime solver (seedInstructions q) s hTrace

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerEntropyLayout
