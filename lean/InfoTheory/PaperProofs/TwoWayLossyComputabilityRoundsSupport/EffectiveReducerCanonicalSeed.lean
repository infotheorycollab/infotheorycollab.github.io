import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerCanonicalLayout
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceEncodedHeight

/-! # The canonical metadata seed uses only the parsed source and fixed literals -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout

open RationalRegisters SourceRationalTemplate
open ReducerEntropyLayout (constant localAt probability sum)
open scoped BigOperators

/-- Every literal is fixed by the alphabet sizes and the register address. -/
def literal (k l : ℕ) : Register k l → ℚ
  | .inl _ => 0
  | .inr (.inl i) =>
      if i = 6 then rationalDualCutoff k l else if i = 7 then 1 else if i = 8 then 16 else 0
  | .inr (.inr (.inl f)) =>
      match f with
      | .alphabetSize => (k * l : ℕ)
      | .one => 1
      | .two => 2
      | .eight => 8
      | .thirtyTwo => 32
      | _ => 0
  | .inr (.inr (.inr (.inl f))) =>
      match f with
      | .one => 1
      | .two => 2
      | .three => 3
      | .four => 4
      | .five => 5
      | .eight => 8
      | .twelve => 12
      | _ => 0
  | .inr (.inr (.inr (.inr (.inl (.inl (.inr i)))))) =>
      if i = 1 then 1 else if i = 2 then 2 else if i = 3 then (k * l : ℕ) else 0
  | .inr (.inr (.inr (.inr (.inl _)))) => 0
  | .inr (.inr (.inr (.inr (.inr f)))) =>
      ReducerThresholds.loaded (k * l : ℕ) 0 0 0 0 0 f

/-- The input fields and the two writable copies of the original thresholds. -/
def seedBank (I : RationalTwoWayInput) : Register I.k I.l → ℚ
  | .inl i => fieldValue I i
  | .inr (.inl i) =>
      if i = 0 then I.binaryEncoding.length
      else if i = 1 then I.D.1
      else if i = 2 then I.D.2
      else literal I.k I.l (extra i)
  | r => literal I.k I.l r

def seed (I : RationalTwoWayInput) : RegisterState (Register I.k I.l) :=
  RegisterState.loaded (seedBank I)

@[simp] theorem seed_original (I : RationalTwoWayInput) (i : RationalField I.k I.l) :
    (seed I).bank (original i) = fieldValue I i := rfl

@[simp] theorem seed_length (I : RationalTwoWayInput) : (seed I).bank inputLength = I.binaryEncoding.length := rfl

@[simp] theorem seed_first (I : RationalTwoWayInput) : (seed I).bank firstTarget = I.D.1 := rfl

@[simp] theorem seed_second (I : RationalTwoWayInput) : (seed I).bank secondTarget = I.D.2 := rfl

@[simp] theorem seed_tolerance (I : RationalTwoWayInput) : (seed I).bank tolerance = I.tolerance := by
  exact (SourceCanonicalFields.scalar_value I 2)

@[simp] theorem seed_cutoff (I : RationalTwoWayInput) : (seed I).bank cutoff = I.penaltyCutoff := rfl

@[simp] theorem seed_maximum (I : RationalTwoWayInput) : (seed I).bank maximum = 0 := rfl

@[simp] theorem seed_one (I : RationalTwoWayInput) : (seed I).bank one = 1 := rfl

@[simp] theorem seed_sixteen (I : RationalTwoWayInput) : (seed I).bank sixteen = 16 := rfl

@[simp] theorem seed_probability (I : RationalTwoWayInput) (z : Fin I.k × Fin I.l) :
    (seed I).bank (probabilitySlot z) = I.p z := by
  rw [seed_original, SourceCanonicalFields.probability_value, Equiv.symm_apply_apply]

theorem seed_thresholds (I : RationalTwoWayInput) (f : ReducerThresholds.Register) :
    (seed I).bank (thresholdFields f) = ReducerThresholds.loaded (I.k * I.l : ℕ) 0 0 0 I.tolerance 0 f := by
  cases f <;> first | exact seed_tolerance I | rfl

theorem seed_width (I : RationalTwoWayInput) (f : ReducerNormalizedLog.WidthField)
    (h : f ≠ .height) (h' : f ≠ .terms) : (seed I).bank (widthFields f) = literal I.k I.l (widthWork f) := by
  cases f <;> first | exact False.elim (h rfl) | exact False.elim (h' rfl) | rfl

/-- The literal bound is independent of probabilities, thresholds and tolerance. -/
def literalHeight (k l : ℕ) : ℕ :=
  Finset.univ.sup (fun r : Register k l => (literal k l r).num.natAbs + (literal k l r).den)

private theorem literal_fits {k l : ℕ} (r : Register k l) :
    BernsteinRatHeight (literal k l r) (literalHeight k l) := by
  have hs : (literal k l r).num.natAbs + (literal k l r).den ≤ literalHeight k l :=
    Finset.le_sup (f := fun r => (literal k l r).num.natAbs + (literal k l r).den) (Finset.mem_univ r)
  exact ⟨(Nat.le_add_right _ _).trans (hs.trans (Nat.lt_two_pow_self.le)),
    (Nat.le_add_left _ _).trans (hs.trans (Nat.lt_two_pow_self.le))⟩

def seedHeight (I : RationalTwoWayInput) : ℕ := max (I.binaryEncoding.length + 1) (literalHeight I.k I.l)

/-- Every actual source value and the measured length fit the same word bound. -/
theorem seed_fits (I : RationalTwoWayInput) : BankFits (seedHeight I) (seed I) := by
  have originalFit (i : RationalField I.k I.l) : BernsteinRatHeight (fieldValue I i) (seedHeight I) :=
    (I.inputPayloadHeight (by unfold fieldValue; exact List.getElem_mem _)).mono (by unfold seedHeight; omega)
  have lengthFit : BernsteinRatHeight (I.binaryEncoding.length : ℚ) (seedHeight I) := by
    have h : I.binaryEncoding.length ≤ seedHeight I := by unfold seedHeight; omega
    exact (BernsteinRatHeight.natCast (h.trans (Nat.lt_two_pow_self.le)))
  have literalFit (r : Register I.k I.l) : BernsteinRatHeight (literal I.k I.l r) (seedHeight I) :=
    (literal_fits r).mono (le_max_right _ _)
  refine ⟨?_, fun _ => by simp [seed, RegisterState.loaded]⟩
  rintro (i | (j | r))
  · exact originalFit i
  · fin_cases j
    · exact lengthFit
    · change BernsteinRatHeight ((seed I).bank firstTarget) _
      rw [seed_first]
      simpa only [SourceCanonicalFields.scalar_value, Matrix.cons_val_zero, Matrix.cons_val_one] using originalFit (SourceCanonicalFields.scalar 0)
    · change BernsteinRatHeight ((seed I).bank secondTarget) _
      rw [seed_second]
      simpa only [SourceCanonicalFields.scalar_value, Matrix.cons_val_zero, Matrix.cons_val_one] using originalFit (SourceCanonicalFields.scalar 1)
    · exact literalFit (extra 3)
    · exact literalFit (extra 4)
    · exact literalFit (extra 5)
    · exact literalFit (extra 6)
    · exact literalFit (extra 7)
    · exact literalFit (extra 8)
  · exact literalFit (.inr (.inr r))

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ReducerCanonicalLayout
