import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCoordinates
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTensorFrames

/-! # Produce a grid-majorant coefficient directly from unranked digits -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinSimplexCoefficient

abbrev Tensor (d : ℕ) := BernsteinTensorWeight.Register d
abbrev Register (d : ℕ) := Tensor d ⊕ (Fin d ⊕ Unit)

abbrev numerator {d : ℕ} (i : Fin d) : Register d := .inr (.inl i)
abbrev denominator {d : ℕ} : Register d := .inr (.inr ())

instance (solver : KhachiyanBinarySolver) (d : ℕ) : DecidableEq (Stack solver (Register d)) :=
  RegisterEmbedding.stackDecidableEq solver

private def coordSlot {d : ℕ} : BernsteinCoordinates.Register d → Register d
  | .inl (.inl i) => numerator i
  | .inl (.inr i) => .inl (BernsteinTensorWeight.coordinate i)
  | .inr () => denominator

private def coordView (d : ℕ) : BernsteinCoordinates.Register d ↪ Register d := ⟨coordSlot, by
  rintro ((a | a) | ⟨⟩) ((b | b) | ⟨⟩) equal <;> simp_all [coordSlot]⟩

private def tensorView (d : ℕ) : Tensor d ↪ Register d := ⟨Sum.inl, by intro _ _ h; exact Sum.inl.inj h⟩

private def read {R V : Type} (embedding : V ↪ R) (state : RegisterState R) : RegisterState V :=
  ⟨fun r => state.bank (embedding r), state.held⟩

private theorem install_fits {R V : Type} (embedding : V ↪ R) (base : RegisterState R) (values : RegisterState V)
    {B : ℕ} (readOnly : ∀ r, BernsteinRatHeight (base.bank r) B) (updated : BankFits B values) :
    BankFits B (installed embedding base.bank values) := by
  refine ⟨?_, updated.held⟩
  intro r
  by_cases selected : ∃ v, embedding v = r
  · obtain ⟨v, rfl⟩ := selected
    rw [installed_at]
    exact updated.values v
  · rw [installed_other embedding _ _ selected]
    exact readOnly r

private def coords (solver : KhachiyanBinarySolver) (d : ℕ) : Routine (Alphabet solver (Register d)) :=
  RoutineTapeEmbedding.routine (registerWiring solver (coordView d))
    (RationalRegisters.routine solver (BernsteinCoordinates.code d false))

private def evaluate (solver : KhachiyanBinarySolver) (d : ℕ) : Routine (Alphabet solver (Register d)) :=
  RoutineTapeEmbedding.routine (registerWiring solver (tensorView d)) (BernsteinTensorWeight.signedRoutine solver true)

def routine (solver : KhachiyanBinarySolver) (d : ℕ) : Routine (Alphabet solver (Register d)) :=
  (coords solver d).followedBy (evaluate solver d)

private noncomputable def withCoordinates {d : ℕ} (s : RegisterState (Register d)) : RegisterState (Register d) :=
  let view := coordView d
  installed view s.bank (sequenceResult (BernsteinCoordinates.code d false) (read view s))

noncomputable def output {d : ℕ} (s : RegisterState (Register d)) : RegisterState (Register d) :=
  let loaded := withCoordinates s
  installed (tensorView d) loaded.bank (BernsteinTensorWeight.signedResult true (read (tensorView d) loaded))

def time (solver : KhachiyanBinarySolver) (d n B : ℕ) : ℕ :=
  let steps := (BernsteinCoordinates.code d false).length
  (steps * stepBudget solver (listHeight steps B) + 1) +
    BernsteinTensorWeight.signedTime solver d n (listHeight steps B) true

def width (d n B : ℕ) : ℕ :=
  let coordinateWidth := listHeight (BernsteinCoordinates.code d false).length B
  max coordinateWidth (BernsteinTensorWeight.signedWidth d n coordinateWidth true)

private theorem tensor_parameter {d : ℕ} (s : RegisterState (Register d)) (r : Tensor d)
    (distinct : ∀ i, r ≠ BernsteinTensorWeight.coordinate i) :
    (withCoordinates s).bank (.inl r) = s.bank (.inl r) := by
  apply installed_other (coordView d)
  rintro ⟨((i | i) | ⟨⟩), h⟩
  · exact Sum.inr_ne_inl h
  · exact distinct i (Sum.inl.inj h).symm
  · exact Sum.inr_ne_inl h

private theorem tensorInputs {k l n N : ℕ}
    (s : RegisterState (Register ((k - 1) + (l - 1)))) (m : BernsteinSimplexNumerators k l N)
    (column : BernsteinLPColumn ((k - 1) + (l - 1)) n)
    (digits : ∀ i, s.bank (numerator i) = ((m.val i).val : ℚ)) (denom : s.bank denominator = (N : ℚ))
    (indices : ∀ i, s.bank (.inl (BernsteinTensorWeight.columnDigit i)) = ((column i).val : ℚ))
    (degree : s.bank (.inl (.inl .degree)) = (n : ℚ)) (one : s.bank (.inl (.inl .one)) = 1) :
    BernsteinTensorWeight.InputFits (read (tensorView _) (withCoordinates s)) column (bernsteinSimplexPoint m) := by
  let d := (k - 1) + (l - 1)
  let view := coordView d
  let before := read view s
  let finished := sequenceResult (BernsteinCoordinates.code d false) before
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (tensor_parameter s _ (fun _ => Sum.inl_ne_inr)).trans degree
  · exact (tensor_parameter s _ (fun _ => Sum.inl_ne_inr)).trans one
  · intro i
    apply (tensor_parameter s _ ?_).trans (indices i)
    intro j h
    change Sum.inr (Sum.inr (Sum.inr i)) = (Sum.inr (Sum.inr (Sum.inl j)) : Tensor d) at h
    exact Sum.inr_ne_inl (Sum.inr.inj (Sum.inr.inj h))
  · intro i
    change (installed view s.bank finished).bank (view (BernsteinCoordinates.point i)) = _
    rw [installed_at]
    exact BernsteinCoordinates.simplex_exact m before digits denom i

theorem output_denominator {d : ℕ} (s : RegisterState (Register d)) :
    (output s).bank denominator = s.bank denominator := by
  unfold output
  rw [installed_other (tensorView d) _ _ (by rintro ⟨_, ⟨⟩⟩)]
  unfold withCoordinates
  change (installed (coordView d) s.bank _).bank ((coordView d) BernsteinCoordinates.denominator) = s.bank denominator
  rw [installed_at]
  exact (BernsteinCoordinates.coordinates_exact false (read (coordView d) s)).2.2

theorem output_constants {k l n N : ℕ}
    (s : RegisterState (Register ((k - 1) + (l - 1)))) (m : BernsteinSimplexNumerators k l N)
    (column : BernsteinLPColumn ((k - 1) + (l - 1)) n)
    (digits : ∀ i, s.bank (numerator i) = ((m.val i).val : ℚ)) (denom : s.bank denominator = (N : ℚ))
    (indices : ∀ i, s.bank (.inl (BernsteinTensorWeight.columnDigit i)) = ((column i).val : ℚ))
    (degree : s.bank (.inl (.inl .degree)) = (n : ℚ)) (one : s.bank (.inl (.inl .one)) = 1) :
    (output s).bank (.inl (.inl .degree)) = s.bank (.inl (.inl .degree)) ∧
      (output s).bank (.inl (.inl .one)) = s.bank (.inl (.inl .one)) := by
  have h := BernsteinTensorWeight.signedRetainsInputs true _ (tensorInputs s m column digits denom indices degree one)
  unfold output
  change ((installed (tensorView _) _ _).bank ((tensorView _) (.inl .degree)) = _) ∧
    ((installed (tensorView _) _ _).bank ((tensorView _) (.inl .one)) = _)
  simp only [installed_at]
  exact ⟨h.degree.trans degree.symm, h.one.trans one.symm⟩

structure Execution (solver : KhachiyanBinarySolver) {k l n N : ℕ}
    (s : RegisterState (Register ((k - 1) + (l - 1))))
    (m : BernsteinSimplexNumerators k l N) (column : BernsteinLPColumn ((k - 1) + (l - 1)) n) (B : ℕ) where
  run : (routine solver ((k - 1) + (l - 1))).Runs (memory solver s)
    (memory solver (output s)) (time solver ((k - 1) + (l - 1)) n B)
  value : (output s).bank (.inl BernsteinTensorWeight.product) =
    -(bernsteinTensorMap (fun _ => n) (bernsteinSimplexPoint m) (bernsteinUnitColumn column))
  fits : BankFits (width ((k - 1) + (l - 1)) n B) (output s)

/-- The raw numerator tapes feed the coordinate program directly. Its outputs
are the argument slots of the timed negative tensor coefficient. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) {k l n N B : ℕ}
    (s : RegisterState (Register ((k - 1) + (l - 1))))
    (m : BernsteinSimplexNumerators k l N) (column : BernsteinLPColumn ((k - 1) + (l - 1)) n)
    (digits : ∀ i, s.bank (numerator i) = ((m.val i).val : ℚ)) (denom : s.bank denominator = (N : ℚ))
    (indices : ∀ i, s.bank (.inl (BernsteinTensorWeight.columnDigit i)) = ((column i).val : ℚ))
    (degree : s.bank (.inl (.inl .degree)) = (n : ℚ)) (one : s.bank (.inl (.inl .one)) = 1)
    (seed : s.bank (.inl BernsteinTensorWeight.product) = 1) (fit : BankFits B s) : Execution solver s m column B := by
  let d := (k - 1) + (l - 1)
  let view := coordView d
  let before := read view s
  let coordinateCode := BernsteinCoordinates.code d false
  let finished := sequenceResult coordinateCode before
  let ready := withCoordinates s
  let height := listHeight coordinateCode.length B
  have readFits : BankFits B before := ⟨fun r => fit.values (view r), fit.held⟩
  have coordsFit : BankFits height finished := (fixedList_bounds coordinateCode before readFits).2
  have readyFits : BankFits height ready :=
    install_fits view s finished (fun r => (fit.values r).mono (le_listHeight _ _)) coordsFit
  have first := registerRunFromInTime solver view (RationalRegisters.routine solver coordinateCode) s
    (BernsteinCoordinates.inTime solver false before readFits) (fun _ => rfl) rfl
  let tensor := read (tensorView d) ready
  have tensorFits : BankFits height tensor := ⟨fun r => readyFits.values (.inl r), readyFits.held⟩
  have values : BernsteinTensorWeight.InputFits tensor column (bernsteinSimplexPoint m) :=
    tensorInputs s m column digits denom indices degree one
  have seed' : tensor.bank BernsteinTensorWeight.product = 1 :=
    (tensor_parameter s _ (fun _ h => Sum.inl_ne_inr (Sum.inr.inj h))).trans seed
  have second := registerRunFromInTime solver (tensorView d) (BernsteinTensorWeight.signedRoutine solver true) ready
    (BernsteinTensorWeight.signedInTime solver true tensor column (bernsteinSimplexPoint m) values tensorFits)
    (fun _ => rfl) rfl
  have signedFits := BernsteinTensorWeight.signedFits solver true tensor column
    (bernsteinSimplexPoint m) values tensorFits
  refine ⟨Routine.followedByInTime _ _ first second, ?_, ?_⟩
  · change (installed (tensorView d) ready.bank (BernsteinTensorWeight.signedResult true tensor)).bank
      (tensorView d BernsteinTensorWeight.product) = _
    rw [installed_at]
    exact BernsteinTensorWeight.signed_value true tensor column (bernsteinSimplexPoint m) values seed'
  · exact install_fits (tensorView d) ready _ (fun r => (readyFits.values r).mono (le_max_left _ _))
      ⟨fun r => (signedFits.values r).mono (le_max_right _ _), fun side =>
        (signedFits.held side).trans <| Nat.add_le_add_right (Nat.mul_le_mul_left 4 (le_max_right _ _)) 7⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinSimplexCoefficient
