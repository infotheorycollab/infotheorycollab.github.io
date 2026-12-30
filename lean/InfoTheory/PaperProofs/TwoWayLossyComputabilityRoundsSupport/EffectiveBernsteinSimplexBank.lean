import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSimplexCoefficient
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldRowView

/-! # Exact simplex coefficient on the shared field bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank

variable {k l n N : ℕ} {R : Type}

abbrev SimplexBank (k l : ℕ) := Register k l ⊕ Fin (dimension k l)

private def simplexFieldSlot : BernsteinSimplexCoefficient.Register (dimension k l) → SimplexBank k l
  | .inl (.inr (.inr (.inl i))) => .inr i
  | .inl r => .inl ((objectiveView (Function.Embedding.refl (Register k l))).tensor r)
  | .inr (.inl i) => .inl (.simplexDigit i)
  | .inr (.inr ()) => .inl (.persistent .grid)

private def simplexField : BernsteinSimplexCoefficient.Register (dimension k l) ↪ SimplexBank k l :=
  ⟨simplexFieldSlot, by
    rintro ((u | (⟨⟩ | (i | j))) | (x | ⟨⟩)) ((v | (⟨⟩ | (p | q))) | (y | ⟨⟩)) h <;>
      first
      | rfl
      | cases h <;> rfl
      | exact congrArg Sum.inl ((objectiveView (Function.Embedding.refl (Register k l))).tensor.injective
          (Sum.inl.inj h))
      | cases u <;> cases h
      | cases v <;> cases h⟩

def simplexView (e : SimplexBank k l ↪ R) : BernsteinSimplexCoefficient.Register (dimension k l) ↪ R :=
  simplexField.trans e

def simplexCore (e : SimplexBank k l ↪ R) : Register k l ↪ R := Function.Embedding.inl.trans e

@[simp] theorem simplex_numerator (e : SimplexBank k l ↪ R) (i : Fin (dimension k l)) :
    simplexView e (BernsteinSimplexCoefficient.numerator i) = (rowView (simplexCore e)).simplexDigit i := rfl

@[simp] theorem simplex_denominator (e : SimplexBank k l ↪ R) :
    simplexView e BernsteinSimplexCoefficient.denominator = persistent (simplexCore e) .grid := rfl

@[simp] theorem simplex_column (e : SimplexBank k l ↪ R) (i : Fin (dimension k l)) :
    simplexView e (.inl (BernsteinTensorWeight.columnDigit i)) = BernsteinFields.columnDigit (columnView (simplexCore e)) i :=
  rfl

@[simp] theorem simplex_output (e : SimplexBank k l ↪ R) :
    simplexView e (.inl BernsteinTensorWeight.product) = output (simplexCore e) := rfl

variable [DecidableEq R] [Fintype R]

private def seedCode (e : SimplexBank k l ↪ R) : List (Instruction R) :=
  [⟨.mul, persistent (simplexCore e) .one, persistent (simplexCore e) .one, output (simplexCore e)⟩]

private def seeded (e : SimplexBank k l ↪ R) (s : RegisterState R) : RegisterState R :=
  sequenceResult (seedCode e) s

def simplexCoefficientRoutine (solver : KhachiyanBinarySolver) (e : SimplexBank k l ↪ R) :
    Routine (Alphabet solver R) :=
  (routine solver (seedCode e)).followedBy (RoutineTapeEmbedding.routine (registerWiring solver (simplexView e))
    (BernsteinSimplexCoefficient.routine solver (dimension k l)))

noncomputable def simplexCoefficientResult (e : SimplexBank k l ↪ R) (s : RegisterState R) : RegisterState R :=
  let p := seeded e s
  let f := simplexView e
  installed f p.bank (BernsteinSimplexCoefficient.output ⟨fun r => p.bank (f r), p.held⟩)

def simplexCoefficientTime (solver : KhachiyanBinarySolver) (k l n B : ℕ) : ℕ :=
  (stepBudget solver (listHeight 1 B) + 1) +
    BernsteinSimplexCoefficient.time solver (dimension k l) n (listHeight 1 B)

def simplexCoefficientWidth (k l n B : ℕ) : ℕ :=
  listHeight 1 B + BernsteinSimplexCoefficient.width (dimension k l) n (listHeight 1 B)

omit [Fintype R] in
private theorem seeded_other (e : SimplexBank k l ↪ R) (s : RegisterState R) (r : R)
    (h : r ≠ output (simplexCore e)) : (seeded e s).bank r = s.bank r := by
  simp [seeded, seedCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, Function.update_of_ne h]

omit [Fintype R] in
theorem simplexCoefficient_preservesOutside (e : SimplexBank k l ↪ R) (s : RegisterState R)
    (r : R) (h : r ∉ Set.range (simplexView e)) : (simplexCoefficientResult e s).bank r = s.bank r :=
  (installed_other (simplexView e) _ _ h).trans
    (seeded_other e s r (fun eq => h ⟨.inl BernsteinTensorWeight.product, (simplex_output e).trans eq.symm⟩))

omit [Fintype R] in
theorem simplexCoefficient_preservesConstants (e : SimplexBank k l ↪ R) (s : RegisterState R)
    (m : BernsteinSimplexNumerators k l N) (column : BernsteinLPColumn (dimension k l) n)
    (digits : ∀ i, s.bank ((rowView (simplexCore e)).simplexDigit i) = ((m.val i).val : ℚ))
    (denom : s.bank (persistent (simplexCore e) .grid) = (N : ℚ))
    (indices : ∀ i, s.bank (BernsteinFields.columnDigit (columnView (simplexCore e)) i) = ((column i).val : ℚ))
    (degree : s.bank (persistent (simplexCore e) .degree) = (n : ℚ))
    (one : s.bank (persistent (simplexCore e) .one) = 1) :
    let z := simplexCoefficientResult e s
    z.bank (persistent (simplexCore e) .grid) = s.bank (persistent (simplexCore e) .grid) ∧
      z.bank (persistent (simplexCore e) .degree) = s.bank (persistent (simplexCore e) .degree) ∧
      z.bank (persistent (simplexCore e) .one) = s.bank (persistent (simplexCore e) .one) := by
  let a := simplexView e
  let seed := seeded e s
  let localState : RegisterState (BernsteinSimplexCoefficient.Register (dimension k l)) :=
    ⟨fun r => seed.bank (a r), seed.held⟩
  have keep (r : BernsteinSimplexCoefficient.Register (dimension k l))
      (h : r ≠ .inl BernsteinTensorWeight.product) : localState.bank r = s.bank (a r) :=
    seeded_other e s (a r) (fun eq => h (a.injective (eq.trans (simplex_output e).symm)))
  have hDegree : localState.bank (.inl (.inl .degree)) = (n : ℚ) :=
    (keep _ (fun h => Sum.inl_ne_inr (Sum.inl.inj h))).trans degree
  have hOne : localState.bank (.inl (.inl .one)) = 1 :=
    (keep _ (fun h => Sum.inl_ne_inr (Sum.inl.inj h))).trans one
  have hRaw (i : Fin (dimension k l)) : localState.bank (BernsteinSimplexCoefficient.numerator i) = ((m.val i).val : ℚ) :=
    (keep _ Sum.inr_ne_inl).trans (digits i)
  have hCol (i : Fin (dimension k l)) :
      localState.bank (.inl (BernsteinTensorWeight.columnDigit i)) = ((column i).val : ℚ) :=
    (keep _ (fun h => Sum.inr_ne_inl (Sum.inr.inj (Sum.inl.inj h)))).trans (indices i)
  have hDen : localState.bank BernsteinSimplexCoefficient.denominator = (N : ℚ) :=
    (keep _ Sum.inr_ne_inl).trans denom
  have constants := BernsteinSimplexCoefficient.output_constants localState m column hRaw hDen hCol hDegree hOne
  change ((installed a seed.bank _).bank (a BernsteinSimplexCoefficient.denominator) = _) ∧
    ((installed a seed.bank _).bank (a (.inl (.inl .degree))) = _) ∧
    ((installed a seed.bank _).bank (a (.inl (.inl .one))) = _)
  simp only [installed_at]
  exact ⟨(BernsteinSimplexCoefficient.output_denominator localState).trans (keep _ Sum.inr_ne_inl),
    constants.1.trans (keep _ (fun h => Sum.inl_ne_inr (Sum.inl.inj h))),
    constants.2.trans (keep _ (fun h => Sum.inl_ne_inr (Sum.inl.inj h)))⟩

noncomputable def simplexCoefficientInTime (solver : KhachiyanBinarySolver) (e : SimplexBank k l ↪ R)
    (s : RegisterState R) (m : BernsteinSimplexNumerators k l N) (column : BernsteinLPColumn (dimension k l) n)
    {B : ℕ} (height : BankFits B s)
    (digits : ∀ i, s.bank ((rowView (simplexCore e)).simplexDigit i) = ((m.val i).val : ℚ))
    (denom : s.bank (persistent (simplexCore e) .grid) = (N : ℚ))
    (indices : ∀ i, s.bank (BernsteinFields.columnDigit (columnView (simplexCore e)) i) = ((column i).val : ℚ))
    (degree : s.bank (persistent (simplexCore e) .degree) = (n : ℚ))
    (one : s.bank (persistent (simplexCore e) .one) = 1) :
    (simplexCoefficientRoutine solver e).Runs (memory solver s) (memory solver (simplexCoefficientResult e s))
      (simplexCoefficientTime solver k l n B) ×
      PLift (BankFits (simplexCoefficientWidth k l n B) (simplexCoefficientResult e s) ∧
        (simplexCoefficientResult e s).bank (output (simplexCore e)) =
          -(bernsteinTensorMap (fun _ => n) (bernsteinSimplexPoint m) (bernsteinUnitColumn column))) := by
  let u := seeded e s
  let f := simplexView e
  let z : RegisterState (BernsteinSimplexCoefficient.Register (dimension k l)) := ⟨fun r => u.bank (f r), u.held⟩
  have fit : BankFits (listHeight 1 B) u := (fixedList_bounds (seedCode e) s height).2
  have zFit : BankFits (listHeight 1 B) z := ⟨fun r => fit.values (f r), fit.held⟩
  have keep (r : BernsteinSimplexCoefficient.Register (dimension k l))
      (h : r ≠ .inl BernsteinTensorWeight.product) : z.bank r = s.bank (f r) :=
    seeded_other e s (f r) (fun eq => h (f.injective (eq.trans (simplex_output e).symm)))
  have raw (i : Fin (dimension k l)) : z.bank (BernsteinSimplexCoefficient.numerator i) = ((m.val i).val : ℚ) :=
    (keep _ Sum.inr_ne_inl).trans (digits i)
  have dNom : z.bank BernsteinSimplexCoefficient.denominator = (N : ℚ) := (keep _ Sum.inr_ne_inl).trans denom
  have cols (i : Fin (dimension k l)) : z.bank (.inl (BernsteinTensorWeight.columnDigit i)) = ((column i).val : ℚ) :=
    (keep _ (fun h => Sum.inr_ne_inl (Sum.inr.inj (Sum.inl.inj h)))).trans (indices i)
  have nDegree : z.bank (.inl (.inl .degree)) = (n : ℚ) :=
    (keep _ (fun h => Sum.inl_ne_inr (Sum.inl.inj h))).trans degree
  have zOne : z.bank (.inl (.inl .one)) = 1 := (keep _ (fun h => Sum.inl_ne_inr (Sum.inl.inj h))).trans one
  have product : z.bank (.inl BernsteinTensorWeight.product) = 1 := by
    change u.bank (output (simplexCore e)) = _
    simp [u, seeded, seedCode, sequenceResult_bank, Instruction.execute, AtanhOperation.eval, one]
  have second := BernsteinSimplexCoefficient.inTime solver z m column raw dNom cols nDegree zOne product zFit
  have first := fixedListInTime solver (seedCode e) s height
  have lifted := registerRunFromInTime solver f (BernsteinSimplexCoefficient.routine solver (dimension k l)) u
    second.run (fun _ => rfl) rfl
  have run := Routine.followedByInTime _ _ first lifted
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · have len : (seedCode e).length = 1 := rfl
    simpa only [simplexCoefficientRoutine, simplexCoefficientResult, simplexCoefficientTime, len, Nat.one_mul, u, f, z] using run
  · refine ⟨?_, fun side => (second.fits.held side).trans <| Nat.add_le_add_right
      (Nat.mul_le_mul_left 4 (Nat.le_add_left _ _)) 7⟩
    intro r
    change BernsteinRatHeight ((installed f u.bank (BernsteinSimplexCoefficient.output z)).bank r) _
    by_cases used : r ∈ Set.range f
    · obtain ⟨q, rfl⟩ := used
      rw [installed_at]
      exact (second.fits.values q).mono (Nat.le_add_left _ _)
    · rw [installed_other f _ _ used]
      exact (fit.values r).mono (Nat.le_add_right _ _)
  · change (installed f u.bank (BernsteinSimplexCoefficient.output z)).bank (f (.inl BernsteinTensorWeight.product)) = _
    rw [installed_at]
    exact second.value

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank
