import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCurvatureCoordinates
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldColumnViews
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldRowView

/-! # Curvature views of the shared Bernstein field bank -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCurvatureBank

open BernsteinFieldBank (Register Persistent dimension directionDimension)
open BernsteinRowContinuation (Side)

variable {k l : ℕ} {R : Type}

abbrev Workspace (d b : ℕ) :=
  (Fin d ⊕ Fin b) ⊕ (BernsteinStencilWeight.Register ⊕ ((Fin b ⊕ (Fin b × Fin b × Fin d)) ⊕ Unit))

/-- Side-specific work registers. Both routines read the same loaded row and column bank. -/
abbrev Scratch (k l : ℕ) := Workspace (dimension k l) (k - 1) ⊕ Workspace (dimension k l) (l - 1)

abbrev Bank (k l : ℕ) := Register k l ⊕ Scratch k l

def core (e : Bank k l ↪ R) : Register k l ↪ R := (BernsteinFieldBank.pad k l (Scratch k l)).trans e

def directionInclusion (side : Side) : Fin (side.dimension k l) ↪ Fin (directionDimension k l) :=
  let le : side.dimension k l ≤ directionDimension k l := by
    cases side
    · exact le_max_left _ _
    · exact le_max_right _ _
  ⟨fun i => i.castLE le, fun _ _ h => Fin.ext (congrArg (fun i : Fin (directionDimension k l) => i.val) h)⟩

def literalKey (i : Fin 3) : Persistent := ![Persistent.zero, .one, .two] i

private theorem literalKey_injective : Function.Injective literalKey := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

private def slot (side : Side) : BernsteinCurvatureCoordinates.Field (dimension k l) (side.dimension k l) →
    Register k l ⊕ Workspace (dimension k l) (side.dimension k l)
  | .inl (.inl (.inl (.inl i))) => .inl (.columnDigit i)
  | .inl (.inl (.inl (.inr i))) => .inr (.inl (.inl i))
  | .inl (.inl (.inr (.inl i))) => .inr (.inl (.inr i))
  | .inl (.inl (.inr (.inr (.inl i)))) => .inl (.persistent (literalKey i))
  | .inl (.inl (.inr (.inr (.inr ())))) => .inl (.persistent .degree)
  | .inl (.inr (.inl f)) => .inr (.inr (.inl f))
  | .inl (.inr (.inr (.inl f))) => .inr (.inr (.inr (.inl f)))
  | .inl (.inr (.inr (.inr false))) => .inl .output
  | .inl (.inr (.inr (.inr true))) => .inr (.inr (.inr (.inr ())))
  | .inr (.inl i) => .inl (.simplexDigit i)
  | .inr (.inr (.inl i)) => .inl (.directionDigit (directionInclusion side i))
  | .inr (.inr (.inr false)) => .inl (.persistent .grid)
  | .inr (.inr (.inr true)) => .inl (.persistent .directions)

private theorem literalKey_ne_degree (i : Fin 3) : literalKey i ≠ .degree := by
  fin_cases i <;> decide

private theorem literalKey_ne_grid (i : Fin 3) : literalKey i ≠ .grid := by
  fin_cases i <;> decide

private theorem literalKey_ne_directions (i : Fin 3) : literalKey i ≠ .directions := by
  fin_cases i <;> decide

private theorem slot_injective (side : Side) :
    Function.Injective (slot (k := k) (l := l) side) := by
  rintro ((((i | i) | (i | (i | ⟨⟩))) | (f | (g | (_ | _)))) | (i | (i | (_ | _))))
    ((((j | j) | (j | (j | ⟨⟩))) | (f' | (g' | (_ | _)))) | (j | (j | (_ | _)))) h <;>
    simp_all [slot, literalKey_injective.eq_iff, (directionInclusion side).injective.eq_iff,
      literalKey_ne_degree, literalKey_ne_grid, literalKey_ne_directions,
      Ne.symm (literalKey_ne_degree _), Ne.symm (literalKey_ne_grid _), Ne.symm (literalKey_ne_directions _)]

private def forSide (side : Side) :
    Register k l ⊕ Workspace (dimension k l) (side.dimension k l) ↪ Bank k l :=
  match side with
  | .left => ⟨Sum.map id Sum.inl, by
      rintro (r | w) (r' | w') h
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · cases h
      · cases h
      · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))⟩
  | .right => ⟨Sum.map id Sum.inr, by
      rintro (r | w) (r' | w') h
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · cases h
      · cases h
      · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h))⟩

private theorem forSide_core (side : Side) (r : Register k l) : forSide side (.inl r) = .inl r := by
  cases side <;> rfl

/-- One fixed view for each direction dimension, sharing all loaded inputs and the output. -/
def view (e : Bank k l ↪ R) (side : Side) :
    BernsteinCurvatureCoordinates.Field (dimension k l) (side.dimension k l) ↪ R :=
  (⟨slot side, slot_injective side⟩ : _ ↪ _).trans ((forSide side).trans e)

def injection (side : Side) : Fin (side.dimension k l) → Fin (dimension k l) :=
  match side with
  | .left => Fin.castAdd (l - 1)
  | .right => Fin.natAdd (k - 1)

@[simp] theorem column_alias (e : Bank k l ↪ R) (side : Side) (i : Fin (dimension k l)) :
    view e side (BernsteinCurvatureCoordinates.column i) =
      BernsteinFields.columnDigit (BernsteinFieldBank.columnView (core e)) i := by
  cases side <;> rfl

@[simp] theorem simplex_alias (e : Bank k l ↪ R) (side : Side) (i : Fin (dimension k l)) :
    view e side (BernsteinCurvatureCoordinates.simplexNumerator i) =
      (BernsteinFieldBank.rowView (core e)).simplexDigit i := by
  cases side <;> rfl

@[simp] theorem direction_alias (e : Bank k l ↪ R) (side : Side) (i : Fin (side.dimension k l)) :
    view e side (BernsteinCurvatureCoordinates.directionNumerator i) =
      (BernsteinFieldBank.rowView (core e)).directionDigit side i := by
  cases side <;> rfl

@[simp] theorem grid_alias (e : Bank k l ↪ R) (side : Side) :
    view e side BernsteinCurvatureCoordinates.simplexDenominator = BernsteinFieldBank.persistent (core e) .grid := by
  cases side <;> rfl

@[simp] theorem directions_alias (e : Bank k l ↪ R) (side : Side) :
    view e side BernsteinCurvatureCoordinates.directionDenominator =
      BernsteinFieldBank.persistent (core e) .directions := by
  cases side <;> rfl

@[simp] theorem degree_alias (e : Bank k l ↪ R) (side : Side) :
    view e side BernsteinCurvatureCoordinates.degree = BernsteinFieldBank.persistent (core e) .degree := by
  cases side <;> rfl

@[simp] theorem literal_alias (e : Bank k l ↪ R) (side : Side) (i : Fin 3) :
    view e side (BernsteinCurvatureCoordinates.literal i) = BernsteinFieldBank.persistent (core e) (literalKey i) := by
  cases side <;> rfl

@[simp] theorem output_alias (e : Bank k l ↪ R) (side : Side) :
    view e side BernsteinCurvatureCoordinates.coefficient = BernsteinFieldBank.output (core e) := by
  cases side <;> rfl

private theorem forSide_eq_core (side : Side) {r : Register k l}
    {w : Register k l ⊕ Workspace (dimension k l) (side.dimension k l)} (h : forSide side w = .inl r) :
    w = .inl r :=
  (forSide side).injective (h.trans (forSide_core side r).symm)

/-- All local curvature registers, on both sides, can be cleared after a field emission. -/
noncomputable def scratch (e : Bank k l ↪ R) : List R :=
  (Finset.univ : Finset (Scratch k l)).toList.map (fun w => e (.inr w))

theorem mem_scratch (e : Bank k l ↪ R) (r : R) :
    r ∈ scratch e ↔ ∃ w, e (.inr w) = r := by
  simp [scratch, List.mem_map]

@[simp] theorem scratch_length (e : Bank k l ↪ R) : (scratch e).length = Fintype.card (Scratch k l) := by
  simp [scratch]

@[simp] theorem core_outside_scratch (e : Bank k l ↪ R) (r : Register k l) :
    core e r ∉ scratch e := by
  rw [mem_scratch]
  rintro ⟨w, he⟩
  exact Sum.inr_ne_inl (e.injective he)

theorem outside_scratch (e : Bank k l ↪ R) (r : R) (hr : ∀ z, r ≠ e z) : r ∉ scratch e := by
  rw [mem_scratch]
  rintro ⟨w, he⟩
  exact (hr (.inr w)) he.symm

variable [DecidableEq R]

/-- Every core LP slot besides the common output is preserved, including the counters,
all mode guards, and the original decoded digits. -/
theorem result_preservesCore (e : Bank k l ↪ R) (side : Side) {s : RegisterState R}
    {n N J : ℕ} {j : BernsteinLPColumn (dimension k l) n} {m : BernsteinSimplexNumerators k l N}
    {v : BernsteinDirectionNumerators (side.dimension k l) J}
    (h : BernsteinCurvatureCoordinates.Inputs (view e side) s j m v)
    (r : Register k l) (hr : r ≠ .output) :
    (BernsteinCurvatureCoordinates.result (view e side) (injection side) j s).bank (core e r) =
      s.bank (core e r) := by
  by_cases hm : ∃ f, slot side f = .inl r
  · obtain ⟨f, hf⟩ := hm
    have he : view e side f = core e r := by
      change e (forSide side (slot side f)) = e (.inl r)
      rw [hf, forSide_core]
    rw [← he]
    have out := BernsteinCurvatureCoordinates.result_inputs h (injection side)
    rcases f with ((((i | i) | (i | (i | ⟨⟩))) | (f | (g | (_ | _)))) | f)
    · exact (out.columns i).trans (h.columns i).symm
    · cases hf
    · cases hf
    · exact (out.literals i).trans (h.literals i).symm
    · exact out.degree_eq.trans h.degree_eq.symm
    · cases hf
    · cases hf
    · exact (hr (Sum.inl.inj hf).symm).elim
    · cases hf
    · exact BernsteinCurvatureCoordinates.result_preservesRaw (view e side) (injection side) j s f
  · apply BernsteinCurvatureCoordinates.result_preservesOutside
    intro f he
    exact hm ⟨f, forSide_eq_core side (e.injective he.symm)⟩

/-- A register outside the extended field bank is unchanged. This includes any
additional guards carried by the enclosing driver. -/
theorem result_preservesOutside (e : Bank k l ↪ R) (side : Side) (s : RegisterState R)
    {n : ℕ} (j : BernsteinLPColumn (dimension k l) n) (r : R) (hr : ∀ z, r ≠ e z) :
    (BernsteinCurvatureCoordinates.result (view e side) (injection side) j s).bank r = s.bank r :=
  BernsteinCurvatureCoordinates.result_preservesOutside (view e side) (injection side) j s r
    (fun f => hr (forSide side (slot side f)))

def row {n N J : ℕ} (side : Side) (m : BernsteinSimplexNumerators k l N)
    (v : BernsteinDirectionNumerators (side.dimension k l) J) : BernsteinLPRow k l n N J :=
  match side with
  | .left => .inr (m, .inr (.inl v))
  | .right => .inr (m, .inr (.inr v))

theorem result_coefficient [Fintype R] (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (side : Side) {s : RegisterState R} {n N J B : ℕ} {j : BernsteinLPColumn (dimension k l) n}
    {m : BernsteinSimplexNumerators k l N} {v : BernsteinDirectionNumerators (side.dimension k l) J}
    (h : BernsteinCurvatureCoordinates.Inputs (view e side) s j m v) (hn : 2 ≤ n)
    (M₀ ε : ℚ) (Fbar : BernsteinSimplexNumerators k l N → ℚ) (fits : BankFits B s) :
    (BernsteinCurvatureCoordinates.result (view e side) (injection side) j s).bank
      (BernsteinFieldBank.output (core e)) =
      (mkRationalBernsteinLP k l n N J hn M₀ ε Fbar).coef (row side m v) j := by
  rw [← output_alias e side]
  cases side
  · exact BernsteinCurvatureCoordinates.left_row_coefficient solver (view e .left) j m v hn M₀ ε Fbar h fits
  · exact BernsteinCurvatureCoordinates.right_row_coefficient solver (view e .right) j m v hn M₀ ε Fbar h fits

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCurvatureBank
