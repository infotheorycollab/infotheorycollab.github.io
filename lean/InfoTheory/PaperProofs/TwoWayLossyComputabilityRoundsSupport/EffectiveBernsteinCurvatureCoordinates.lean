import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCoordinates
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinCurvatureExecution

/-! # Bernstein curvature coefficients from loaded row numerators -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCurvatureCoordinates

variable {d b k l : ℕ} {R : Type} [DecidableEq R] [Fintype R]

abbrev Field (d b : ℕ) := BernsteinCurvatureExecution.Field d b ⊕ (Fin d ⊕ (Fin b ⊕ Bool))

abbrev simplexNumerator (i : Fin d) : Field d b := .inr (.inl i)
abbrev directionNumerator (i : Fin b) : Field d b := .inr (.inr (.inl i))
abbrev simplexDenominator : Field d b := .inr (.inr (.inr false))
abbrev directionDenominator : Field d b := .inr (.inr (.inr true))
abbrev column (i : Fin d) : Field d b := .inl (BernsteinCurvatureExecution.column i)
abbrev degree : Field d b := .inl BernsteinCurvatureExecution.degree
abbrev literal (i : Fin 3) : Field d b := .inl (BernsteinCurvatureExecution.literal i)
abbrev coefficient : Field d b := .inl BernsteinCurvatureExecution.coefficient

abbrev curvatureAddress (a : Field d b ↪ R) : BernsteinCurvatureExecution.Field d b ↪ R :=
  ⟨fun f => a (.inl f), fun _ _ h => Sum.inl.inj (a.injective h)⟩

private def simplexField : BernsteinCoordinates.Register d → Field d b
  | .inl (.inl i) => simplexNumerator i
  | .inl (.inr i) => .inl (BernsteinCurvatureExecution.point i)
  | .inr () => simplexDenominator

private def directionField : BernsteinCoordinates.Register b → Field d b
  | .inl (.inl i) => directionNumerator i
  | .inl (.inr i) => .inl (BernsteinCurvatureExecution.direction i)
  | .inr () => directionDenominator

abbrev simplexAddress (a : Field d b ↪ R) : BernsteinCoordinates.Register d ↪ R :=
  ⟨fun f => a (simplexField f), by
    rintro ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) h <;>
      have he := a.injective h <;>
      simp only [simplexField, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he ⊢ <;>
      assumption⟩

abbrev directionAddress (a : Field d b ↪ R) : BernsteinCoordinates.Register b ↪ R :=
  ⟨fun f => a (directionField f), by
    rintro ((i | i) | ⟨⟩) ((j | j) | ⟨⟩) h <;>
      have he := a.injective h <;>
      simp only [directionField, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he ⊢ <;>
      assumption⟩

open BernsteinCurvatureExecution (selected selected_fits)

private noncomputable def coordinateStage {m : ℕ} (e : BernsteinCoordinates.Register m ↪ R)
    (direction : Bool) (s : RegisterState R) : RegisterState R :=
  installed e s.bank (sequenceResult (BernsteinCoordinates.code m direction) (selected e s))

private def coordinateRoutine {m : ℕ} (solver : KhachiyanBinarySolver)
    (e : BernsteinCoordinates.Register m ↪ R) (direction : Bool) : Routine (Alphabet solver R) :=
  RoutineTapeEmbedding.routine (registerWiring solver e)
    (RationalRegisters.routine solver (BernsteinCoordinates.code m direction))

def coordinateWidth (m : ℕ) (direction : Bool) (B : ℕ) : ℕ :=
  listHeight (BernsteinCoordinates.code m direction).length B

def coordinateTime (solver : KhachiyanBinarySolver) (m : ℕ) (direction : Bool) (B : ℕ) : ℕ :=
  (BernsteinCoordinates.code m direction).length * stepBudget solver (coordinateWidth m direction B) + 1

omit [DecidableEq R] [Fintype R] in
private theorem coordinate_fits {m : ℕ} (e : BernsteinCoordinates.Register m ↪ R)
    (direction : Bool) {s : RegisterState R} {B : ℕ} (h : BankFits B s) :
    BankFits (coordinateWidth m direction B) (coordinateStage e direction s) := by
  let code := BernsteinCoordinates.code m direction
  let z := sequenceResult code (selected e s)
  have hz := (fixedList_bounds code (selected e s) (selected_fits e h)).2
  refine ⟨?_, hz.held⟩
  intro r
  by_cases inside : ∃ i, e i = r
  · obtain ⟨i, rfl⟩ := inside
    change BernsteinRatHeight ((installed e s.bank z).bank (e i)) _
    rw [installed_at]
    exact hz.values i
  · change BernsteinRatHeight ((installed e s.bank z).bank r) _
    rw [installed_other e _ _ inside]
    exact (h.values r).mono (le_listHeight _ _)

omit [DecidableEq R] [Fintype R] in
private theorem coordinate_preserves {m : ℕ} (e : BernsteinCoordinates.Register m ↪ R)
    (direction : Bool) (s : RegisterState R) (r : R)
    (h : ∀ i, r ≠ e (BernsteinCoordinates.point i)) :
    (coordinateStage e direction s).bank r = s.bank r := by
  by_cases inside : ∃ i, e i = r
  · obtain ⟨i, rfl⟩ := inside
    rw [coordinateStage, installed_at]
    obtain ⟨_, hp, hd⟩ := BernsteinCoordinates.coordinates_exact direction (selected e s)
    rcases i with ((i | i) | ⟨⟩)
    · exact hp i
    · exact (h i rfl).elim
    · exact hd
  · exact installed_other e _ _ inside

private noncomputable def coordinateInTime {m : ℕ} (solver : KhachiyanBinarySolver)
    (e : BernsteinCoordinates.Register m ↪ R) (direction : Bool) {s : RegisterState R} {B : ℕ}
    (h : BankFits B s) :
    (coordinateRoutine solver e direction).Runs (memory solver s)
      (memory solver (coordinateStage e direction s)) (coordinateTime solver m direction B) :=
  registerRunFromInTime solver e (RationalRegisters.routine solver (BernsteinCoordinates.code m direction))
    s (BernsteinCoordinates.inTime solver direction (selected e s) (selected_fits e h)) (fun _ => rfl) rfl

abbrev Dimension (k l : ℕ) := (k - 1) + (l - 1)

structure Inputs (a : Field (Dimension k l) b ↪ R) (s : RegisterState R) {n N J : ℕ}
    (j : BernsteinLPColumn (Dimension k l) n) (m : BernsteinSimplexNumerators k l N)
    (v : BernsteinDirectionNumerators b J) : Prop where
  degree_eq : s.bank (a degree) = (n : ℚ)
  literals : ∀ i, s.bank (a (literal i)) = (i.val : ℚ)
  columns : ∀ i, s.bank (a (column i)) = ((j i).val : ℚ)
  simplexWords : ∀ i, s.bank (a (simplexNumerator i)) = ((m.val i).val : ℚ)
  simplexDen : s.bank (a simplexDenominator) = (N : ℚ)
  directionWords : ∀ i, s.bank (a (directionNumerator i)) = ((v.val i).val : ℚ)
  directionDen : s.bank (a directionDenominator) = (J : ℚ)

noncomputable def simplexReady (a : Field d b ↪ R) (s : RegisterState R) : RegisterState R :=
  coordinateStage (simplexAddress a) false s

noncomputable def ready (a : Field d b ↪ R) (s : RegisterState R) : RegisterState R :=
  coordinateStage (directionAddress a) true (simplexReady a s)

omit [DecidableEq R] [Fintype R] in
private theorem simplex_preserves (a : Field d b ↪ R) (s : RegisterState R)
    {r : R} (hr : ∀ i, r ≠ a (.inl (BernsteinCurvatureExecution.point i))) :
    (simplexReady a s).bank r = s.bank r :=
  coordinate_preserves (simplexAddress a) false s r hr

omit [DecidableEq R] [Fintype R] in
private theorem direction_preserves (a : Field d b ↪ R) (s : RegisterState R)
    {r : R} (hr : ∀ i, r ≠ a (.inl (BernsteinCurvatureExecution.direction i))) :
    (ready a s).bank r = (simplexReady a s).bank r :=
  coordinate_preserves (directionAddress a) true (simplexReady a s) r hr

omit [DecidableEq R] [Fintype R] in
private theorem ready_preserves (a : Field d b ↪ R) (s : RegisterState R) {r : R}
    (hs : ∀ i, r ≠ a (.inl (BernsteinCurvatureExecution.point i)))
    (hd : ∀ i, r ≠ a (.inl (BernsteinCurvatureExecution.direction i))) :
    (ready a s).bank r = s.bank r :=
  (direction_preserves a s hd).trans (simplex_preserves a s hs)

omit [DecidableEq R] [Fintype R] in
theorem ready_inputs {a : Field (Dimension k l) b ↪ R} {s : RegisterState R} {n N J : ℕ}
    {j : BernsteinLPColumn (Dimension k l) n} {m : BernsteinSimplexNumerators k l N}
    {v : BernsteinDirectionNumerators b J} (h : Inputs a s j m v) :
    BernsteinCurvatureExecution.Inputs (curvatureAddress a) (ready a s) n j
      (bernsteinSimplexPoint m) (bernsteinDirectionPoint v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (ready_preserves a s (r := a degree) (fun _ he => nomatch a.injective he)
      (fun _ he => nomatch a.injective he)).trans h.degree_eq
  · intro i
    exact (ready_preserves a s (r := a (literal i)) (fun _ he => nomatch a.injective he)
      (fun _ he => nomatch a.injective he)).trans (h.literals i)
  · intro i
    exact (ready_preserves a s (r := a (column i)) (fun _ he => nomatch a.injective he)
      (fun _ he => nomatch a.injective he)).trans (h.columns i)
  · intro i
    change (ready a s).bank (a (.inl (BernsteinCurvatureExecution.point i))) = _
    rw [direction_preserves a s (r := a (.inl (BernsteinCurvatureExecution.point i)))
      (fun _ he => nomatch a.injective he)]
    let e := simplexAddress a
    change (coordinateStage e false s).bank (e (BernsteinCoordinates.point i)) = _
    rw [coordinateStage, installed_at]
    exact BernsteinCoordinates.simplex_exact m (selected e s) h.simplexWords h.simplexDen i
  · intro i
    let e := directionAddress a
    change (coordinateStage e true (simplexReady a s)).bank (e (BernsteinCoordinates.point i)) = _
    rw [coordinateStage, installed_at]
    refine BernsteinCoordinates.direction_exact v (selected e (simplexReady a s)) ?_ ?_ i
    · intro i
      exact (simplex_preserves a s (r := a (directionNumerator i))
        (fun _ => a.injective.ne Sum.inr_ne_inl)).trans (h.directionWords i)
    · exact (simplex_preserves a s (r := a directionDenominator)
        (fun _ => a.injective.ne Sum.inr_ne_inl)).trans h.directionDen

noncomputable def result (a : Field d b ↪ R) (ι : Fin b → Fin d) {n : ℕ}
    (j : BernsteinLPColumn d n) (s : RegisterState R) : RegisterState R :=
  BernsteinCurvatureExecution.result (curvatureAddress a) ι j (ready a s)

def routine (solver : KhachiyanBinarySolver) (a : Field d b ↪ R) (ι : Fin b → Fin d) :
    Routine (Alphabet solver R) :=
  (coordinateRoutine solver (simplexAddress a) false).followedBy
    ((coordinateRoutine solver (directionAddress a) true).followedBy
      (BernsteinCurvatureExecution.routine solver (curvatureAddress a) ι))

def readyWidth (d b B : ℕ) : ℕ := coordinateWidth b true (coordinateWidth d false B)

def width (ι : Fin b → Fin d) (n B : ℕ) : ℕ :=
  BernsteinCurvatureExecution.width ι n (readyWidth d b B)

def time (solver : KhachiyanBinarySolver) (ι : Fin b → Fin d) (n B : ℕ) : ℕ :=
  coordinateTime solver d false B + (coordinateTime solver b true (coordinateWidth d false B) +
    BernsteinCurvatureExecution.time solver ι n (readyWidth d b B))

structure Execution (solver : KhachiyanBinarySolver) (a : Field (Dimension k l) b ↪ R)
    (ι : Fin b → Fin (Dimension k l)) {n N J : ℕ} (j : BernsteinLPColumn (Dimension k l) n)
    (s : RegisterState R) (B : ℕ) (hn : 2 ≤ n)
    (m : BernsteinSimplexNumerators k l N) (v : BernsteinDirectionNumerators b J) where
  run : (routine solver a ι).Runs (memory solver s) (memory solver (result a ι j s)) (time solver ι n B)
  fits : BankFits (width ι n B) (result a ι j s)
  exact_coefficient : (result a ι j s).bank (a coefficient) =
    bernsteinCurvatureMap n hn ι (bernsteinSimplexPoint m) (bernsteinDirectionPoint v) (bernsteinUnitColumn j)

/-- Evaluate both exact coordinate vectors in the curvature circuit's input slots and
run the existing stencil and contraction circuit on the shared register bank. -/
noncomputable def inTime (solver : KhachiyanBinarySolver) (a : Field (Dimension k l) b ↪ R)
    (ι : Fin b → Fin (Dimension k l)) {n N J B : ℕ} {j : BernsteinLPColumn (Dimension k l) n}
    {s : RegisterState R} {m : BernsteinSimplexNumerators k l N} {v : BernsteinDirectionNumerators b J}
    (h : Inputs a s j m v) (hn : 2 ≤ n) (fit : BankFits B s) :
    Execution solver a ι j s B hn m v := by
  have hs := coordinate_fits (simplexAddress a) false fit
  have hd := coordinate_fits (directionAddress a) true hs
  let actual := BernsteinCurvatureExecution.inTime solver (curvatureAddress a) ι (ready_inputs h) hn hd
  exact ⟨Routine.followedByInTime _ _ (coordinateInTime solver (simplexAddress a) false fit)
    (Routine.followedByInTime _ _ (coordinateInTime solver (directionAddress a) true hs) actual.run),
    actual.fits, actual.exact_coefficient⟩

omit [Fintype R] in
theorem result_preservesOutside (a : Field d b ↪ R) (ι : Fin b → Fin d) {n : ℕ}
    (j : BernsteinLPColumn d n) (s : RegisterState R) (r : R) (hr : ∀ f, r ≠ a f) :
    (result a ι j s).bank r = s.bank r :=
  (BernsteinCurvatureExecution.result_preservesOutside (curvatureAddress a) ι j (ready a s) r
    (fun f => hr (.inl f))).trans (ready_preserves a s (fun _ => hr _) (fun _ => hr _))

omit [Fintype R] in
theorem result_preservesRaw (a : Field d b ↪ R) (ι : Fin b → Fin d) {n : ℕ}
    (j : BernsteinLPColumn d n) (s : RegisterState R) (f : Fin d ⊕ (Fin b ⊕ Bool)) :
    (result a ι j s).bank (a (.inr f)) = s.bank (a (.inr f)) :=
  (BernsteinCurvatureExecution.result_preservesOutside (curvatureAddress a) ι j (ready a s) _
    (fun _ => a.injective.ne Sum.inr_ne_inl)).trans
      (ready_preserves a s (fun _ => a.injective.ne Sum.inr_ne_inl)
        (fun _ => a.injective.ne Sum.inr_ne_inl))

omit [Fintype R] in
theorem result_inputs {a : Field (Dimension k l) b ↪ R} {s : RegisterState R} {n N J : ℕ}
    {j : BernsteinLPColumn (Dimension k l) n} {m : BernsteinSimplexNumerators k l N}
    {v : BernsteinDirectionNumerators b J} (h : Inputs a s j m v) (ι : Fin b → Fin (Dimension k l)) :
    Inputs a (result a ι j s) j m v := by
  have hc := BernsteinCurvatureExecution.result_inputs (ready_inputs h) ι
  exact ⟨hc.degree, hc.literals, hc.columns,
    fun i => (result_preservesRaw a ι j s _).trans (h.simplexWords i),
    (result_preservesRaw a ι j s _).trans h.simplexDen,
    fun i => (result_preservesRaw a ι j s _).trans (h.directionWords i),
    (result_preservesRaw a ι j s _).trans h.directionDen⟩

theorem left_row_coefficient (solver : KhachiyanBinarySolver) {n N J B : ℕ}
    (a : Field (Dimension k l) (k - 1) ↪ R) {s : RegisterState R}
    (j : BernsteinLPColumn (Dimension k l) n) (m : BernsteinSimplexNumerators k l N)
    (v : BernsteinDirectionNumerators (k - 1) J) (hn : 2 ≤ n) (M₀ ε : ℚ)
    (Fbar : BernsteinSimplexNumerators k l N → ℚ)
    (h : Inputs a s j m v) (fit : BankFits B s) :
    (result a (Fin.castAdd (l - 1)) j s).bank (a coefficient) =
      (mkRationalBernsteinLP k l n N J hn M₀ ε Fbar).coef (.inr (m, .inr (.inl v))) j :=
  (inTime solver a (Fin.castAdd (l - 1)) h hn fit).exact_coefficient

theorem right_row_coefficient (solver : KhachiyanBinarySolver) {n N J B : ℕ}
    (a : Field (Dimension k l) (l - 1) ↪ R) {s : RegisterState R}
    (j : BernsteinLPColumn (Dimension k l) n) (m : BernsteinSimplexNumerators k l N)
    (v : BernsteinDirectionNumerators (l - 1) J) (hn : 2 ≤ n) (M₀ ε : ℚ)
    (Fbar : BernsteinSimplexNumerators k l N → ℚ)
    (h : Inputs a s j m v) (fit : BankFits B s) :
    (result a (Fin.natAdd (k - 1)) j s).bank (a coefficient) =
      (mkRationalBernsteinLP k l n N J hn M₀ ε Fbar).coef (.inr (m, .inr (.inr v))) j :=
  (inTime solver a (Fin.natAdd (k - 1)) h hn fit).exact_coefficient

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinCurvatureCoordinates
