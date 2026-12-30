import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinOriginalHeaders

/-! # Materialize and solve the complete Bernstein matrix on the source tapes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open LPFieldProducer
open BernsteinFieldBank.Prefix
open SourceRationalTemplate (words)
open scoped BigOperators

private def matrixWiring (solver : KhachiyanBinarySolver) (k l : ℕ) :
    RoutineTapeEmbedding.Layout (StreamAlphabet solver (PhysicalBank k l)) (SourceAlphabet solver k l) where
  tape := Function.Embedding.inr
  alphabet _ := Equiv.refl _

noncomputable def originalSetupRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) :
    Routine (SourceAlphabet solver k l) :=
  (sourceLoadRoutine solver k l).followedBy
    ((slopeEmitRoutine solver k l).followedBy
      ((slopeSolverRoutine solver k l).followedBy
        ((slopeFinishRoutine solver k l).followedBy (initialBankRoutine solver k l))))

noncomputable def originalSetupTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) : ℕ :=
  SourceCanonicalParsing.measuredTime I (fun _ => []) +
    (TapeTemplate.stepBound (SourceSlopeLP.requestTemplate I.k I.l) (words I) +
      (solverTime solver (SourceSlopeLP.program I) +
        ((3 * (encodeRational (SourceSlopeLP.slope I hk hl)).length + 5) + initialBankTime I.k I.l)))

noncomputable def originalSetupInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) (hD : 0 ≤ I.D) :
    (originalSetupRoutine solver I.k I.l).Runs (sourceLoadStart solver I) (initialBankFinish solver I hk hl)
      (originalSetupTime solver I hk hl) :=
  Routine.followedByInTime _ _ (sourceLoadInTime solver I)
    (Routine.followedByInTime _ _ (slopeEmitInTime solver I)
      (Routine.followedByInTime _ _ (slopeSolveInTime solver I hk hl hD)
        (Routine.followedByInTime _ _ (slopeFinishInTime solver I hk hl) (initialBankInTime solver I hk hl))))

noncomputable def originalMatrixRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l) :
    Routine (SourceAlphabet solver k l) :=
  RoutineTapeEmbedding.routine (matrixWiring solver k l)
    ((originalHeaderRoutine solver k l).followedBy (headerToSolverRoutine solver (physicalMatrixSetup k l) ix iy))

/-- The source program consists of exactly the parser, slope calculation,
fixed initializers, header generator, two physical matrix loops and LP calls. -/
noncomputable def originalSolverRoutine (solver : KhachiyanBinarySolver) (k l : ℕ) (ix : Fin k) (iy : Fin l) :
    Routine (SourceAlphabet solver k l) :=
  (originalSetupRoutine solver k l).followedBy (originalMatrixRoutine solver k l ix iy)

noncomputable def originalMatrix (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (hn : 2 ≤ (originalBernsteinMesh I hk hl).n) :
    RationalBernsteinLP I.k I.l (originalBernsteinMesh I hk hl).n
      (originalBernsteinMesh I hk hl).N (originalBernsteinMesh I hk hl).J :=
  let r := originalBernsteinMesh I hk hl
  bernsteinComputedMatrix r.n r.N r.J hn (Nat.clog 2 (I.k * I.l)) I.tolerance I.p I.d₁ I.d₂ I.D

noncomputable def originalMatrixFinal (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l)
    [Nonempty (Fin I.k)] [Nonempty (Fin I.l)] (ix : Fin I.k) (iy : Fin I.l)
    (hn : 2 ≤ (originalBernsteinMesh I hk hl).n) : RegisterState (PhysicalBank I.k I.l) :=
  let e := physicalFields I.k I.l
  let a := physicalMatrixSetup I.k I.l
  let r := originalBernsteinMesh I hk hl
  let S := r.n + r.N + r.J
  let B := initialWidth I.k I.l I.binaryEncoding.length
  let H := computedFieldHeight I.k I.l a.terminalSteps 0 a.columnSteps B S
  let L := BernsteinTerminalSetup.massHeight I.k I.l B r.N
  let t := BernsteinTerminalSetup.result a.link.terminal (originalHeaderState I hk hl) I.tolerance
  let ready := computedSetupResult a.workspace a.terminalSteps 0 a.columnSteps t
  let initial := initialized (counters e) (clearedFieldState e ready)
  let field := encodeField (n := r.n) (N := r.N) (J := r.J) e ix iy H L (binaryPrecision (I.tolerance / 64))
  afterFields (visit e) field initial (originalMatrix I hk hl hn).toEncoded.entries.length

noncomputable def originalMatrixTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (ix : Fin I.k) (iy : Fin I.l) (hn : 2 ≤ (originalBernsteinMesh I hk hl).n) : ℕ :=
  let e := physicalFields I.k I.l
  let a := physicalMatrixSetup I.k I.l
  let r := originalBernsteinMesh I hk hl
  let S := r.n + r.N + r.J
  let B := initialWidth I.k I.l I.binaryEncoding.length
  let H := computedFieldHeight I.k I.l a.terminalSteps 0 a.columnSteps B S
  let L := BernsteinTerminalSetup.massHeight I.k I.l B r.N
  let b := binaryPrecision (I.tolerance / 64)
  let lp := (originalMatrix I hk hl hn).toEncoded
  (initialWidthTime solver I.k I.l I.binaryEncoding.length +
    (fieldLiteralsTime I.k I.l B + streamBudget solver I.k I.l B S)) +
    (BernsteinTerminalSetup.time solver a.link.terminal (height I.k I.l B S) +
      (computedSetupTime solver a.workspace a.terminalSteps 0 a.columnSteps B S +
        (clearFieldTime solver e H + (startMatrixTime solver H +
          solveMatrixTime solver (visit e) lp (fieldWidth solver e ix iy r.n H L b) (fieldTime solver e ix iy r.n H L b)))))

noncomputable def originalSolverFinish (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (ix : Fin I.k) (iy : Fin I.l) (hn : 2 ≤ (originalBernsteinMesh I hk hl).n) : SourceTapes solver I.k I.l :=
  RoutineTapeEmbedding.tapes (matrixWiring solver I.k I.l) (initialBankFinish solver I hk hl)
    (withReply solver (originalMatrixFinal I hk hl ix iy hn) (originalMatrix I hk hl hn).toEncoded)

/-- The exact coefficients and return value come from one fixed tape program
starting from the original binary data. No coefficient or header words are
provided on its separate working tapes. -/
noncomputable def originalSolverInTime (solver : KhachiyanBinarySolver) (I : RationalTwoWayInput)
    (hk : 0 < I.k) (hl : 0 < I.l) [Nonempty (Fin I.k)] [Nonempty (Fin I.l)]
    (ix : Fin I.k) (iy : Fin I.l) (hn : 2 ≤ (originalBernsteinMesh I hk hl).n) (hN : 0 < (originalBernsteinMesh I hk hl).N)
    (hD : 0 ≤ I.D) (hε : 0 < I.tolerance) (hp : ∀ z, 0 ≤ I.p z) (hp₁ : ∑ z, I.p z = 1)
    (hpWidth : ∀ z, BernsteinRatHeight (I.p z) (initialWidth I.k I.l I.binaryEncoding.length))
    (hεWidth : BernsteinRatHeight I.tolerance (initialWidth I.k I.l I.binaryEncoding.length))
    (feasible : ∃ c, (originalMatrix I hk hl hn).toEncoded.feasible c)
    (bounded : (originalMatrix I hk hl hn).toEncoded.objectiveBoundedBelow) :
    (originalSolverRoutine solver I.k I.l ix iy).Runs (sourceLoadStart solver I) (originalSolverFinish solver I hk hl ix iy hn)
      (originalSetupTime solver I hk hl + originalMatrixTime solver I hk hl ix iy hn) := by
  let lp := (originalMatrix I hk hl hn).toEncoded
  let a := physicalMatrixSetup I.k I.l
  let e := physicalFields I.k I.l
  let r := originalBernsteinMesh I hk hl
  let s := originalHeaderState I hk hl
  let B := initialWidth I.k I.l I.binaryEncoding.length
  let base := initialBankFinish solver I hk hl
  have spec : HeaderSpec I.k I.l (SourceSlopeLP.slope I hk hl) (Nat.clog 2 (I.k * I.l)) I.tolerance lp := ⟨rfl, rfl⟩
  let pre := originalHeaderInTime solver I hk hl lp spec
  obtain ⟨header, source, fit⟩ := pre.2.down
  have sourceHeight : s.bank (heightSource a.workspace.height) = (B : ℚ) := source.height
  have limits := counter_capacity_of_header e s header fit a.terminalSteps a.columnSteps
  have capacity : lp.entries.length ≤ 2 ^ computedFieldHeight I.k I.l a.terminalSteps 0 a.columnSteps B (r.n + r.N + r.J) := by
    rw [EncodedRationalLP.entries_length, spec.variables_eq, spec.constraints_eq]
    exact limits.2
  let solve := headerToSolverInTime solver e a ix iy hn (Nat.clog 2 (I.k * I.l)) I.tolerance
    I.p I.d₁ I.d₂ I.D s header source sourceHeight fit hN hε hp hp₁ hpWidth hεWidth limits.1 capacity feasible bounded
  have localRun := Routine.followedByInTime _ _ pre.1 solve
  have start : RoutineTapeEmbedding.tapes (matrixWiring solver I.k I.l) base (store solver (initialBank I hk hl) []) = base := by
    apply RoutineTapeEmbedding.tapes_eq_of_compatible
    intro j
    change base (.inr j) = (store solver (initialBank I hk hl) [] j).map id
    rw [List.map_id]
    exact initialBankFinish_store solver I hk hl j
  have full := RoutineTapeEmbedding.inTime (matrixWiring solver I.k I.l) _ base localRun
  rw [start] at full
  exact Routine.followedByInTime _ _ (originalSetupInTime solver I hk hl hD) full

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
