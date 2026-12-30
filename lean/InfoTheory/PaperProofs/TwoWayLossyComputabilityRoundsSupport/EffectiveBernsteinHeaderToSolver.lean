import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinSetupReady
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinPhysicalSolver

/-! # Run the actual terminal preparation, exact field serializer and solver after the header -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (Persistent dimension persistent uniform dimensionsView)
open BernsteinFieldBank.Prefix
open LPFieldProducer
open scoped BigOperators

variable {R : Type} {k l n N J B Q : ℕ} [DecidableEq R] [Fintype R]

/-- The field-height arithmetic uses the measured width and the exact header mesh;
its writes are disjoint from the retained terminal input words. -/
structure MatrixSetup (e : Bank k l ↪ R) where
  link : TerminalLink e
  workspace : ComputedSetupLayout k l R
  core_eq : workspace.core = core e
  one : workspace.height.arithmetic .one = persistent (core e) .one
  degree : workspace.height.mesh 0 = persistent (core e) .degree
  grid : workspace.height.mesh 1 = persistent (core e) .grid
  directions : workspace.height.mesh 2 = persistent (core e) .directions
  width_kept : heightSource workspace.height ∉ BernsteinTerminalSetup.writes link.terminal
  terminal_kept : ∀ r, BernsteinTerminalSetup.Protected link.terminal r →
    r ∉ fieldHeightWrites workspace.height ∧ r ∉ BernsteinFieldBank.setupWrites workspace.core

abbrev MatrixSetup.terminalSteps {e : Bank k l ↪ R} (a : MatrixSetup e) : ℕ :=
  (BernsteinTerminalSetup.prepareCode a.link.terminal).length

abbrev MatrixSetup.columnSteps {e : Bank k l ↪ R} (_a : MatrixSetup e) : ℕ :=
  BernsteinFieldBank.columnEnvelopeSteps (BernsteinFieldBank.rowView (core e))

private theorem fieldHeight_after_terminal {e : Bank k l ↪ R} (a : MatrixSetup e)
    (s : RegisterState R) (ε : ℚ) {M : ℚ} (header : HeaderWords e s n N J M)
    (hB : s.bank (heightSource a.workspace.height) = (B : ℚ)) :
    FieldHeightWords a.workspace.height (BernsteinTerminalSetup.result a.link.terminal s ε) B n N J := by
  have keep (p : Persistent) : (BernsteinTerminalSetup.result a.link.terminal s ε).bank (persistent (core e) p) =
      s.bank (persistent (core e) p) := by
    simpa only [a.link.core_eq] using BernsteinTerminalSetup.result_core a.link.terminal s ε (.persistent p)
  refine ⟨(BernsteinTerminalSetup.result_other a.link.terminal s ε a.width_kept).trans hB, ?_, ?_, ?_, ?_⟩
  · rw [a.one]; exact (keep _).trans header.radices.one
  · rw [a.degree]; exact (keep _).trans header.radices.degree
  · rw [a.grid]; exact (keep _).trans header.radices.grid
  · rw [a.directions]; exact (keep _).trans header.radices.directions

private theorem terminal_keeps_header {e : Bank k l ↪ R} (a : MatrixSetup e)
    (s : RegisterState R) (ε : ℚ) {M : ℚ} (header : HeaderWords e s n N J M) :
    HeaderWords e (BernsteinTerminalSetup.result a.link.terminal s ε) n N J M := by
  have keep (r : BernsteinFieldBank.Register k l) :
      (BernsteinTerminalSetup.result a.link.terminal s ε).bank (core e r) = s.bank (core e r) := by
    simpa only [a.link.core_eq] using BernsteinTerminalSetup.result_core a.link.terminal s ε r
  exact header.transport (fun r => by cases r <;> exact keep _) (keep _) (keep _)
    (fun i => keep (.uniform i)) (keep _) (keep _)

private theorem terminal_width_bound {e : Bank k l ↪ R} (a : MatrixSetup e) (B S : ℕ) :
    BernsteinTerminalSetup.width a.link.terminal (height k l B S) ≤
      listHeight 0 (beforeHeightWidth k l a.terminalSteps B S) := by
  change BernsteinTerminalPrecision.width (listHeight a.terminalSteps (height k l B S)) ≤
    listHeight 0 (beforeHeightWidth k l a.terminalSteps B S)
  refine le_trans ?_ (le_listHeight 0 _)
  have hBase : height k l B S ≤ startMatrixWidth (height k l B S) := Nat.le_add_right _ _
  unfold beforeHeightWidth BernsteinTerminalPrecision.width BernsteinTerminalPrecision.precisionWidth
    BernsteinTerminalPrecision.prepareWidth listHeight
  gcongr

private theorem workspace_keeps_literal {e : Bank k l ↪ R} (a : MatrixSetup e)
    (s : RegisterState R) (p : Persistent) (hp : p ∉ [.validationZero, .validationOne, .validationTwo]) :
    (computedSetupResult a.workspace a.terminalSteps 0 a.columnSteps s).bank (persistent (core e) p) =
      s.bank (persistent (core e) p) := by
  apply computedSetup_preserves
  · intro written
    exact a.workspace.heightWrites_outside_core _ written ⟨.persistent p, by rw [a.core_eq]⟩
  · rw [a.core_eq]
    exact BernsteinFieldBank.persistent_outside_setup _ hp

noncomputable def headerToSolverRoutine (solver : KhachiyanBinarySolver) {e : Bank k l ↪ R}
    (a : MatrixSetup e) (ix : Fin k) (iy : Fin l) : Routine (StreamAlphabet solver R) :=
  (withStream solver (BernsteinTerminalSetup.routine solver a.link.terminal)).followedBy
    ((withStream solver (computedSetupRoutine solver a.workspace a.terminalSteps 0 a.columnSteps)).followedBy
      ((withStream solver (clearFieldRoutine solver e)).followedBy (physicalSolverRoutine solver e ix iy)))

private noncomputable def preparedToSolverInTime [Nonempty (Fin k)] [Nonempty (Fin l)]
    (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (link : TerminalLink e) (ix : Fin k) (iy : Fin l)
    (hn : 2 ≤ n) (M ε : ℚ) (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ)
    (penalty : ℚ × ℚ) (ready : RegisterState R) {H : ℕ}
    (loaded : FixedWords e ready n N J H)
    (source : BernsteinTerminalSetup.Ready link.terminal ready p dx dy penalty ε N Q)
    (upper : ready.bank (persistent (core e) .rewardUpper) = M)
    (denom : ready.bank (persistent (core e) .curvatureDenominator) = 16 * ((dimension k l : ℚ) + 1))
    (fit : BankFits H ready)
    (rows : ready.bank (persistent (core e) .constraintCount) = (paddedBernsteinRowCount k l n N J : ℚ))
    (hN : 0 < N) (hε : 0 < ε) (hP : ∀ z, 0 ≤ p z) (hSum : ∑ z, p z = 1)
    (hPHeight : ∀ z, BernsteinRatHeight (p z) Q) (hEHeight : BernsteinRatHeight ε Q)
    (stride : (n + 1) ^ dimension k l + 1 ≤ 2 ^ H)
    (capacity : (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded.entries.length ≤ 2 ^ H)
    (feasible : ∃ x, (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded.feasible x)
    (bounded : (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded.objectiveBoundedBelow) :
    let lp := (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded
    let L := BernsteinTerminalSetup.massHeight k l Q N
    let bits := binaryPrecision (ε / 64)
    let initial := initialized (counters e) (clearedFieldState e ready)
    let field := encodeField (n := n) (N := N) (J := J) e ix iy H L bits
    let final := afterFields (visit e) field initial lp.entries.length
    ((withStream solver (clearFieldRoutine solver e)).followedBy (physicalSolverRoutine solver e ix iy)).Runs
      (store solver ready (LPStreamAppend.headerBuffer lp)) (withReply solver final lp)
      (clearFieldTime solver e H + (startMatrixTime solver H + solveMatrixTime solver (visit e) lp
        (fieldWidth solver e ix iy n H L bits) (fieldTime solver e ix iy n H L bits))) := by
  intro lp L bits initial field final
  let clear := clearFieldInTime solver e link ready loaded source upper denom fit
  have afterClear := withStreamInTime solver _ ready (clearedFieldState e ready) (LPStreamAppend.headerBuffer lp) clear.1
  have rowsCleared : (clearedFieldState e ready).bank (persistent (core e) .constraintCount) =
      (paddedBernsteinRowCount k l n N J : ℚ) := by
    let register := persistent (core e) .constraintCount
    have reset := (RegisterReset.output (persistent (core e) .zero) (scratch e) ready loaded.zero).1 register
    unfold clearedFieldState
    with_reducible
      exact reset.trans ((ite_eq_right (persistent_not_scratch e .constraintCount)).trans rows)
  have solve := physicalSolverInTime solver e link ix iy hn M ε p dx dy penalty (clearedFieldState e ready)
    clear.2.down.1 hN hε hP hSum hPHeight hEHeight clear.2.down.2.1 clear.2.down.2.2 rowsCleared stride capacity feasible bounded
  with_reducible
    exact Routine.followedByInTime _ _ afterClear solve

section

attribute [local irreducible] BernsteinFieldBank.columnEnvelopeSteps BernsteinFieldBank.widthStages computedSetupResult

set_option maxHeartbeats 2200000 in
/-- Once the header and exact source words are physically present, run all
remaining setup, generate each field on the LP tape, and obtain the solver reply. -/
noncomputable def headerToSolverInTime [Nonempty (Fin k)] [Nonempty (Fin l)]
    (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (a : MatrixSetup e) (ix : Fin k) (iy : Fin l)
    (hn : 2 ≤ n) (M ε : ℚ) (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ)
    (penalty : ℚ × ℚ) (s : RegisterState R)
    (header : HeaderWords e s n N J M)
    (source : BernsteinTerminalSetup.SourceWords a.link.terminal s p dx dy penalty ε N Q)
    (hB : s.bank (heightSource a.workspace.height) = (B : ℚ)) (fit : BankFits (height k l B (n + N + J)) s)
    (hN : 0 < N) (hε : 0 < ε) (hP : ∀ z, 0 ≤ p z) (hSum : ∑ z, p z = 1)
    (hPHeight : ∀ z, BernsteinRatHeight (p z) Q) (hEHeight : BernsteinRatHeight ε Q)
    (stride : (n + 1) ^ dimension k l + 1 ≤ 2 ^ computedFieldHeight k l a.terminalSteps 0 a.columnSteps B (n + N + J))
    (capacity : (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded.entries.length ≤
      2 ^ computedFieldHeight k l a.terminalSteps 0 a.columnSteps B (n + N + J))
    (feasible : ∃ x, (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded.feasible x)
    (bounded : (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded.objectiveBoundedBelow) :
    let lp := (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded
    let S := n + N + J
    let H := computedFieldHeight k l a.terminalSteps 0 a.columnSteps B S
    let L := BernsteinTerminalSetup.massHeight k l Q N
    let t := BernsteinTerminalSetup.result a.link.terminal s ε
    let ready := computedSetupResult a.workspace a.terminalSteps 0 a.columnSteps t
    let initial := initialized (counters e) (clearedFieldState e ready)
    let field := encodeField (n := n) (N := N) (J := J) e ix iy H L (binaryPrecision (ε / 64))
    let final := afterFields (visit e) field initial lp.entries.length
    (headerToSolverRoutine solver a ix iy).Runs (store solver s (LPStreamAppend.headerBuffer lp)) (withReply solver final lp)
      (BernsteinTerminalSetup.time solver a.link.terminal (height k l B S) +
        (computedSetupTime solver a.workspace a.terminalSteps 0 a.columnSteps B S +
          (clearFieldTime solver e H + (startMatrixTime solver H + solveMatrixTime solver (visit e) lp
            (fieldWidth solver e ix iy n H L (binaryPrecision (ε / 64)))
            (fieldTime solver e ix iy n H L (binaryPrecision (ε / 64))))))) := by
  intro lp S H L t ready initial field final
  let reversed := LPStreamAppend.headerBuffer lp
  have terminal := BernsteinTerminalSetup.inTime solver source hε fit
  have first := withStreamInTime solver _ s t reversed terminal.1
  have hHeight := fieldHeight_after_terminal a s ε header hB
  have hHeader := terminal_keeps_header a s ε header
  have tFit := terminal.2.down.2.mono (terminal_width_bound a B S)
  have next := computedSetupStreamInTime solver hHeight reversed a.terminalSteps 0 a.columnSteps tFit
  have const : SetupConstants a.workspace t := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [a.core_eq]
    · exact hHeader.zero
    · exact hHeader.radices.one
    · exact hHeader.radices.two
  have readyFit : BankFits H ready := computedSetup_fits hHeight const a.terminalSteps 0 a.columnSteps tFit
  have loaded : FixedWords e ready n N J H := fixedWords_computedSetup a.core_eq hHeight hHeader a.terminalSteps 0
  have sourceReady : BernsteinTerminalSetup.Ready a.link.terminal ready p dx dy penalty ε N Q :=
    terminal.2.down.1.transport (fun r hr => computedSetup_preserves a.workspace a.terminalSteps 0 a.columnSteps
      t (a.terminal_kept r hr).1 (a.terminal_kept r hr).2)
  have upper := (workspace_keeps_literal a t .rewardUpper (by decide)).trans hHeader.upper
  have denom := (workspace_keeps_literal a t .curvatureDenominator (by decide)).trans hHeader.denom
  have rows : ready.bank (persistent (core e) .constraintCount) = (paddedBernsteinRowCount k l n N J : ℚ) :=
    (workspace_keeps_literal a t .constraintCount (by decide)).trans hHeader.rows
  have finish := preparedToSolverInTime solver e a.link ix iy hn M ε p dx dy penalty ready loaded sourceReady upper denom
    readyFit rows hN hε hP hSum hPHeight hEHeight stride capacity feasible bounded
  unfold headerToSolverRoutine
  with_reducible
    have body := Routine.followedByInTime _ _ next finish
    exact Routine.followedByInTime _ _ first body

end

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
