import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinRetainedFields
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveLPMatrixSolver

/-! # Solve the exact Bernstein matrix using the shared producer and solver tapes -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension persistent)
open LPFieldProducer
open scoped BigOperators

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J B Q : ℕ}

private theorem counterWrites_eq (e : Bank k l ↪ R) :
    counterWrites.map (counters e).view = (counterWriteSlots k l).map (core e) := rfl

private theorem scratch_outside_counterWrites (e : Bank k l ↪ R) {r : R} (h : r ∈ scratch e) :
    r ∉ counterWrites.map (counters e).view := by
  rw [counterWrites_eq]
  intro mem
  obtain ⟨f, hf, eq⟩ := List.mem_map.mp mem
  simp only [counterWriteSlots, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> exact persistent_not_scratch e _ (eq.symm ▸ h)

noncomputable def physicalSolverRoutine (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (ix : Fin k) (iy : Fin l) :
    Routine (StreamAlphabet solver R) :=
  (startMatrixRoutine solver (counters e)).followedBy (solveMatrixRoutine solver (visit e) (prepare solver e ix iy))

/-- Starting from the physical header and populated workspaces, initialize the actual
counter, encode every matrix field on the solver's tape, and return its exact reply. -/
noncomputable def physicalSolverInTime [Nonempty (Fin k)] [Nonempty (Fin l)]
    (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R) (link : TerminalLink e) (ix : Fin k) (iy : Fin l)
    (hn : 2 ≤ n) (M ε : ℚ) (p : Fin k × Fin l → ℚ) (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ)
    (penalty : ℚ × ℚ) (s : RegisterState R) (data : FieldReady link s p dx dy penalty M ε n N J B Q)
    (hN : 0 < N) (hε : 0 < ε) (hP : ∀ z, 0 ≤ p z) (hSum : ∑ z, p z = 1)
    (hPHeight : ∀ z, BernsteinRatHeight (p z) Q) (hEHeight : BernsteinRatHeight ε Q)
    (fit : BankFits B s) (clear : ∀ r ∈ scratch e, s.bank r = 0)
    (rows : s.bank (persistent (core e) .constraintCount) = (paddedBernsteinRowCount k l n N J : ℚ))
    (stride : (n + 1) ^ dimension k l + 1 ≤ 2 ^ B)
    (capacity : (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded.entries.length ≤ 2 ^ B)
    (feasible : ∃ x, (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded.feasible x)
    (bounded : (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded.objectiveBoundedBelow) :
    let lp := (bernsteinComputedMatrix n N J hn M ε p dx dy penalty).toEncoded
    let H := BernsteinTerminalSetup.massHeight k l Q N
    let bits := binaryPrecision (ε / 64)
    let initial := initialized (counters e) s
    let output := encodeField (n := n) (N := N) (J := J) e ix iy B H bits
    let final := afterFields (visit e) output initial lp.entries.length
    (physicalSolverRoutine solver e ix iy).Runs (store solver s (LPStreamAppend.headerBuffer lp))
      (withReply solver final lp)
      (startMatrixTime solver B + solveMatrixTime solver (visit e) lp
        (fieldWidth solver e ix iy n B H bits) (fieldTime solver e ix iy n B H bits)) := by
  intro lp H bits initial output final
  have variableCount : s.bank ((counters e).view .variables) = (lp.numVariables : ℚ) := data.fixed.columns
  have constraintCount : s.bank ((counters e).view .constraints) = (lp.numConstraints : ℚ) := rows
  have zeroFits : BernsteinRatHeight 0 B := BernsteinRatHeight.zero.mono (Nat.zero_le B)
  have strideFits : BernsteinRatHeight ((lp.numVariables + 1 : ℕ) : ℚ) B := BernsteinRatHeight.natCast stride
  have countFits : BernsteinRatHeight (lp.entries.length : ℚ) B := BernsteinRatHeight.natCast capacity
  let start := startMatrixInTime solver (counters e) lp s fit variableCount constraintCount data.fixed.one data.fixed.zero
  have initFits : BankFits B initial := initialized_fits_exact (counters e) lp s fit variableCount constraintCount
    data.fixed.one strideFits countFits zeroFits
  have retained : Retained (visit e) (MatrixParameter e) s.bank initial := by
    constructor
    · intro r h
      exact initialized_keeps (counters e) s r (by rw [counterWrites_eq]; exact h.2)
    · intro r h
      change r ∈ scratch e at h
      exact (initialized_keeps (counters e) s r (scratch_outside_counterWrites e h)).trans (clear r h)
  let client := matrixStepOfReady solver e link ix iy hn M ε p dx dy penalty s data hN hε hP hSum
    hPHeight hEHeight capacity zeroFits
  have solve := solveMatrixInTime solver (visit e) lp (prepare solver e ix iy) output initial
    (Retained (visit e) (MatrixParameter e) s.bank) client start.2.down.1 initFits retained feasible bounded
  exact Routine.followedByInTime _ _ start.1 solve

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
