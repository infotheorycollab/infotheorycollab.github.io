import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalRhs
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalMass
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinLikelihoodExecution

/-! # Produce the exact majorant right-hand side directly from loaded simplex digits -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l N : ℕ}

structure GridLayout (k l : ℕ) (R : Type) where
  likelihoodFields : BernsteinLikelihoodExecution.Field k l ↪ R
  rightHandSide : Layout k l R
  table : ∀ i j, likelihoodFields (BernsteinLikelihoodExecution.likelihood (i, j)) =
    rightHandSide.totals (likelihood (i, j))

def gridRhsRoutine (solver : KhachiyanBinarySolver) (a : GridLayout k l R) (hk : 0 < k) (hl : 0 < l)
    (ix : Fin k) (iy : Fin l) : Routine (Alphabet solver R) :=
  (BernsteinLikelihoodExecution.routine solver a.likelihoodFields hk hl).followedBy
    (rhsRoutine solver a.rightHandSide ix iy)

def gridRhsTime (solver : KhachiyanBinarySolver) (hk : 0 < k) (hl : 0 < l) (B H bits : ℕ) : ℕ :=
  BernsteinLikelihoodExecution.time solver hk hl B +
    rhsTime solver k l (BernsteinLikelihoodExecution.width hk hl B) H bits

def gridRhsWidth (solver : KhachiyanBinarySolver) (hk : 0 < k) (hl : 0 < l) (B H bits : ℕ) : ℕ :=
  rhsWidth solver k l (BernsteinLikelihoodExecution.width hk hl B) H bits

noncomputable def gridRhsOutput (a : GridLayout k l R) (hk : 0 < k) (hl : 0 < l)
    (s : RegisterState R) (ix : Fin k) (iy : Fin l) (H bits : ℕ) : RegisterState R :=
  rhsOutput a.rightHandSide (BernsteinLikelihoodExecution.result a.likelihoodFields hk hl s) ix iy H bits

structure GridRhsInputs (a : GridLayout k l R) (ix : Fin k) (iy : Fin l)
    (s : RegisterState R) (m : BernsteinSimplexNumerators k l N) (p : Fin k × Fin l → ℚ)
    (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (penalty : ℚ × ℚ) (ε : ℚ) (H : ℕ) : Prop where
  loaded : BernsteinLikelihoodExecution.GridInput a.likelihoodFields s m p
  terms : binaryPrecision (ε / 64) + 2 ≤ H
  mass : let w := rationalAffineLikelihood p (bernsteinSimplexPoint m)
    ∀ q, BernsteinRatHeight (BernsteinTerminalEntropy.mass w q) H ∧
      0 ≤ BernsteinTerminalEntropy.mass w q ∧ BernsteinTerminalEntropy.mass w q ≤ 1
  settings :
    let z := BernsteinLikelihoodExecution.result a.likelihoodFields
      (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) s
    ∀ w : Fin k → Fin l → ℚ, (∀ i j, z.bank (a.rightHandSide.totals (likelihood (i, j))) = w i j) →
      Inputs (read a.rightHandSide.totals z) w dx dy H (binaryPrecision (ε / 64))
  finish :
    let z := BernsteinLikelihoodExecution.result a.likelihoodFields
      (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) s
    FinishInputs a.rightHandSide (totalsOnBank a.rightHandSide z ix iy H (binaryPrecision (ε / 64))) ε penalty

noncomputable def gridRhsInTime [Nonempty (Fin k)] [Nonempty (Fin l)]
    (solver : KhachiyanBinarySolver) (a : GridLayout k l R) (hk : 0 < k) (hl : 0 < l) (ix : Fin k) (iy : Fin l)
    (s : RegisterState R) (m : BernsteinSimplexNumerators k l N) (p : Fin k × Fin l → ℚ)
    (dx : Fin k → Fin k → ℚ) (dy : Fin l → Fin l → ℚ) (penalty : ℚ × ℚ) (ε : ℚ) {B H : ℕ}
    (load : BernsteinLikelihoodExecution.GridInput a.likelihoodFields s m p) (fit : BankFits B s)
    (hTerms : binaryPrecision (ε / 64) + 2 ≤ H)
    (bounds : let w := rationalAffineLikelihood p (bernsteinSimplexPoint m)
      ∀ q, BernsteinRatHeight (BernsteinTerminalEntropy.mass w q) H ∧
        0 ≤ BernsteinTerminalEntropy.mass w q ∧ BernsteinTerminalEntropy.mass w q ≤ 1)
    (settings : let z := BernsteinLikelihoodExecution.result a.likelihoodFields hk hl s
      ∀ w : Fin k → Fin l → ℚ, (∀ i j, z.bank (a.rightHandSide.totals (likelihood (i, j))) = w i j) →
        Inputs (read a.rightHandSide.totals z) w dx dy H (binaryPrecision (ε / 64)))
    (finish : let z := BernsteinLikelihoodExecution.result a.likelihoodFields hk hl s
      FinishInputs a.rightHandSide (totalsOnBank a.rightHandSide z ix iy H (binaryPrecision (ε / 64))) ε penalty) :
    let bits := binaryPrecision (ε / 64)
    (gridRhsRoutine solver a hk hl ix iy).Runs (memory solver s) (memory solver (gridRhsOutput a hk hl s ix iy H bits))
      (gridRhsTime solver hk hl B H bits) ×
      PLift (BankFits (gridRhsWidth solver hk hl B H bits) (gridRhsOutput a hk hl s ix iy H bits) ∧
        (gridRhsOutput a hk hl s ix iy H bits).bank (a.rightHandSide.finish .output) =
          -(terminalRewardUpperFor ε (rationalAffineLikelihood p (bernsteinSimplexPoint m)) dx dy penalty + ε / 8)) := by
  let z := BernsteinLikelihoodExecution.result a.likelihoodFields hk hl s
  let w := rationalAffineLikelihood p (bernsteinSimplexPoint m)
  have zTable (i : Fin k) (j : Fin l) : z.bank (a.rightHandSide.totals (likelihood (i, j))) = w i j := by
    rw [← a.table]
    exact BernsteinLikelihoodExecution.result_weight load hk hl i j
  have evaluate := BernsteinLikelihoodExecution.inTime solver a.likelihoodFields hk hl fit
  have zFits := BernsteinLikelihoodExecution.result_fits a.likelihoodFields hk hl fit
  have finishRun := rhsInTime solver a.rightHandSide ix iy z w dx dy penalty ε
    (settings w zTable) zFits hTerms bounds finish
  exact ⟨Routine.followedByInTime _ _ evaluate finishRun.1, finishRun.2⟩

omit [Fintype R] in
theorem gridRhsOutput_other (a : GridLayout k l R) (ix : Fin k) (iy : Fin l)
    (s : RegisterState R) (H bits : ℕ) (r : R)
    (hLikelihood : ∀ t, r ≠ a.likelihoodFields t) (hTotals : r ∉ Set.range a.rightHandSide.totals)
    (hWrites : r ∉ finishWrites.map a.rightHandSide.finish) :
    (gridRhsOutput a (Nat.zero_lt_of_lt ix.isLt) (Nat.zero_lt_of_lt iy.isLt) s ix iy H bits).bank r = s.bank r :=
  (rhsOutput_other _ _ ix iy H bits r hTotals hWrites).trans
    (BernsteinLikelihoodExecution.result_preservesOutside a.likelihoodFields _ _ s r hLikelihood)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTerminal
