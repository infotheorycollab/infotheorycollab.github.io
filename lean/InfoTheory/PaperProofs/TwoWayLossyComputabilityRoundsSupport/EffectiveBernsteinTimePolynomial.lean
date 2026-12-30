import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinScalarWeight
import Mathlib.Algebra.MvPolynomial.Eval

/-! # Polynomial timing bounds for the register routines in a Bernstein coefficient -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {σ : Type}

abbrev Poly := MvPolynomial (Fin 2) ℕ

/-- Exact polynomial for one certified rational instruction at width `B`. -/
noncomputable def step (solver : KhachiyanBinarySolver) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  324 * B + 691 + MvPolynomial.C solver.prefactor * (4 * B + 14) ^ solver.degree

theorem step_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (step solver B) = stepBudget solver (MvPolynomial.eval inputs B) := by
  simp [step, stepBudget]

noncomputable def phase (solver : KhachiyanBinarySolver) (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let cost := step solver (2 * ((n + 1) * B) + 1)
  cost + n * (2 + (2 * cost + 1)) + 2

theorem phase_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (phase solver n B) =
      BernsteinInstruction.phaseBudget solver (MvPolynomial.eval inputs n) (MvPolynomial.eval inputs B) := by
  simp [phase, BernsteinInstruction.phaseBudget, BernsteinInstruction.width, step_eval]

noncomputable def scalarHeight (steps : ℕ) (n B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := (n + 2) ^ steps * (B + 1)

theorem scalarHeight_eval (inputs : σ → ℕ) (steps : ℕ) (n B : MvPolynomial σ ℕ) :
    MvPolynomial.eval inputs (scalarHeight steps n B) =
      BernsteinInstruction.scalarHeight (MvPolynomial.eval inputs n) steps (MvPolynomial.eval inputs B) := by
  simp [scalarHeight, BernsteinInstruction.scalarHeight]

/-- A polynomial in the input degree and the common bit height, with
coefficients depending only on the fixed instruction list and the solver. -/
noncomputable def scalarTime (solver : KhachiyanBinarySolver) : Poly :=
  let n := MvPolynomial.X (0 : Fin 2)
  let B := MvPolynomial.X (1 : Fin 2)
  let steps := BernsteinWeight.code.length
  MvPolynomial.C steps * phase solver n (scalarHeight steps n B) + 1

theorem scalarTime_eval (solver : KhachiyanBinarySolver) (n B : ℕ) :
    MvPolynomial.eval ![n, B] (scalarTime solver) = BernsteinWeight.code.length *
      BernsteinInstruction.phaseBudget solver n (BernsteinInstruction.scalarHeight n BernsteinWeight.code.length B) + 1 := by
  simp [scalarTime, phase_eval, scalarHeight_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
