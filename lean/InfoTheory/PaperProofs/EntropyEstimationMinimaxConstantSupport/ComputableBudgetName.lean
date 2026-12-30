import Mathlib.Computability.RE
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order

/-! Draft: fast rational names for the computable budget in Proposition 1. -/
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

/-- A redundant natural-number code for a rational, using a sign bit,
numerator magnitude and denominator minus one. -/
def decodeBudgetRational (n : ℕ) : ℚ :=
  let (s, rest) := Nat.unpair n
  let (numerator, denominatorMinusOne) := Nat.unpair rest
  let magnitude := (numerator : ℚ) / ((denominatorMinusOne : ℚ)+1)
  if s % 2 = 0 then magnitude else -magnitude

/-- Standard fast-Cauchy naming of a real by a total computable sequence of
raw rational codes. -/
def entropyBudgetComputable (a : ℝ) : Prop :=
  ∃ name : ℕ → ℕ, Computable name ∧
    ∀ m, |((decodeBudgetRational (name m) : ℚ) : ℝ)-a| ≤ (1/2 : ℝ)^m

run_cmd do
  for declaration in #[``decodeBudgetRational, ``entropyBudgetComputable] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
